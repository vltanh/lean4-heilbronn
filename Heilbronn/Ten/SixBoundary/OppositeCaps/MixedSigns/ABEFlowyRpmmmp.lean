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
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpmmmp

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

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨2,0,3,4,6⟩
def clause : Clause := [[(-1,[23, 246]), (1,[24, 236]), (-1,[26, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (-1,[125, 36]), (1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (1,[249, 57]), (-1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.supportPent (0,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 5 7 0 2 3 9
def clause : Clause := [[(-1,[23, 579]), (1,[239, 57]), (-1,[39, 257]), (-1,[29, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(-1,[234]), (1,[248]), (1,[238]), (-1,[348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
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

def steps8 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 10, 64, 18, 33, 85, 84], ⟨17, true, (128409/1000000)⟩⟩, ⟨.polynomial 40, [5, 15], ⟨14, false, (330647/500000)⟩⟩, ⟨.polynomial 41, [84, 49], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 42, [81, 21], ⟨124, true, (699409/1000000)⟩⟩, ⟨.polynomial 0, [93, 92, 19], ⟨23, true, (287173/1000000)⟩⟩, ⟨.polynomial 43, [94, 44, 11], ⟨24, true, (428161/1000000)⟩⟩, ⟨.polynomial 44, [95, 28, 87], ⟨25, true, (349371/1000000)⟩⟩, ⟨.polynomial 45, [96, 9, 85], ⟨27, true, (287489/1000000)⟩⟩]
def state8 : List Endpoint := [⟨27, true, (287489/1000000)⟩, ⟨25, true, (349371/1000000)⟩, ⟨24, true, (428161/1000000)⟩, ⟨23, true, (287173/1000000)⟩, ⟨124, true, (699409/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨14, false, (330647/500000)⟩, ⟨17, true, (128409/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [97, 29, 85], ⟨29, true, (60387/200000)⟩⟩, ⟨.polynomial 47, [96, 8, 75], ⟨14, true, (314409/1000000)⟩⟩, ⟨.polynomial 48, [97, 21, 74], ⟨49, true, (10391/31250)⟩⟩, ⟨.polynomial 49, [24, 91, 83], ⟨235, true, (471751/1000000)⟩⟩, ⟨.polynomial 50, [27, 91, 48], ⟨123, true, (341841/1000000)⟩⟩, ⟨.polynomial 1, [14, 93, 82], ⟨245, true, (166297/500000)⟩⟩, ⟨.polynomial 51, [95, 93, 31], ⟨125, true, (6432/15625)⟩⟩, ⟨.polynomial 52, [94, 93, 31], ⟨127, true, (65843/200000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (65843/200000)⟩, ⟨125, true, (6432/15625)⟩, ⟨245, true, (166297/500000)⟩, ⟨123, true, (341841/1000000)⟩, ⟨235, true, (471751/1000000)⟩, ⟨49, true, (10391/31250)⟩, ⟨14, true, (314409/1000000)⟩, ⟨29, true, (60387/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨127, true, (65843/200000)⟩, ⟨125, true, (6432/15625)⟩, ⟨245, true, (166297/500000)⟩, ⟨123, true, (341841/1000000)⟩, ⟨235, true, (471751/1000000)⟩, ⟨49, true, (10391/31250)⟩, ⟨14, true, (314409/1000000)⟩, ⟨29, true, (60387/200000)⟩, ⟨27, true, (287489/1000000)⟩, ⟨25, true, (349371/1000000)⟩, ⟨24, true, (428161/1000000)⟩, ⟨23, true, (287173/1000000)⟩, ⟨124, true, (699409/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨14, false, (330647/500000)⟩, ⟨17, true, (128409/1000000)⟩, ⟨347, true, (113067/1000000)⟩, ⟨146, false, (143549/250000)⟩, ⟨346, true, (121873/500000)⟩, ⟨246, true, (162151/1000000)⟩, ⟨46, false, (18653/50000)⟩, ⟨169, true, (81987/500000)⟩, ⟨679, true, (118069/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨467, true, (99559/1000000)⟩, ⟨146, true, (102641/250000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (134359/1000000)⟩, ⟨37, true, (179051/1000000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 25, 26, 30, 34, 35, 36, 39, 41, 42, 43, 54, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 2, [64, 62, 21], ⟨129, true, (174987/500000)⟩⟩, ⟨.polynomial 53, [25, 51, 23], ⟨469, true, (77657/250000)⟩⟩, ⟨.polynomial 54, [13, 21, 75, 31, 47], ⟨236, true, (10509/100000)⟩⟩, ⟨.polynomial 9, [15, 65, 16, 67, 39], ⟨246, true, (175127/1000000)⟩⟩, ⟨.polynomial 10, [14, 55, 75, 16, 18], ⟨247, true, (158573/1000000)⟩⟩, ⟨.polynomial 55, [7, 54, 6, 57, 40], ⟨259, true, (120251/1000000)⟩⟩, ⟨.polynomial 56, [80, 67, 12, 9, 45], ⟨13, true, (33531/200000)⟩⟩, ⟨.polynomial 11, [19, 56, 6, 62, 44], ⟨149, true, (64497/500000)⟩⟩]
def state10 : List Endpoint := [⟨149, true, (64497/500000)⟩, ⟨13, true, (33531/200000)⟩, ⟨259, true, (120251/1000000)⟩, ⟨247, true, (158573/1000000)⟩, ⟨246, true, (175127/1000000)⟩, ⟨236, true, (10509/100000)⟩, ⟨469, true, (77657/250000)⟩, ⟨129, true, (174987/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [72, 6, 70, 33, 34], ⟨169, true, (200803/1000000)⟩⟩, ⟨.polynomial 14, [73, 40, 72, 2, 9, 81, 55], ⟨167, true, (72519/500000)⟩⟩, ⟨.polynomial 16, [39, 79, 71, 83, 22, 82, 30], ⟨123, true, (34971/100000)⟩⟩, ⟨.polynomial 16, [40, 80, 72, 84, 23, 83, 53], ⟨46, true, (98837/500000)⟩⟩, ⟨.polynomial 58, [16, 81, 70, 85, 13, 84, 54], ⟨56, true, (92143/500000)⟩⟩, ⟨.polynomial 17, [42, 28, 74, 21, 2, 84, 52], ⟨37, true, (54297/250000)⟩⟩, ⟨.polynomial 19, [20, 79, 65, 23, 85, 15, 54], ⟨17, true, (36237/250000)⟩⟩, ⟨.polynomial 20, [3, 14, 13, 89, 20, 79, 54], ⟨69, true, (147169/1000000)⟩⟩]
def state11 : List Endpoint := [⟨69, true, (147169/1000000)⟩, ⟨17, true, (36237/250000)⟩, ⟨37, true, (54297/250000)⟩, ⟨56, true, (92143/500000)⟩, ⟨46, true, (98837/500000)⟩, ⟨123, true, (34971/100000)⟩, ⟨167, true, (72519/500000)⟩, ⟨169, true, (200803/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [28, 88, 22, 13, 90, 34, 61], ⟨136, true, (87503/500000)⟩⟩, ⟨.polynomial 59, [27, 64, 22, 82, 24, 71, 55], ⟨57, true, (112747/1000000)⟩⟩, ⟨.polynomial 60, [91, 90, 15], ⟨23, true, (29109/100000)⟩⟩, ⟨.polynomial 24, [92, 7, 15], ⟨24, true, (465801/1000000)⟩⟩, ⟨.polynomial 25, [93, 7, 86], ⟨25, true, (185143/500000)⟩⟩, ⟨.polynomial 26, [94, 5, 83], ⟨29, true, (333169/1000000)⟩⟩, ⟨.polynomial 61, [10, 45, 39], ⟨14, false, (58529/100000)⟩⟩, ⟨.polynomial 27, [94, 8, 74], ⟨14, true, (82737/250000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (82737/250000)⟩, ⟨14, false, (58529/100000)⟩, ⟨29, true, (333169/1000000)⟩, ⟨25, true, (185143/500000)⟩, ⟨24, true, (465801/1000000)⟩, ⟨23, true, (29109/100000)⟩, ⟨57, true, (112747/1000000)⟩, ⟨136, true, (87503/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [19, 54, 74], ⟨249, true, (96483/250000)⟩⟩, ⟨.polynomial 32, [89, 88, 15], ⟨127, true, (165519/500000)⟩⟩, ⟨.polynomial 33, [90, 88, 17], ⟨129, true, (386803/1000000)⟩⟩, ⟨.polynomial 34, [3, 71], ⟨15, true, (107727/1000000)⟩⟩, ⟨.polynomial 35, [2, 64], ⟨279, true, (72391/500000)⟩⟩, ⟨.polynomial 36, [10], ⟨234, true, (29109/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [76, 27, 102, 103, 38, 16], ⟨67, true, (108293/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [77, 28, 103, 104, 76, 1], ⟨246, false, (331419/1000000)⟩⟩]
def state13 : List Endpoint := [⟨246, false, (331419/1000000)⟩, ⟨67, true, (108293/1000000)⟩, ⟨234, true, (29109/100000)⟩, ⟨279, true, (72391/500000)⟩, ⟨15, true, (107727/1000000)⟩, ⟨129, true, (386803/1000000)⟩, ⟨127, true, (165519/500000)⟩, ⟨249, true, (96483/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨246, false, (331419/1000000)⟩, ⟨67, true, (108293/1000000)⟩, ⟨234, true, (29109/100000)⟩, ⟨279, true, (72391/500000)⟩, ⟨15, true, (107727/1000000)⟩, ⟨129, true, (386803/1000000)⟩, ⟨127, true, (165519/500000)⟩, ⟨249, true, (96483/250000)⟩, ⟨14, true, (82737/250000)⟩, ⟨14, false, (58529/100000)⟩, ⟨29, true, (333169/1000000)⟩, ⟨25, true, (185143/500000)⟩, ⟨24, true, (465801/1000000)⟩, ⟨23, true, (29109/100000)⟩, ⟨57, true, (112747/1000000)⟩, ⟨136, true, (87503/500000)⟩, ⟨17, true, (36237/250000)⟩, ⟨37, true, (54297/250000)⟩, ⟨46, true, (98837/500000)⟩, ⟨149, true, (64497/500000)⟩, ⟨259, true, (120251/1000000)⟩, ⟨247, true, (158573/1000000)⟩, ⟨246, true, (175127/1000000)⟩, ⟨236, true, (10509/100000)⟩, ⟨469, true, (77657/250000)⟩, ⟨125, true, (6432/15625)⟩, ⟨235, true, (471751/1000000)⟩, ⟨49, true, (10391/31250)⟩, ⟨124, true, (699409/1000000)⟩, ⟨347, true, (113067/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 24, 26, 27, 28, 29, 30, 33, 36, 37, 44, 48, 55, 59, 60, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [46, 23, 70, 71, 8, 28, 59], ⟨146, true, (107517/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [47, 24, 71, 72, 70, 22, 30], ⟨467, true, (6961/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [48, 25, 72, 73, 6, 27, 58], ⟨156, true, (240897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [49, 26, 73, 74, 19, 9, 57], ⟨167, true, (78337/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [49, 26, 22, 75, 17, 6], ⟨236, true, (56557/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [50, 27, 23, 76, 73, 25, 56], ⟨569, true, (50403/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [50, 59, 20, 75, 19, 8, 32], ⟨237, true, (315439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [16, 57, 23, 76, 52, 38], ⟨27, false, (51029/100000)⟩⟩]
def state14 : List Endpoint := [⟨27, false, (51029/100000)⟩, ⟨237, true, (315439/1000000)⟩, ⟨569, true, (50403/500000)⟩, ⟨236, true, (56557/500000)⟩, ⟨167, true, (78337/500000)⟩, ⟨156, true, (240897/1000000)⟩, ⟨467, true, (6961/62500)⟩, ⟨146, true, (107517/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 58, 24, 77, 20, 36], ⟨247, true, (92573/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [49, 62, 72, 0, 19, 36, 77], ⟨79, true, (39413/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [50, 63, 73, 1, 70, 34, 4], ⟨679, true, (124427/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 10, 73, 33, 31, 62, 59], ⟨569, true, (106371/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [51, 11, 74, 34, 17, 31], ⟨169, true, (101739/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 63, 19, 4, 33, 64, 61], ⟨579, true, (95891/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [50, 1, 74, 76, 42, 21], ⟨246, true, (43841/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [51, 2, 75, 77, 17, 74, 72], ⟨346, true, (31913/125000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (31913/125000)⟩, ⟨246, true, (43841/250000)⟩, ⟨579, true, (95891/1000000)⟩, ⟨169, true, (101739/500000)⟩, ⟨569, true, (106371/1000000)⟩, ⟨679, true, (124427/1000000)⟩, ⟨79, true, (39413/250000)⟩, ⟨247, true, (92573/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [52, 3, 76, 78, 55, 35], ⟨146, false, (143103/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [0, 13, 15, 67, 76, 1], ⟨347, true, (124059/1000000)⟩⟩, ⟨.polynomial 42, [79, 16], ⟨124, true, (355613/500000)⟩⟩, ⟨.polynomial 0, [90, 89, 14], ⟨23, true, (149557/500000)⟩⟩, ⟨.polynomial 43, [91, 38, 5], ⟨24, true, (233019/500000)⟩⟩, ⟨.polynomial 45, [92, 22, 82], ⟨27, true, (294293/1000000)⟩⟩, ⟨.polynomial 48, [91, 12, 71], ⟨49, true, (85913/250000)⟩⟩, ⟨.polynomial 49, [16, 86, 78], ⟨235, true, (501439/1000000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (501439/1000000)⟩, ⟨49, true, (85913/250000)⟩, ⟨27, true, (294293/1000000)⟩, ⟨24, true, (233019/500000)⟩, ⟨23, true, (149557/500000)⟩, ⟨124, true, (355613/500000)⟩, ⟨347, true, (124059/1000000)⟩, ⟨146, false, (143103/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [19, 86, 39], ⟨123, true, (1191/3125)⟩⟩, ⟨.polynomial 1, [16, 88, 78], ⟨245, true, (185573/500000)⟩⟩, ⟨.polynomial 62, [17, 29, 75], ⟨249, true, (26433/62500)⟩⟩, ⟨.polynomial 51, [91, 89, 24], ⟨125, true, (426897/1000000)⟩⟩, ⟨.polynomial 52, [90, 89, 24], ⟨127, true, (171337/500000)⟩⟩, ⟨.polynomial 2, [91, 89, 16], ⟨129, true, (194739/500000)⟩⟩, ⟨.polynomial 53, [28, 79, 19], ⟨469, true, (328803/1000000)⟩⟩, ⟨.polynomial 63, [102, 48, 9, 101, 77], ⟨67, true, (109753/1000000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (109753/1000000)⟩, ⟨469, true, (328803/1000000)⟩, ⟨129, true, (194739/500000)⟩, ⟨127, true, (171337/500000)⟩, ⟨125, true, (426897/1000000)⟩, ⟨249, true, (26433/62500)⟩, ⟨245, true, (185573/500000)⟩, ⟨123, true, (1191/3125)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [12, 17, 103, 34, 77], ⟨236, true, (115253/1000000)⟩⟩, ⟨.polynomial 9, [14, 93, 6, 95, 69], ⟨246, true, (183251/1000000)⟩⟩, ⟨.polynomial 10, [13, 84, 103, 15, 43], ⟨247, true, (93531/500000)⟩⟩, ⟨.polynomial 64, [9, 54, 16, 86, 73], ⟨145, true, (65043/500000)⟩⟩, ⟨.polynomial 56, [108, 95, 44, 11, 75], ⟨13, true, (23617/125000)⟩⟩, ⟨.polynomial 11, [18, 85, 7, 1, 74], ⟨149, true, (13917/100000)⟩⟩, ⟨.polynomial 57, [100, 7, 98, 37, 38], ⟨169, true, (212947/1000000)⟩⟩, ⟨.polynomial 65, [12, 87, 9, 90, 74], ⟨259, true, (26253/200000)⟩⟩]
def state18 : List Endpoint := [⟨259, true, (26253/200000)⟩, ⟨169, true, (212947/1000000)⟩, ⟨149, true, (13917/100000)⟩, ⟨13, true, (23617/125000)⟩, ⟨145, true, (65043/500000)⟩, ⟨247, true, (93531/500000)⟩, ⟨246, true, (183251/1000000)⟩, ⟨236, true, (115253/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨259, true, (26253/200000)⟩, ⟨169, true, (212947/1000000)⟩, ⟨149, true, (13917/100000)⟩, ⟨13, true, (23617/125000)⟩, ⟨247, true, (93531/500000)⟩, ⟨246, true, (183251/1000000)⟩, ⟨236, true, (115253/1000000)⟩, ⟨67, true, (109753/1000000)⟩, ⟨469, true, (328803/1000000)⟩, ⟨129, true, (194739/500000)⟩, ⟨127, true, (171337/500000)⟩, ⟨125, true, (426897/1000000)⟩, ⟨123, true, (1191/3125)⟩, ⟨235, true, (501439/1000000)⟩, ⟨49, true, (85913/250000)⟩, ⟨27, true, (294293/1000000)⟩, ⟨24, true, (233019/500000)⟩, ⟨124, true, (355613/500000)⟩, ⟨347, true, (124059/1000000)⟩, ⟨146, false, (143103/250000)⟩, ⟨346, true, (31913/125000)⟩, ⟨579, true, (95891/1000000)⟩, ⟨569, true, (106371/1000000)⟩, ⟨27, false, (51029/100000)⟩, ⟨234, true, (29109/100000)⟩, ⟨279, true, (72391/500000)⟩, ⟨14, true, (82737/250000)⟩, ⟨29, true, (333169/1000000)⟩, ⟨25, true, (185143/500000)⟩, ⟨17, true, (36237/250000)⟩, ⟨37, true, (54297/250000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 32, 42, 43, 48, 50, 51, 56, 57, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 14, [63, 30, 62, 3, 10, 71, 47], ⟨167, true, (40169/250000)⟩⟩, ⟨.polynomial 16, [25, 69, 61, 73, 18, 72, 44], ⟨46, true, (201043/1000000)⟩⟩, ⟨.polynomial 58, [15, 70, 59, 74, 13, 73, 45], ⟨56, true, (95309/500000)⟩⟩, ⟨.polynomial 17, [27, 32, 63, 18, 15, 73, 43], ⟨37, true, (5777/25000)⟩⟩, ⟨.polynomial 19, [30, 68, 55, 32, 74, 15, 45], ⟨17, true, (38013/250000)⟩⟩, ⟨.polynomial 20, [3, 14, 13, 78, 19, 68, 45], ⟨69, true, (32137/200000)⟩⟩, ⟨.polynomial 22, [23, 77, 32, 12, 79, 26, 52], ⟨136, true, (3711/20000)⟩⟩, ⟨.polynomial 59, [23, 28, 21, 71, 34, 61, 46], ⟨57, true, (122799/1000000)⟩⟩]
def state19 : List Endpoint := [⟨57, true, (122799/1000000)⟩, ⟨136, true, (3711/20000)⟩, ⟨69, true, (32137/200000)⟩, ⟨17, true, (38013/250000)⟩, ⟨37, true, (5777/25000)⟩, ⟨56, true, (95309/500000)⟩, ⟨46, true, (201043/1000000)⟩, ⟨167, true, (40169/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [80, 79, 14], ⟨23, true, (301253/1000000)⟩⟩, ⟨.polynomial 24, [81, 7, 14], ⟨24, true, (238647/500000)⟩⟩, ⟨.polynomial 25, [82, 7, 75], ⟨25, true, (188309/500000)⟩⟩, ⟨.polynomial 66, [83, 18, 73], ⟨27, true, (295753/1000000)⟩⟩, ⟨.polynomial 26, [84, 6, 73], ⟨29, true, (69337/200000)⟩⟩, ⟨.polynomial 61, [11, 44, 32], ⟨14, false, (580137/1000000)⟩⟩, ⟨.polynomial 27, [84, 9, 65], ⟨14, true, (84513/250000)⟩⟩, ⟨.polynomial 30, [19, 40, 65], ⟨249, true, (106211/250000)⟩⟩]
def state20 : List Endpoint := [⟨249, true, (106211/250000)⟩, ⟨14, true, (84513/250000)⟩, ⟨14, false, (580137/1000000)⟩, ⟨29, true, (69337/200000)⟩, ⟨27, true, (295753/1000000)⟩, ⟨25, true, (188309/500000)⟩, ⟨24, true, (238647/500000)⟩, ⟨23, true, (301253/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [79, 78, 15], ⟨127, true, (86669/250000)⟩⟩, ⟨.polynomial 33, [80, 78, 18], ⟨129, true, (398947/1000000)⟩⟩, ⟨.polynomial 67, [5, 41], ⟨79, true, (21719/125000)⟩⟩, ⟨.polynomial 34, [4, 64], ⟨15, true, (2751/25000)⟩⟩, ⟨.polynomial 35, [3, 57], ⟨279, true, (151621/1000000)⟩⟩, ⟨.polynomial 36, [12], ⟨234, true, (301253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [69, 28, 93, 94, 10, 18], ⟨67, true, (113047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [70, 29, 94, 95, 69, 1], ⟨246, false, (164619/500000)⟩⟩]
def state21 : List Endpoint := [⟨246, false, (164619/500000)⟩, ⟨67, true, (113047/1000000)⟩, ⟨234, true, (301253/1000000)⟩, ⟨279, true, (151621/1000000)⟩, ⟨15, true, (2751/25000)⟩, ⟨79, true, (21719/125000)⟩, ⟨129, true, (398947/1000000)⟩, ⟨127, true, (86669/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [71, 30, 95, 96, 9, 41, 84], ⟨146, true, (436659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [72, 31, 96, 97, 95, 29, 43], ⟨467, true, (14981/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [73, 32, 97, 98, 6, 37, 83], ⟨156, true, (245489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [74, 33, 98, 99, 22, 10, 82], ⟨167, true, (2549/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [74, 33, 26, 100, 19, 6], ⟨236, true, (12061/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [74, 83, 21, 99, 20, 7, 42], ⟨237, true, (164117/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [16, 81, 25, 100, 76, 62], ⟨27, false, (508693/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 82, 26, 101, 21, 48], ⟨247, true, (2977/15625)⟩⟩]
def state22 : List Endpoint := [⟨247, true, (2977/15625)⟩, ⟨27, false, (508693/1000000)⟩, ⟨237, true, (164117/500000)⟩, ⟨236, true, (12061/100000)⟩, ⟨167, true, (2549/15625)⟩, ⟨156, true, (245489/1000000)⟩, ⟨467, true, (14981/125000)⟩, ⟨146, true, (436659/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨247, true, (2977/15625)⟩, ⟨27, false, (508693/1000000)⟩, ⟨237, true, (164117/500000)⟩, ⟨236, true, (12061/100000)⟩, ⟨167, true, (2549/15625)⟩, ⟨156, true, (245489/1000000)⟩, ⟨467, true, (14981/125000)⟩, ⟨146, true, (436659/1000000)⟩, ⟨246, false, (164619/500000)⟩, ⟨67, true, (113047/1000000)⟩, ⟨234, true, (301253/1000000)⟩, ⟨279, true, (151621/1000000)⟩, ⟨79, true, (21719/125000)⟩, ⟨129, true, (398947/1000000)⟩, ⟨127, true, (86669/250000)⟩, ⟨249, true, (106211/250000)⟩, ⟨14, true, (84513/250000)⟩, ⟨14, false, (580137/1000000)⟩, ⟨29, true, (69337/200000)⟩, ⟨25, true, (188309/500000)⟩, ⟨136, true, (3711/20000)⟩, ⟨17, true, (38013/250000)⟩, ⟨37, true, (5777/25000)⟩, ⟨46, true, (201043/1000000)⟩, ⟨259, true, (26253/200000)⟩, ⟨149, true, (13917/100000)⟩, ⟨246, true, (183251/1000000)⟩, ⟨469, true, (328803/1000000)⟩, ⟨124, true, (355613/500000)⟩, ⟨569, true, (106371/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 25, 27, 28, 30, 32, 34, 37, 40, 49, 54, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [17, 50, 21, 68, 71, 39], ⟨127, false, (58057/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [41, 54, 63, 1, 60, 28, 30], ⟨679, true, (64237/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 9, 63, 28, 26, 53, 50], ⟨569, true, (112063/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [42, 10, 64, 29, 16, 28], ⟨169, true, (213517/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [43, 54, 18, 4, 28, 55, 52], ⟨579, true, (4853/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [41, 1, 64, 66, 33, 20], ⟨246, true, (183561/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [42, 2, 65, 67, 16, 64, 62], ⟨346, true, (16321/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [43, 3, 66, 68, 46, 32], ⟨146, false, (35673/62500)⟩⟩]
def state23 : List Endpoint := [⟨146, false, (35673/62500)⟩, ⟨346, true, (16321/62500)⟩, ⟨246, true, (183561/1000000)⟩, ⟨579, true, (4853/50000)⟩, ⟨169, true, (213517/1000000)⟩, ⟨569, true, (112063/1000000)⟩, ⟨679, true, (64237/500000)⟩, ⟨127, false, (58057/100000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 12, 14, 58, 46, 21, 67], ⟨279, false, (225357/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 13, 15, 59, 67, 2], ⟨347, true, (131667/1000000)⟩⟩, ⟨.polynomial 42, [70, 16], ⟨124, true, (359849/500000)⟩⟩, ⟨.polynomial 0, [81, 80, 14], ⟨23, true, (30661/100000)⟩⟩, ⟨.polynomial 43, [82, 35, 6], ⟨24, true, (119401/250000)⟩⟩, ⟨.polynomial 45, [83, 22, 73], ⟨27, true, (299047/1000000)⟩⟩, ⟨.polynomial 48, [82, 26, 63], ⟨49, true, (44969/125000)⟩⟩, ⟨.polynomial 49, [17, 77, 69], ⟨235, true, (257117/500000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (257117/500000)⟩, ⟨49, true, (44969/125000)⟩, ⟨27, true, (299047/1000000)⟩, ⟨24, true, (119401/250000)⟩, ⟨23, true, (30661/100000)⟩, ⟨124, true, (359849/500000)⟩, ⟨347, true, (131667/1000000)⟩, ⟨279, false, (225357/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 50, [19, 77, 36], ⟨123, true, (9979/25000)⟩⟩, ⟨.polynomial 1, [17, 79, 70], ⟨245, true, (23533/62500)⟩⟩, ⟨.polynomial 62, [18, 29, 67], ⟨249, true, (435149/1000000)⟩⟩, ⟨.polynomial 51, [82, 80, 24], ⟨125, true, (431489/1000000)⟩⟩, ⟨.polynomial 52, [81, 80, 24], ⟨127, true, (21821/62500)⟩⟩, ⟨.polynomial 2, [82, 80, 17], ⟨129, true, (399517/1000000)⟩⟩, ⟨.polynomial 53, [28, 71, 20], ⟨469, true, (170661/500000)⟩⟩, ⟨.polynomial 63, [93, 45, 9, 92, 69], ⟨67, true, (56877/500000)⟩⟩]
def state25 : List Endpoint := [⟨67, true, (56877/500000)⟩, ⟨469, true, (170661/500000)⟩, ⟨129, true, (399517/1000000)⟩, ⟨127, true, (21821/62500)⟩, ⟨125, true, (431489/1000000)⟩, ⟨249, true, (435149/1000000)⟩, ⟨245, true, (23533/62500)⟩, ⟨123, true, (9979/25000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 54, [12, 18, 94, 34, 69], ⟨236, true, (122171/1000000)⟩⟩, ⟨.polynomial 9, [14, 84, 6, 86, 61], ⟨246, true, (37319/200000)⟩⟩, ⟨.polynomial 10, [13, 76, 94, 15, 43], ⟨247, true, (38387/200000)⟩⟩, ⟨.polynomial 64, [9, 52, 16, 78, 65], ⟨145, true, (34037/250000)⟩⟩, ⟨.polynomial 56, [99, 86, 44, 11, 67], ⟨13, true, (198983/1000000)⟩⟩, ⟨.polynomial 11, [18, 77, 7, 1, 66], ⟨149, true, (2891/20000)⟩⟩, ⟨.polynomial 57, [91, 7, 89, 37, 38], ⟨169, true, (54939/250000)⟩⟩, ⟨.polynomial 65, [12, 79, 9, 82, 66], ⟨259, true, (134861/1000000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (134861/1000000)⟩, ⟨169, true, (54939/250000)⟩, ⟨149, true, (2891/20000)⟩, ⟨13, true, (198983/1000000)⟩, ⟨145, true, (34037/250000)⟩, ⟨247, true, (38387/200000)⟩, ⟨246, true, (37319/200000)⟩, ⟨236, true, (122171/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 14, [93, 54, 92, 3, 11, 101, 78], ⟨167, true, (167199/1000000)⟩⟩, ⟨.polynomial 16, [43, 99, 91, 103, 22, 102, 75], ⟨46, true, (50917/250000)⟩⟩, ⟨.polynomial 58, [18, 100, 89, 104, 14, 103, 76], ⟨56, true, (48267/250000)⟩⟩, ⟨.polynomial 17, [45, 56, 93, 21, 18, 103, 74], ⟨37, true, (119709/500000)⟩⟩, ⟨.polynomial 19, [52, 98, 86, 55, 104, 16, 76], ⟨17, true, (77241/500000)⟩⟩, ⟨.polynomial 20, [3, 15, 14, 108, 22, 98, 76], ⟨69, true, (167221/1000000)⟩⟩, ⟨.polynomial 68, [86, 11, 8, 100, 89, 17, 29], ⟨145, true, (14147/100000)⟩⟩, ⟨.polynomial 22, [28, 108, 55, 14, 110, 32, 84], ⟨136, true, (96027/500000)⟩⟩]
def state27 : List Endpoint := [⟨136, true, (96027/500000)⟩, ⟨145, true, (14147/100000)⟩, ⟨69, true, (167221/1000000)⟩, ⟨17, true, (77241/500000)⟩, ⟨37, true, (119709/500000)⟩, ⟨56, true, (48267/250000)⟩, ⟨46, true, (50917/250000)⟩, ⟨167, true, (167199/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨136, true, (96027/500000)⟩, ⟨145, true, (14147/100000)⟩, ⟨69, true, (167221/1000000)⟩, ⟨17, true, (77241/500000)⟩, ⟨37, true, (119709/500000)⟩, ⟨56, true, (48267/250000)⟩, ⟨46, true, (50917/250000)⟩, ⟨167, true, (167199/1000000)⟩, ⟨259, true, (134861/1000000)⟩, ⟨169, true, (54939/250000)⟩, ⟨149, true, (2891/20000)⟩, ⟨247, true, (38387/200000)⟩, ⟨246, true, (37319/200000)⟩, ⟨236, true, (122171/1000000)⟩, ⟨67, true, (56877/500000)⟩, ⟨469, true, (170661/500000)⟩, ⟨125, true, (431489/1000000)⟩, ⟨235, true, (257117/500000)⟩, ⟨49, true, (44969/125000)⟩, ⟨24, true, (119401/250000)⟩, ⟨124, true, (359849/500000)⟩, ⟨347, true, (131667/1000000)⟩, ⟨146, false, (35673/62500)⟩, ⟨579, true, (4853/50000)⟩, ⟨569, true, (112063/1000000)⟩, ⟨127, false, (58057/100000)⟩, ⟨27, false, (508693/1000000)⟩, ⟨279, true, (151621/1000000)⟩, ⟨29, true, (69337/200000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 20, 24, 25, 27, 29, 30, 32, 35, 37, 39, 41, 51, 58, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 59, [19, 23, 18, 61, 28, 52, 37], ⟨57, true, (31961/250000)⟩⟩, ⟨.polynomial 60, [70, 69, 14], ⟨23, true, (308171/1000000)⟩⟩, ⟨.polynomial 24, [71, 8, 14], ⟨24, true, (483263/1000000)⟩⟩, ⟨.polynomial 25, [72, 8, 65], ⟨25, true, (94767/250000)⟩⟩, ⟨.polynomial 66, [73, 18, 63], ⟨27, true, (149877/500000)⟩⟩, ⟨.polynomial 26, [74, 7, 63], ⟨29, true, (353221/1000000)⟩⟩, ⟨.polynomial 61, [12, 35, 28], ⟨14, false, (143967/250000)⟩⟩, ⟨.polynomial 27, [74, 10, 56], ⟨14, true, (170241/500000)⟩⟩]
def state28 : List Endpoint := [⟨14, true, (170241/500000)⟩, ⟨14, false, (143967/250000)⟩, ⟨29, true, (353221/1000000)⟩, ⟨27, true, (149877/500000)⟩, ⟨25, true, (94767/250000)⟩, ⟨24, true, (483263/1000000)⟩, ⟨23, true, (308171/1000000)⟩, ⟨57, true, (31961/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [19, 35, 56], ⟨249, true, (109139/250000)⟩⟩, ⟨.polynomial 32, [69, 68, 16], ⟨127, true, (353199/1000000)⟩⟩, ⟨.polynomial 33, [70, 68, 19], ⟨129, true, (101439/250000)⟩⟩, ⟨.polynomial 67, [5, 37], ⟨79, true, (177579/1000000)⟩⟩, ⟨.polynomial 34, [4, 55], ⟨15, true, (110831/1000000)⟩⟩, ⟨.polynomial 35, [3, 48], ⟨279, true, (77237/500000)⟩⟩, ⟨.polynomial 69, [3, 39], ⟨179, true, (87741/500000)⟩⟩, ⟨.polynomial 36, [13], ⟨234, true, (308171/1000000)⟩⟩]
def state29 : List Endpoint := [⟨234, true, (308171/1000000)⟩, ⟨179, true, (87741/500000)⟩, ⟨279, true, (77237/500000)⟩, ⟨15, true, (110831/1000000)⟩, ⟨79, true, (177579/1000000)⟩, ⟨129, true, (101439/250000)⟩, ⟨127, true, (353199/1000000)⟩, ⟨249, true, (109139/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [61, 29, 84, 85, 11, 20], ⟨67, true, (23139/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [62, 30, 85, 86, 61, 1], ⟨246, false, (163877/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [63, 31, 86, 87, 10, 38, 75], ⟨146, true, (54983/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [64, 32, 87, 88, 86, 30, 40], ⟨467, true, (61263/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [65, 33, 88, 89, 7, 36, 74], ⟨156, true, (123463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [65, 33, 27, 90, 19, 5], ⟨236, true, (62437/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [65, 74, 21, 89, 20, 6, 39], ⟨237, true, (41993/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [16, 72, 26, 90, 67, 53], ⟨27, false, (507349/1000000)⟩⟩]
def state30 : List Endpoint := [⟨27, false, (507349/1000000)⟩, ⟨237, true, (41993/125000)⟩, ⟨236, true, (62437/500000)⟩, ⟨156, true, (123463/500000)⟩, ⟨467, true, (61263/500000)⟩, ⟨146, true, (54983/125000)⟩, ⟨246, false, (163877/500000)⟩, ⟨67, true, (23139/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 73, 27, 91, 21, 44], ⟨247, true, (6071/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [18, 74, 28, 92, 95, 63], ⟨127, false, (72297/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [65, 78, 87, 1, 84, 41, 50], ⟨679, true, (32959/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 8, 87, 39, 35, 77, 74], ⟨569, true, (114007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 77, 18, 3, 36, 78, 75], ⟨579, true, (97441/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [64, 38, 87, 89, 49, 20], ⟨246, true, (93411/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [65, 39, 88, 90, 14, 87, 85], ⟨346, true, (265169/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [66, 40, 89, 91, 69, 41], ⟨146, false, (569899/1000000)⟩⟩]
def state31 : List Endpoint := [⟨146, false, (569899/1000000)⟩, ⟨346, true, (265169/1000000)⟩, ⟨246, true, (93411/500000)⟩, ⟨579, true, (97441/1000000)⟩, ⟨569, true, (114007/1000000)⟩, ⟨679, true, (32959/250000)⟩, ⟨127, false, (72297/125000)⟩, ⟨247, true, (6071/31250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 39, 12, 81, 69, 21, 90], ⟨279, false, (442607/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 40, 13, 82, 90, 2], ⟨347, true, (3363/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [2, 41, 14, 83, 2], ⟨167, false, (354373/1000000)⟩⟩, ⟨.polynomial 42, [94, 15], ⟨124, true, (90297/125000)⟩⟩, ⟨.polynomial 0, [105, 104, 14], ⟨23, true, (155437/500000)⟩⟩, ⟨.polynomial 43, [106, 43, 7], ⟨24, true, (48349/100000)⟩⟩, ⟨.polynomial 45, [107, 21, 97], ⟨27, true, (60339/200000)⟩⟩, ⟨.polynomial 48, [106, 27, 87], ⟨49, true, (363579/1000000)⟩⟩]
def state32 : List Endpoint := [⟨49, true, (363579/1000000)⟩, ⟨27, true, (60339/200000)⟩, ⟨24, true, (48349/100000)⟩, ⟨23, true, (155437/500000)⟩, ⟨124, true, (90297/125000)⟩, ⟨167, false, (354373/1000000)⟩, ⟨347, true, (3363/25000)⟩, ⟨279, false, (442607/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨49, true, (363579/1000000)⟩, ⟨27, true, (60339/200000)⟩, ⟨24, true, (48349/100000)⟩, ⟨23, true, (155437/500000)⟩, ⟨124, true, (90297/125000)⟩, ⟨167, false, (354373/1000000)⟩, ⟨347, true, (3363/25000)⟩, ⟨279, false, (442607/1000000)⟩, ⟨146, false, (569899/1000000)⟩, ⟨346, true, (265169/1000000)⟩, ⟨246, true, (93411/500000)⟩, ⟨579, true, (97441/1000000)⟩, ⟨569, true, (114007/1000000)⟩, ⟨679, true, (32959/250000)⟩, ⟨127, false, (72297/125000)⟩, ⟨247, true, (6071/31250)⟩, ⟨27, false, (507349/1000000)⟩, ⟨237, true, (41993/125000)⟩, ⟨236, true, (62437/500000)⟩, ⟨156, true, (123463/500000)⟩, ⟨467, true, (61263/500000)⟩, ⟨146, true, (54983/125000)⟩, ⟨246, false, (163877/500000)⟩, ⟨234, true, (308171/1000000)⟩, ⟨179, true, (87741/500000)⟩, ⟨279, true, (77237/500000)⟩, ⟨129, true, (101439/250000)⟩, ⟨127, true, (353199/1000000)⟩, ⟨14, true, (170241/500000)⟩, ⟨14, false, (143967/250000)⟩, ⟨29, true, (353221/1000000)⟩, ⟨25, true, (94767/250000)⟩, ⟨136, true, (96027/500000)⟩, ⟨145, true, (14147/100000)⟩, ⟨17, true, (77241/500000)⟩, ⟨37, true, (119709/500000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 29, 30, 32, 33, 34, 36, 40, 41, 43, 44, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 49, [17, 68, 60], ⟨235, true, (65243/125000)⟩⟩, ⟨.polynomial 50, [19, 68, 33], ⟨123, true, (51241/125000)⟩⟩, ⟨.polynomial 62, [17, 27, 57], ⟨249, true, (220873/500000)⟩⟩, ⟨.polynomial 51, [72, 70, 22], ⟨125, true, (216463/500000)⟩⟩, ⟨.polynomial 53, [24, 59, 17], ⟨469, true, (173681/500000)⟩⟩, ⟨.polynomial 63, [81, 40, 6, 80, 57], ⟨67, true, (116111/1000000)⟩⟩, ⟨.polynomial 54, [9, 16, 82, 29, 57], ⟨236, true, (125707/1000000)⟩⟩, ⟨.polynomial 9, [11, 72, 4, 74, 49], ⟨246, true, (188093/1000000)⟩⟩]
def state33 : List Endpoint := [⟨246, true, (188093/1000000)⟩, ⟨236, true, (125707/1000000)⟩, ⟨67, true, (116111/1000000)⟩, ⟨469, true, (173681/500000)⟩, ⟨125, true, (216463/500000)⟩, ⟨249, true, (220873/500000)⟩, ⟨123, true, (51241/125000)⟩, ⟨235, true, (65243/125000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 10, [10, 64, 82, 12, 37], ⟨247, true, (194741/1000000)⟩⟩, ⟨.polynomial 56, [86, 73, 37, 7, 54], ⟨13, true, (12767/62500)⟩⟩, ⟨.polynomial 11, [14, 64, 36, 43, 53], ⟨149, true, (148431/1000000)⟩⟩, ⟨.polynomial 57, [78, 6, 76, 32, 33], ⟨169, true, (111687/500000)⟩⟩, ⟨.polynomial 70, [68, 25, 32, 36, 17], ⟨479, true, (11909/125000)⟩⟩, ⟨.polynomial 65, [10, 67, 39, 70, 54], ⟨259, true, (27387/200000)⟩⟩, ⟨.polynomial 14, [81, 49, 80, 4, 41, 89, 66], ⟨167, true, (34199/200000)⟩⟩, ⟨.polynomial 16, [38, 87, 79, 91, 19, 90, 63], ⟨46, true, (205021/1000000)⟩⟩]
def state34 : List Endpoint := [⟨46, true, (205021/1000000)⟩, ⟨167, true, (34199/200000)⟩, ⟨259, true, (27387/200000)⟩, ⟨479, true, (11909/125000)⟩, ⟨169, true, (111687/500000)⟩, ⟨149, true, (148431/1000000)⟩, ⟨13, true, (12767/62500)⟩, ⟨247, true, (194741/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 58, [15, 88, 77, 92, 12, 91, 64], ⟨56, true, (194357/1000000)⟩⟩, ⟨.polynomial 17, [40, 51, 81, 18, 15, 91, 62], ⟨37, true, (243897/1000000)⟩⟩, ⟨.polynomial 18, [41, 89, 82, 48, 16, 18, 63], ⟨39, true, (186889/500000)⟩⟩, ⟨.polynomial 19, [47, 87, 75, 50, 93, 15, 65], ⟨17, true, (155333/1000000)⟩⟩, ⟨.polynomial 20, [4, 46, 15, 97, 20, 87, 65], ⟨69, true, (21293/125000)⟩⟩, ⟨.polynomial 68, [75, 12, 10, 89, 78, 48, 28], ⟨145, true, (1829/12500)⟩⟩, ⟨.polynomial 22, [26, 97, 50, 15, 99, 31, 73], ⟨136, true, (97567/500000)⟩⟩, ⟨.polynomial 71, [26, 34, 4, 91, 53, 83, 70], ⟨57, true, (130019/1000000)⟩⟩]
def state35 : List Endpoint := [⟨57, true, (130019/1000000)⟩, ⟨136, true, (97567/500000)⟩, ⟨145, true, (1829/12500)⟩, ⟨69, true, (21293/125000)⟩, ⟨17, true, (155333/1000000)⟩, ⟨39, true, (186889/500000)⟩, ⟨37, true, (243897/1000000)⟩, ⟨56, true, (194357/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨57, true, (130019/1000000)⟩, ⟨136, true, (97567/500000)⟩, ⟨145, true, (1829/12500)⟩, ⟨69, true, (21293/125000)⟩, ⟨17, true, (155333/1000000)⟩, ⟨37, true, (243897/1000000)⟩, ⟨56, true, (194357/1000000)⟩, ⟨46, true, (205021/1000000)⟩, ⟨167, true, (34199/200000)⟩, ⟨259, true, (27387/200000)⟩, ⟨479, true, (11909/125000)⟩, ⟨169, true, (111687/500000)⟩, ⟨149, true, (148431/1000000)⟩, ⟨247, true, (194741/1000000)⟩, ⟨246, true, (188093/1000000)⟩, ⟨236, true, (125707/1000000)⟩, ⟨67, true, (116111/1000000)⟩, ⟨125, true, (216463/500000)⟩, ⟨235, true, (65243/125000)⟩, ⟨124, true, (90297/125000)⟩, ⟨347, true, (3363/25000)⟩, ⟨146, false, (569899/1000000)⟩, ⟨569, true, (114007/1000000)⟩, ⟨679, true, (32959/250000)⟩, ⟨127, false, (72297/125000)⟩, ⟨27, false, (507349/1000000)⟩, ⟨467, true, (61263/500000)⟩, ⟨279, true, (77237/500000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 23, 28, 30, 32, 36, 37, 38, 40, 44, 49, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 60, [67, 66, 15], ⟨23, true, (311707/1000000)⟩⟩, ⟨.polynomial 24, [68, 8, 15], ⟨24, true, (243057/500000)⟩⟩, ⟨.polynomial 25, [69, 8, 62], ⟨25, true, (380357/1000000)⟩⟩, ⟨.polynomial 66, [70, 19, 60], ⟨27, true, (302111/1000000)⟩⟩, ⟨.polynomial 26, [71, 7, 60], ⟨29, true, (44543/125000)⟩⟩, ⟨.polynomial 61, [12, 33, 26], ⟨14, false, (286823/500000)⟩⟩, ⟨.polynomial 27, [71, 10, 53], ⟨14, true, (341333/1000000)⟩⟩, ⟨.polynomial 30, [20, 34, 17], ⟨249, true, (444487/1000000)⟩⟩]
def state36 : List Endpoint := [⟨249, true, (444487/1000000)⟩, ⟨14, true, (341333/1000000)⟩, ⟨14, false, (286823/500000)⟩, ⟨29, true, (44543/125000)⟩, ⟨27, true, (302111/1000000)⟩, ⟨25, true, (380357/1000000)⟩, ⟨24, true, (243057/500000)⟩, ⟨23, true, (311707/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [66, 65, 16], ⟨127, true, (71399/200000)⟩⟩, ⟨.polynomial 33, [67, 65, 20], ⟨129, true, (204687/500000)⟩⟩, ⟨.polynomial 72, [36, 20, 33], ⟨469, true, (174817/500000)⟩⟩, ⟨.polynomial 67, [6, 36], ⟨79, true, (179617/1000000)⟩⟩, ⟨.polynomial 34, [5, 54], ⟨15, true, (27777/250000)⟩⟩, ⟨.polynomial 35, [4, 47], ⟨279, true, (78067/500000)⟩⟩, ⟨.polynomial 69, [4, 38], ⟨179, true, (7117/40000)⟩⟩, ⟨.polynomial 36, [14], ⟨234, true, (311707/1000000)⟩⟩]
def state37 : List Endpoint := [⟨234, true, (311707/1000000)⟩, ⟨179, true, (7117/40000)⟩, ⟨279, true, (78067/500000)⟩, ⟨15, true, (27777/250000)⟩, ⟨79, true, (179617/1000000)⟩, ⟨469, true, (174817/500000)⟩, ⟨129, true, (204687/500000)⟩, ⟨127, true, (71399/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [60, 31, 82, 83, 12, 21], ⟨67, true, (58581/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [61, 32, 83, 84, 60, 1], ⟨246, false, (65399/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [62, 33, 84, 85, 11, 37, 73], ⟨146, true, (17637/40000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [63, 34, 85, 86, 84, 32, 39], ⟨467, true, (6187/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [64, 35, 86, 87, 7, 37, 72], ⟨156, true, (247393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [64, 35, 28, 88, 20, 5], ⟨236, true, (126983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [64, 72, 22, 87, 21, 6, 40], ⟨237, true, (340043/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 70, 27, 88, 66, 52], ⟨27, false, (253321/500000)⟩⟩]
def state38 : List Endpoint := [⟨27, false, (253321/500000)⟩, ⟨237, true, (340043/1000000)⟩, ⟨236, true, (126983/1000000)⟩, ⟨156, true, (247393/1000000)⟩, ⟨467, true, (6187/50000)⟩, ⟨146, true, (17637/40000)⟩, ⟨246, false, (65399/200000)⟩, ⟨67, true, (58581/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 71, 28, 89, 22, 43], ⟨247, true, (195921/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [19, 72, 29, 90, 93, 62], ⟨127, false, (577221/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [64, 76, 85, 1, 82, 15, 48], ⟨679, true, (66777/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [64, 8, 85, 41, 36, 75, 73], ⟨569, true, (115101/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 75, 19, 3, 37, 76, 74], ⟨579, true, (97661/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [63, 40, 85, 87, 48, 21], ⟨246, true, (23567/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [64, 41, 86, 88, 14, 85, 83], ⟨346, true, (4178/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [65, 42, 87, 89, 68, 43], ⟨146, false, (71159/125000)⟩⟩]
def state39 : List Endpoint := [⟨146, false, (71159/125000)⟩, ⟨346, true, (4178/15625)⟩, ⟨246, true, (23567/125000)⟩, ⟨579, true, (97661/1000000)⟩, ⟨569, true, (115101/1000000)⟩, ⟨679, true, (66777/500000)⟩, ⟨127, false, (577221/1000000)⟩, ⟨247, true, (195921/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 40, 12, 79, 68, 22, 88], ⟨279, false, (27413/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 41, 13, 80, 88, 2], ⟨347, true, (2124/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [2, 42, 14, 81, 2], ⟨167, false, (88133/250000)⟩⟩, ⟨.polynomial 42, [92, 15], ⟨124, true, (72359/100000)⟩⟩, ⟨.polynomial 0, [103, 102, 14], ⟨23, true, (312983/1000000)⟩⟩, ⟨.polynomial 43, [104, 44, 7], ⟨24, true, (486557/1000000)⟩⟩, ⟨.polynomial 45, [105, 21, 95], ⟨27, true, (151581/500000)⟩⟩, ⟨.polynomial 48, [104, 27, 49], ⟨49, true, (367889/1000000)⟩⟩]
def state40 : List Endpoint := [⟨49, true, (367889/1000000)⟩, ⟨27, true, (151581/500000)⟩, ⟨24, true, (486557/1000000)⟩, ⟨23, true, (312983/1000000)⟩, ⟨124, true, (72359/100000)⟩, ⟨167, false, (88133/250000)⟩, ⟨347, true, (2124/15625)⟩, ⟨279, false, (27413/62500)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 49, [17, 99, 91], ⟨235, true, (526043/1000000)⟩⟩, ⟨.polynomial 50, [19, 99, 42], ⟨123, true, (415117/1000000)⟩⟩, ⟨.polynomial 62, [17, 28, 52], ⟨249, true, (447327/1000000)⟩⟩, ⟨.polynomial 51, [103, 101, 22], ⟨125, true, (433393/1000000)⟩⟩, ⟨.polynomial 53, [24, 54, 17], ⟨469, true, (176283/500000)⟩⟩, ⟨.polynomial 63, [112, 50, 6, 111, 89], ⟨67, true, (117387/1000000)⟩⟩, ⟨.polynomial 54, [9, 16, 113, 30, 89], ⟨236, true, (31883/250000)⟩⟩, ⟨.polynomial 10, [9, 94, 112, 11, 41], ⟨247, true, (19619/100000)⟩⟩]
def state41 : List Endpoint := [⟨247, true, (19619/100000)⟩, ⟨236, true, (31883/250000)⟩, ⟨67, true, (117387/1000000)⟩, ⟨469, true, (176283/500000)⟩, ⟨125, true, (433393/1000000)⟩, ⟨249, true, (447327/1000000)⟩, ⟨123, true, (415117/1000000)⟩, ⟨235, true, (526043/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨247, true, (19619/100000)⟩, ⟨236, true, (31883/250000)⟩, ⟨67, true, (117387/1000000)⟩, ⟨469, true, (176283/500000)⟩, ⟨125, true, (433393/1000000)⟩, ⟨249, true, (447327/1000000)⟩, ⟨123, true, (415117/1000000)⟩, ⟨235, true, (526043/1000000)⟩, ⟨49, true, (367889/1000000)⟩, ⟨27, true, (151581/500000)⟩, ⟨23, true, (312983/1000000)⟩, ⟨124, true, (72359/100000)⟩, ⟨167, false, (88133/250000)⟩, ⟨347, true, (2124/15625)⟩, ⟨279, false, (27413/62500)⟩, ⟨146, false, (71159/125000)⟩, ⟨346, true, (4178/15625)⟩, ⟨579, true, (97661/1000000)⟩, ⟨569, true, (115101/1000000)⟩, ⟨679, true, (66777/500000)⟩, ⟨127, false, (577221/1000000)⟩, ⟨27, false, (253321/500000)⟩, ⟨467, true, (6187/50000)⟩, ⟨146, true, (17637/40000)⟩, ⟨246, false, (65399/200000)⟩, ⟨234, true, (311707/1000000)⟩, ⟨179, true, (7117/40000)⟩, ⟨279, true, (78067/500000)⟩, ⟨129, true, (204687/500000)⟩, ⟨127, true, (71399/200000)⟩, ⟨14, true, (341333/1000000)⟩, ⟨29, true, (44543/125000)⟩, ⟨25, true, (380357/1000000)⟩, ⟨145, true, (1829/12500)⟩, ⟨17, true, (155333/1000000)⟩, ⟨37, true, (243897/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 28, 29, 30, 32, 33, 34, 38, 39, 41, 43, 45, 50, 52, 53, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 56, [76, 63, 30, 6, 45], ⟨13, true, (206691/1000000)⟩⟩, ⟨.polynomial 11, [12, 55, 29, 34, 44], ⟨149, true, (151541/1000000)⟩⟩, ⟨.polynomial 57, [68, 5, 66, 25, 41], ⟨246, true, (9471/50000)⟩⟩, ⟨.polynomial 57, [69, 6, 67, 26, 27], ⟨169, true, (9027/40000)⟩⟩, ⟨.polynomial 70, [59, 23, 26, 30, 16], ⟨479, true, (24421/250000)⟩⟩, ⟨.polynomial 65, [10, 59, 33, 61, 46], ⟨259, true, (69211/500000)⟩⟩, ⟨.polynomial 14, [72, 41, 71, 5, 35, 80, 58], ⟨167, true, (17329/100000)⟩⟩, ⟨.polynomial 16, [32, 78, 70, 82, 18, 81, 55], ⟨46, true, (20569/100000)⟩⟩]
def state42 : List Endpoint := [⟨46, true, (20569/100000)⟩, ⟨167, true, (17329/100000)⟩, ⟨259, true, (69211/500000)⟩, ⟨479, true, (24421/250000)⟩, ⟨169, true, (9027/40000)⟩, ⟨246, true, (9471/50000)⟩, ⟨149, true, (151541/1000000)⟩, ⟨13, true, (206691/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 58, [15, 79, 68, 83, 12, 82, 56], ⟨56, true, (39/200)⟩⟩, ⟨.polynomial 17, [34, 43, 72, 18, 15, 82, 54], ⟨37, true, (61521/250000)⟩⟩, ⟨.polynomial 18, [35, 80, 73, 41, 16, 18, 55], ⟨39, true, (379859/1000000)⟩⟩, ⟨.polynomial 19, [41, 78, 66, 43, 84, 15, 57], ⟨17, true, (31137/200000)⟩⟩, ⟨.polynomial 20, [4, 40, 15, 88, 20, 78, 57], ⟨69, true, (5391/31250)⟩⟩, ⟨.polynomial 68, [67, 13, 11, 80, 69, 42, 27], ⟨145, true, (74713/500000)⟩⟩, ⟨.polynomial 22, [25, 88, 44, 15, 90, 30, 65], ⟨136, true, (39331/200000)⟩⟩, ⟨.polynomial 71, [25, 32, 4, 82, 46, 74, 62], ⟨57, true, (411/3125)⟩⟩]
def state43 : List Endpoint := [⟨57, true, (411/3125)⟩, ⟨136, true, (39331/200000)⟩, ⟨145, true, (74713/500000)⟩, ⟨69, true, (5391/31250)⟩, ⟨17, true, (31137/200000)⟩, ⟨39, true, (379859/1000000)⟩, ⟨37, true, (61521/250000)⟩, ⟨56, true, (39/200)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 60, [91, 90, 17], ⟨23, true, (78383/250000)⟩⟩, ⟨.polynomial 24, [92, 9, 14], ⟨24, true, (48811/100000)⟩⟩, ⟨.polynomial 25, [93, 9, 86], ⟨25, true, (381/1000)⟩⟩, ⟨.polynomial 66, [94, 21, 84], ⟨27, true, (303387/1000000)⟩⟩, ⟨.polynomial 26, [95, 7, 84], ⟨29, true, (22407/62500)⟩⟩, ⟨.polynomial 61, [13, 57, 36], ⟨14, false, (11447/20000)⟩⟩, ⟨.polynomial 27, [95, 10, 77], ⟨14, true, (68337/200000)⟩⟩, ⟨.polynomial 30, [23, 50, 18], ⟨249, true, (56251/125000)⟩⟩]
def state44 : List Endpoint := [⟨249, true, (56251/125000)⟩, ⟨14, true, (68337/200000)⟩, ⟨14, false, (11447/20000)⟩, ⟨29, true, (22407/62500)⟩, ⟨27, true, (303387/1000000)⟩, ⟨25, true, (381/1000)⟩, ⟨24, true, (48811/100000)⟩, ⟨23, true, (78383/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 32, [90, 89, 17], ⟨127, true, (35929/100000)⟩⟩, ⟨.polynomial 33, [91, 89, 21], ⟨129, true, (16467/40000)⟩⟩, ⟨.polynomial 72, [48, 21, 45], ⟨469, true, (177489/500000)⟩⟩, ⟨.polynomial 67, [6, 48], ⟨79, true, (90479/500000)⟩⟩, ⟨.polynomial 34, [5, 78], ⟨15, true, (55611/500000)⟩⟩, ⟨.polynomial 35, [4, 71], ⟨279, true, (78569/500000)⟩⟩, ⟨.polynomial 69, [4, 50], ⟨179, true, (17939/100000)⟩⟩, ⟨.polynomial 36, [14], ⟨234, true, (78383/250000)⟩⟩]
def state45 : List Endpoint := [⟨234, true, (78383/250000)⟩, ⟨179, true, (17939/100000)⟩, ⟨279, true, (78569/500000)⟩, ⟨15, true, (55611/500000)⟩, ⟨79, true, (90479/500000)⟩, ⟨469, true, (177489/500000)⟩, ⟨129, true, (16467/40000)⟩, ⟨127, true, (35929/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨234, true, (78383/250000)⟩, ⟨179, true, (17939/100000)⟩, ⟨279, true, (78569/500000)⟩, ⟨15, true, (55611/500000)⟩, ⟨79, true, (90479/500000)⟩, ⟨469, true, (177489/500000)⟩, ⟨129, true, (16467/40000)⟩, ⟨127, true, (35929/100000)⟩, ⟨249, true, (56251/125000)⟩, ⟨14, true, (68337/200000)⟩, ⟨14, false, (11447/20000)⟩, ⟨29, true, (22407/62500)⟩, ⟨27, true, (303387/1000000)⟩, ⟨25, true, (381/1000)⟩, ⟨24, true, (48811/100000)⟩, ⟨23, true, (78383/250000)⟩, ⟨57, true, (411/3125)⟩, ⟨136, true, (39331/200000)⟩, ⟨145, true, (74713/500000)⟩, ⟨17, true, (31137/200000)⟩, ⟨37, true, (61521/250000)⟩, ⟨46, true, (20569/100000)⟩, ⟨167, true, (17329/100000)⟩, ⟨259, true, (69211/500000)⟩, ⟨479, true, (24421/250000)⟩, ⟨169, true, (9027/40000)⟩, ⟨246, true, (9471/50000)⟩, ⟨149, true, (151541/1000000)⟩, ⟨247, true, (19619/100000)⟩, ⟨236, true, (31883/250000)⟩, ⟨125, true, (433393/1000000)⟩, ⟨235, true, (526043/1000000)⟩, ⟨124, true, (72359/100000)⟩, ⟨347, true, (2124/15625)⟩, ⟨569, true, (115101/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 36, 39, 43, 45, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [51, 29, 73, 74, 12, 20], ⟨67, true, (23581/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [52, 30, 74, 75, 51, 1], ⟨246, false, (81651/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [53, 31, 75, 76, 11, 34, 64], ⟨146, true, (220693/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [54, 32, 76, 77, 75, 31, 36], ⟨467, true, (24871/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [55, 33, 77, 78, 7, 34, 63], ⟨156, true, (123779/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [55, 31, 26, 79, 20, 5], ⟨236, true, (12833/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [55, 63, 22, 78, 21, 6, 37], ⟨237, true, (171087/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 61, 26, 79, 57, 43], ⟨27, false, (506227/1000000)⟩⟩]
def state46 : List Endpoint := [⟨27, false, (506227/1000000)⟩, ⟨237, true, (171087/500000)⟩, ⟨236, true, (12833/100000)⟩, ⟨156, true, (123779/500000)⟩, ⟨467, true, (24871/200000)⟩, ⟨146, true, (220693/500000)⟩, ⟨246, false, (81651/250000)⟩, ⟨67, true, (23581/200000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 62, 27, 80, 22, 40], ⟨247, true, (98443/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [19, 63, 28, 81, 84, 53], ⟨127, false, (18017/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [55, 67, 76, 1, 73, 15, 44], ⟨679, true, (16827/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 8, 76, 37, 34, 66, 64], ⟨569, true, (115873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 66, 19, 3, 35, 67, 65], ⟨579, true, (97819/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [54, 38, 76, 78, 45, 21], ⟨246, true, (23703/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [55, 39, 77, 79, 14, 76, 74], ⟨346, true, (134331/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [56, 40, 78, 80, 59, 42], ⟨146, false, (568769/1000000)⟩⟩]
def state47 : List Endpoint := [⟨146, false, (568769/1000000)⟩, ⟨346, true, (134331/500000)⟩, ⟨246, true, (23703/125000)⟩, ⟨579, true, (97819/1000000)⟩, ⟨569, true, (115873/1000000)⟩, ⟨679, true, (16827/125000)⟩, ⟨127, false, (18017/31250)⟩, ⟨247, true, (98443/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 38, 12, 70, 59, 22, 79], ⟨279, false, (54541/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 39, 13, 71, 79, 2], ⟨347, true, (136723/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [2, 40, 14, 72, 2], ⟨167, false, (175707/500000)⟩⟩, ⟨.polynomial 42, [83, 15], ⟨124, true, (144841/200000)⟩⟩, ⟨.polynomial 0, [94, 93, 14], ⟨23, true, (31433/100000)⟩⟩, ⟨.polynomial 43, [95, 42, 7], ⟨24, true, (244157/500000)⟩⟩, ⟨.polynomial 45, [96, 21, 86], ⟨27, true, (60781/200000)⟩⟩, ⟨.polynomial 48, [95, 27, 47], ⟨49, true, (185821/500000)⟩⟩]
def state48 : List Endpoint := [⟨49, true, (185821/500000)⟩, ⟨27, true, (60781/200000)⟩, ⟨24, true, (244157/500000)⟩, ⟨23, true, (31433/100000)⟩, ⟨124, true, (144841/200000)⟩, ⟨167, false, (175707/500000)⟩, ⟨347, true, (136723/1000000)⟩, ⟨279, false, (54541/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 49, [17, 90, 82], ⟨235, true, (264087/500000)⟩⟩, ⟨.polynomial 50, [19, 90, 42], ⟨123, true, (83597/200000)⟩⟩, ⟨.polynomial 62, [17, 28, 50], ⟨249, true, (112927/250000)⟩⟩, ⟨.polynomial 51, [94, 92, 22], ⟨125, true, (216779/500000)⟩⟩, ⟨.polynomial 53, [24, 52, 17], ⟨469, true, (71331/200000)⟩⟩, ⟨.polynomial 63, [103, 49, 6, 102, 80], ⟨67, true, (1844/15625)⟩⟩, ⟨.polynomial 54, [9, 16, 104, 30, 80], ⟨236, true, (64321/500000)⟩⟩, ⟨.polynomial 10, [9, 85, 103, 11, 41], ⟨247, true, (197019/1000000)⟩⟩]
def state49 : List Endpoint := [⟨247, true, (197019/1000000)⟩, ⟨236, true, (64321/500000)⟩, ⟨67, true, (1844/15625)⟩, ⟨469, true, (71331/200000)⟩, ⟨125, true, (216779/500000)⟩, ⟨249, true, (112927/250000)⟩, ⟨123, true, (83597/200000)⟩, ⟨235, true, (264087/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨247, true, (197019/1000000)⟩, ⟨236, true, (64321/500000)⟩, ⟨67, true, (1844/15625)⟩, ⟨469, true, (71331/200000)⟩, ⟨125, true, (216779/500000)⟩, ⟨249, true, (112927/250000)⟩, ⟨123, true, (83597/200000)⟩, ⟨235, true, (264087/500000)⟩, ⟨49, true, (185821/500000)⟩, ⟨27, true, (60781/200000)⟩, ⟨23, true, (31433/100000)⟩, ⟨124, true, (144841/200000)⟩, ⟨167, false, (175707/500000)⟩, ⟨347, true, (136723/1000000)⟩, ⟨279, false, (54541/125000)⟩, ⟨146, false, (568769/1000000)⟩, ⟨346, true, (134331/500000)⟩, ⟨579, true, (97819/1000000)⟩, ⟨569, true, (115873/1000000)⟩, ⟨679, true, (16827/125000)⟩, ⟨127, false, (18017/31250)⟩, ⟨27, false, (506227/1000000)⟩, ⟨467, true, (24871/200000)⟩, ⟨146, true, (220693/500000)⟩, ⟨246, false, (81651/250000)⟩, ⟨234, true, (78383/250000)⟩, ⟨179, true, (17939/100000)⟩, ⟨129, true, (16467/40000)⟩, ⟨127, true, (35929/100000)⟩, ⟨14, true, (68337/200000)⟩, ⟨29, true, (22407/62500)⟩, ⟨25, true, (381/1000)⟩, ⟨145, true, (74713/500000)⟩, ⟨17, true, (31137/200000)⟩, ⟨37, true, (61521/250000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 24, 28, 29, 30, 32, 33, 38, 39, 41, 43, 45, 50, 51, 52, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 56, [75, 62, 29, 6, 44], ⟨13, true, (25997/125000)⟩⟩, ⟨.polynomial 11, [12, 54, 28, 33, 43], ⟨149, true, (76767/500000)⟩⟩, ⟨.polynomial 57, [67, 5, 65, 25, 40], ⟨246, true, (95253/500000)⟩⟩, ⟨.polynomial 57, [68, 6, 66, 26, 27], ⟨169, true, (5681/25000)⟩⟩, ⟨.polynomial 70, [58, 23, 26, 30, 16], ⟨479, true, (49553/500000)⟩⟩, ⟨.polynomial 65, [10, 58, 32, 60, 45], ⟨259, true, (139501/1000000)⟩⟩, ⟨.polynomial 14, [71, 40, 70, 5, 34, 79, 57], ⟨167, true, (2727/15625)⟩⟩, ⟨.polynomial 16, [32, 77, 69, 81, 18, 80, 54], ⟨46, true, (103017/500000)⟩⟩]
def state50 : List Endpoint := [⟨46, true, (103017/500000)⟩, ⟨167, true, (2727/15625)⟩, ⟨259, true, (139501/1000000)⟩, ⟨479, true, (49553/500000)⟩, ⟨169, true, (5681/25000)⟩, ⟨246, true, (95253/500000)⟩, ⟨149, true, (76767/500000)⟩, ⟨13, true, (25997/125000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 58, [15, 78, 67, 82, 12, 81, 55], ⟨56, true, (48831/250000)⟩⟩, ⟨.polynomial 17, [34, 42, 71, 18, 15, 81, 53], ⟨37, true, (123599/500000)⟩⟩, ⟨.polynomial 18, [35, 79, 72, 40, 16, 18, 54], ⟨39, true, (12003/31250)⟩⟩, ⟨.polynomial 19, [40, 77, 65, 42, 83, 15, 56], ⟨17, true, (155841/1000000)⟩⟩, ⟨.polynomial 20, [4, 39, 15, 87, 20, 77, 56], ⟨69, true, (87023/500000)⟩⟩, ⟨.polynomial 68, [66, 13, 11, 79, 68, 41, 27], ⟨145, true, (151297/1000000)⟩⟩, ⟨.polynomial 22, [25, 87, 43, 15, 89, 30, 64], ⟨136, true, (49381/250000)⟩⟩, ⟨.polynomial 71, [25, 32, 4, 81, 45, 73, 61], ⟨57, true, (132551/1000000)⟩⟩]
def state51 : List Endpoint := [⟨57, true, (132551/1000000)⟩, ⟨136, true, (49381/250000)⟩, ⟨145, true, (151297/1000000)⟩, ⟨69, true, (87023/500000)⟩, ⟨17, true, (155841/1000000)⟩, ⟨39, true, (12003/31250)⟩, ⟨37, true, (123599/500000)⟩, ⟨56, true, (48831/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 60, [90, 89, 17], ⟨23, true, (157321/500000)⟩⟩, ⟨.polynomial 24, [91, 9, 14], ⟨24, true, (24477/50000)⟩⟩, ⟨.polynomial 25, [92, 9, 85], ⟨25, true, (95331/250000)⟩⟩, ⟨.polynomial 66, [93, 21, 83], ⟨27, true, (19001/62500)⟩⟩, ⟨.polynomial 26, [94, 7, 83], ⟨29, true, (180023/500000)⟩⟩, ⟨.polynomial 61, [13, 56, 36], ⟨14, false, (571503/1000000)⟩⟩, ⟨.polynomial 27, [94, 10, 76], ⟨14, true, (341841/1000000)⟩⟩, ⟨.polynomial 73, [20, 88, 46], ⟨124, true, (181223/250000)⟩⟩]
def state52 : List Endpoint := [⟨124, true, (181223/250000)⟩, ⟨14, true, (341841/1000000)⟩, ⟨14, false, (571503/1000000)⟩, ⟨29, true, (180023/500000)⟩, ⟨27, true, (19001/62500)⟩, ⟨25, true, (95331/250000)⟩, ⟨24, true, (24477/50000)⟩, ⟨23, true, (157321/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 32, [89, 88, 17], ⟨127, true, (22533/62500)⟩⟩, ⟨.polynomial 33, [90, 88, 21], ⟨129, true, (10331/25000)⟩⟩, ⟨.polynomial 72, [48, 21, 45], ⟨469, true, (358077/1000000)⟩⟩, ⟨.polynomial 67, [6, 48], ⟨79, true, (90939/500000)⟩⟩, ⟨.polynomial 34, [5, 77], ⟨15, true, (111273/1000000)⟩⟩, ⟨.polynomial 35, [4, 70], ⟨279, true, (1971/12500)⟩⟩, ⟨.polynomial 69, [4, 50], ⟨179, true, (36069/200000)⟩⟩, ⟨.polynomial 36, [14], ⟨234, true, (157321/500000)⟩⟩]
def state53 : List Endpoint := [⟨234, true, (157321/500000)⟩, ⟨179, true, (36069/200000)⟩, ⟨279, true, (1971/12500)⟩, ⟨15, true, (111273/1000000)⟩, ⟨79, true, (90939/500000)⟩, ⟨469, true, (358077/1000000)⟩, ⟨129, true, (10331/25000)⟩, ⟨127, true, (22533/62500)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨234, true, (157321/500000)⟩, ⟨179, true, (36069/200000)⟩, ⟨279, true, (1971/12500)⟩, ⟨15, true, (111273/1000000)⟩, ⟨79, true, (90939/500000)⟩, ⟨469, true, (358077/1000000)⟩, ⟨129, true, (10331/25000)⟩, ⟨127, true, (22533/62500)⟩, ⟨124, true, (181223/250000)⟩, ⟨14, true, (341841/1000000)⟩, ⟨14, false, (571503/1000000)⟩, ⟨29, true, (180023/500000)⟩, ⟨27, true, (19001/62500)⟩, ⟨25, true, (95331/250000)⟩, ⟨24, true, (24477/50000)⟩, ⟨23, true, (157321/500000)⟩, ⟨57, true, (132551/1000000)⟩, ⟨136, true, (49381/250000)⟩, ⟨145, true, (151297/1000000)⟩, ⟨17, true, (155841/1000000)⟩, ⟨37, true, (123599/500000)⟩, ⟨46, true, (103017/500000)⟩, ⟨167, true, (2727/15625)⟩, ⟨259, true, (139501/1000000)⟩, ⟨479, true, (49553/500000)⟩, ⟨169, true, (5681/25000)⟩, ⟨246, true, (95253/500000)⟩, ⟨149, true, (76767/500000)⟩, ⟨247, true, (197019/1000000)⟩, ⟨236, true, (64321/500000)⟩, ⟨125, true, (216779/500000)⟩, ⟨235, true, (264087/500000)⟩, ⟨347, true, (136723/1000000)⟩, ⟨569, true, (115873/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 36, 39, 45, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [50, 29, 72, 73, 12, 20], ⟨67, true, (118279/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [51, 30, 73, 74, 50, 1], ⟨246, false, (65273/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [52, 31, 74, 75, 11, 10, 63], ⟨146, true, (88351/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [53, 32, 75, 76, 74, 31, 35], ⟨467, true, (62351/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [54, 33, 76, 77, 7, 34, 62], ⟨156, true, (247623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [54, 31, 26, 78, 20, 5], ⟨236, true, (129279/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [54, 62, 22, 77, 21, 6, 37], ⟨237, true, (171711/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 60, 26, 78, 56, 42], ⟨27, false, (252977/500000)⟩⟩]
def state54 : List Endpoint := [⟨27, false, (252977/500000)⟩, ⟨237, true, (171711/500000)⟩, ⟨236, true, (129279/1000000)⟩, ⟨156, true, (247623/1000000)⟩, ⟨467, true, (62351/500000)⟩, ⟨146, true, (88351/200000)⟩, ⟨246, false, (65273/200000)⟩, ⟨67, true, (118279/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 61, 27, 79, 22, 16], ⟨247, true, (197623/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [19, 62, 28, 80, 83, 52], ⟨127, false, (576099/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [54, 66, 75, 1, 72, 15, 43], ⟨679, true, (67639/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [54, 8, 75, 37, 34, 65, 63], ⟨569, true, (29109/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 65, 19, 3, 35, 66, 64], ⟨579, true, (97933/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [53, 38, 75, 77, 13, 74, 72], ⟨346, true, (269483/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [54, 39, 76, 78, 57, 41], ⟨146, false, (568447/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 37, 11, 68, 57, 21, 77], ⟨279, false, (434949/1000000)⟩⟩]
def state55 : List Endpoint := [⟨279, false, (434949/1000000)⟩, ⟨146, false, (568447/1000000)⟩, ⟨346, true, (269483/1000000)⟩, ⟨579, true, (97933/1000000)⟩, ⟨569, true, (29109/250000)⟩, ⟨679, true, (67639/500000)⟩, ⟨127, false, (576099/1000000)⟩, ⟨247, true, (197623/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 38, 12, 69, 77, 2], ⟨347, true, (68597/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [2, 39, 13, 70, 2], ⟨167, false, (70149/200000)⟩⟩, ⟨.polynomial 0, [91, 90, 12], ⟨23, true, (315279/1000000)⟩⟩, ⟨.polynomial 45, [92, 18, 82], ⟨27, true, (304279/1000000)⟩⟩, ⟨.polynomial 48, [91, 24, 44], ⟨49, true, (11687/31250)⟩⟩, ⟨.polynomial 49, [14, 86, 78], ⟨235, true, (264711/500000)⟩⟩, ⟨.polynomial 50, [16, 86, 39], ⟨123, true, (419803/1000000)⟩⟩, ⟨.polynomial 74, [49, 87, 20], ⟨124, true, (725261/1000000)⟩⟩]
def state56 : List Endpoint := [⟨124, true, (725261/1000000)⟩, ⟨123, true, (419803/1000000)⟩, ⟨235, true, (264711/500000)⟩, ⟨49, true, (11687/31250)⟩, ⟨27, true, (304279/1000000)⟩, ⟨23, true, (315279/1000000)⟩, ⟨167, false, (70149/200000)⟩, ⟨347, true, (68597/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 62, [15, 26, 48], ⟨249, true, (454409/1000000)⟩⟩, ⟨.polynomial 51, [91, 89, 20], ⟨125, true, (433623/1000000)⟩⟩, ⟨.polynomial 53, [22, 50, 15], ⟨469, true, (179543/500000)⟩⟩, ⟨.polynomial 63, [100, 47, 7, 99, 77], ⟨67, true, (23667/200000)⟩⟩, ⟨.polynomial 54, [9, 54, 101, 28, 77], ⟨236, true, (25891/200000)⟩⟩, ⟨.polynomial 10, [43, 82, 100, 5, 39], ⟨247, true, (197683/1000000)⟩⟩, ⟨.polynomial 56, [104, 91, 39, 7, 73], ⟨13, true, (208759/1000000)⟩⟩, ⟨.polynomial 11, [7, 83, 37, 49, 72], ⟨149, true, (154851/1000000)⟩⟩]
def state57 : List Endpoint := [⟨149, true, (154851/1000000)⟩, ⟨13, true, (208759/1000000)⟩, ⟨247, true, (197683/1000000)⟩, ⟨236, true, (25891/200000)⟩, ⟨67, true, (23667/200000)⟩, ⟨469, true, (179543/500000)⟩, ⟨125, true, (433623/1000000)⟩, ⟨249, true, (454409/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 57, [96, 5, 94, 29, 69], ⟨246, true, (95587/500000)⟩⟩, ⟨.polynomial 57, [97, 6, 95, 30, 31], ⟨169, true, (45641/200000)⟩⟩, ⟨.polynomial 70, [87, 23, 30, 35, 16], ⟨479, true, (99987/1000000)⟩⟩, ⟨.polynomial 65, [10, 87, 41, 89, 74], ⟨259, true, (14019/100000)⟩⟩, ⟨.polynomial 14, [100, 56, 99, 5, 43, 108, 86], ⟨167, true, (219/1250)⟩⟩, ⟨.polynomial 16, [37, 106, 98, 110, 13, 109, 83], ⟨46, true, (206339/1000000)⟩⟩, ⟨.polynomial 58, [16, 107, 96, 111, 12, 110, 84], ⟨56, true, (195509/1000000)⟩⟩, ⟨.polynomial 17, [39, 58, 100, 19, 16, 110, 82], ⟨37, true, (9913/40000)⟩⟩]
def state58 : List Endpoint := [⟨37, true, (9913/40000)⟩, ⟨56, true, (195509/1000000)⟩, ⟨46, true, (206339/1000000)⟩, ⟨167, true, (219/1250)⟩, ⟨259, true, (14019/100000)⟩, ⟨479, true, (99987/1000000)⟩, ⟨169, true, (45641/200000)⟩, ⟨246, true, (95587/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨37, true, (9913/40000)⟩, ⟨56, true, (195509/1000000)⟩, ⟨46, true, (206339/1000000)⟩, ⟨167, true, (219/1250)⟩, ⟨259, true, (14019/100000)⟩, ⟨479, true, (99987/1000000)⟩, ⟨169, true, (45641/200000)⟩, ⟨246, true, (95587/500000)⟩, ⟨149, true, (154851/1000000)⟩, ⟨247, true, (197683/1000000)⟩, ⟨236, true, (25891/200000)⟩, ⟨67, true, (23667/200000)⟩, ⟨469, true, (179543/500000)⟩, ⟨125, true, (433623/1000000)⟩, ⟨124, true, (725261/1000000)⟩, ⟨123, true, (419803/1000000)⟩, ⟨235, true, (264711/500000)⟩, ⟨49, true, (11687/31250)⟩, ⟨23, true, (315279/1000000)⟩, ⟨347, true, (68597/500000)⟩, ⟨279, false, (434949/1000000)⟩, ⟨146, false, (568447/1000000)⟩, ⟨346, true, (269483/1000000)⟩, ⟨579, true, (97933/1000000)⟩, ⟨569, true, (29109/250000)⟩, ⟨679, true, (67639/500000)⟩, ⟨127, false, (576099/1000000)⟩, ⟨27, false, (252977/500000)⟩, ⟨467, true, (62351/500000)⟩, ⟨146, true, (88351/200000)⟩, ⟨234, true, (157321/500000)⟩, ⟨129, true, (10331/25000)⟩, ⟨127, true, (22533/62500)⟩, ⟨14, true, (341841/1000000)⟩, ⟨29, true, (180023/500000)⟩, ⟨25, true, (95331/250000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 36, 37, 40, 46, 47, 49, 51, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 18, [30, 70, 63, 34, 15, 17, 45], ⟨39, true, (386849/1000000)⟩⟩, ⟨.polynomial 19, [34, 68, 56, 36, 74, 14, 47], ⟨17, true, (77957/500000)⟩⟩, ⟨.polynomial 20, [4, 33, 14, 78, 19, 68, 47], ⟨69, true, (21883/125000)⟩⟩, ⟨.polynomial 68, [57, 12, 11, 70, 59, 35, 23], ⟨145, true, (30493/200000)⟩⟩, ⟨.polynomial 22, [18, 78, 37, 14, 80, 26, 55], ⟨136, true, (198209/1000000)⟩⟩, ⟨.polynomial 71, [23, 28, 4, 72, 39, 64, 52], ⟨57, true, (33313/250000)⟩⟩, ⟨.polynomial 60, [81, 80, 16], ⟨23, true, (63091/200000)⟩⟩, ⟨.polynomial 24, [82, 9, 14], ⟨24, true, (490513/1000000)⟩⟩]
def state59 : List Endpoint := [⟨24, true, (490513/1000000)⟩, ⟨23, true, (63091/200000)⟩, ⟨57, true, (33313/250000)⟩, ⟨136, true, (198209/1000000)⟩, ⟨145, true, (30493/200000)⟩, ⟨69, true, (21883/125000)⟩, ⟨17, true, (77957/500000)⟩, ⟨39, true, (386849/1000000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 25, [83, 9, 76], ⟨25, true, (381509/1000000)⟩⟩, ⟨.polynomial 66, [84, 20, 74], ⟨27, true, (60867/200000)⟩⟩, ⟨.polynomial 26, [85, 7, 74], ⟨29, true, (45133/125000)⟩⟩, ⟨.polynomial 61, [13, 47, 32], ⟨14, false, (142719/250000)⟩⟩, ⟨.polynomial 27, [85, 10, 67], ⟨14, true, (170957/500000)⟩⟩, ⟨.polynomial 73, [20, 79, 42], ⟨124, true, (725929/1000000)⟩⟩, ⟨.polynomial 32, [80, 79, 17], ⟨127, true, (903/2500)⟩⟩, ⟨.polynomial 33, [81, 79, 21], ⟨129, true, (82841/200000)⟩⟩]
def state60 : List Endpoint := [⟨129, true, (82841/200000)⟩, ⟨127, true, (903/2500)⟩, ⟨124, true, (725929/1000000)⟩, ⟨14, true, (170957/500000)⟩, ⟨14, false, (142719/250000)⟩, ⟨29, true, (45133/125000)⟩, ⟨27, true, (60867/200000)⟩, ⟨25, true, (381509/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 72, [44, 21, 41], ⟨469, true, (359967/1000000)⟩⟩, ⟨.polynomial 67, [6, 44], ⟨79, true, (182489/1000000)⟩⟩, ⟨.polynomial 34, [5, 68], ⟨15, true, (111297/1000000)⟩⟩, ⟨.polynomial 35, [4, 61], ⟨279, true, (78987/500000)⟩⟩, ⟨.polynomial 69, [4, 46], ⟨179, true, (90473/500000)⟩⟩, ⟨.polynomial 36, [14], ⟨234, true, (63091/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [74, 32, 96, 97, 12, 22], ⟨67, true, (59241/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [75, 33, 97, 98, 74, 1], ⟨246, false, (326191/1000000)⟩⟩]
def state61 : List Endpoint := [⟨246, false, (326191/1000000)⟩, ⟨67, true, (59241/500000)⟩, ⟨234, true, (63091/200000)⟩, ⟨179, true, (90473/500000)⟩, ⟨279, true, (78987/500000)⟩, ⟨15, true, (111297/1000000)⟩, ⟨79, true, (182489/1000000)⟩, ⟨469, true, (359967/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [76, 34, 98, 99, 11, 10, 87], ⟨146, true, (442019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [77, 35, 99, 100, 98, 34, 44], ⟨467, true, (24989/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [78, 36, 100, 101, 7, 39, 86], ⟨156, true, (4953/20000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [78, 34, 29, 102, 20, 5], ⟨236, true, (64959/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [78, 86, 22, 101, 21, 6, 44], ⟨237, true, (172147/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 84, 27, 102, 80, 66], ⟨27, false, (63219/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 85, 28, 103, 22, 16], ⟨247, true, (198167/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [19, 86, 29, 104, 107, 76], ⟨127, false, (575769/1000000)⟩⟩]
def state62 : List Endpoint := [⟨127, false, (575769/1000000)⟩, ⟨247, true, (198167/1000000)⟩, ⟨27, false, (63219/125000)⟩, ⟨237, true, (172147/500000)⟩, ⟨236, true, (64959/500000)⟩, ⟨156, true, (4953/20000)⟩, ⟨467, true, (24989/200000)⟩, ⟨146, true, (442019/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨127, false, (575769/1000000)⟩, ⟨247, true, (198167/1000000)⟩, ⟨27, false, (63219/125000)⟩, ⟨237, true, (172147/500000)⟩, ⟨236, true, (64959/500000)⟩, ⟨156, true, (4953/20000)⟩, ⟨467, true, (24989/200000)⟩, ⟨146, true, (442019/1000000)⟩, ⟨246, false, (326191/1000000)⟩, ⟨67, true, (59241/500000)⟩, ⟨234, true, (63091/200000)⟩, ⟨179, true, (90473/500000)⟩, ⟨279, true, (78987/500000)⟩, ⟨79, true, (182489/1000000)⟩, ⟨469, true, (359967/1000000)⟩, ⟨129, true, (82841/200000)⟩, ⟨127, true, (903/2500)⟩, ⟨14, true, (170957/500000)⟩, ⟨14, false, (142719/250000)⟩, ⟨29, true, (45133/125000)⟩, ⟨25, true, (381509/1000000)⟩, ⟨24, true, (490513/1000000)⟩, ⟨136, true, (198209/1000000)⟩, ⟨145, true, (30493/200000)⟩, ⟨17, true, (77957/500000)⟩, ⟨37, true, (9913/40000)⟩, ⟨167, true, (219/1250)⟩, ⟨259, true, (14019/100000)⟩, ⟨479, true, (99987/1000000)⟩, ⟨169, true, (45641/200000)⟩, ⟨246, true, (95587/500000)⟩, ⟨149, true, (154851/1000000)⟩, ⟨569, true, (29109/250000)⟩, ⟨16, false, (3262/15625)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 23, 24, 27, 28, 30, 32, 35, 36, 37, 38, 39, 40, 56, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [42, 54, 63, 1, 60, 14, 32], ⟨679, true, (135713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [42, 8, 63, 31, 28, 53, 51], ⟨569, true, (58399/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [43, 53, 18, 3, 29, 54, 52], ⟨579, true, (98007/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 32, 63, 65, 13, 62, 60], ⟨346, true, (270043/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [42, 33, 64, 66, 45, 35], ⟨146, false, (284117/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 31, 11, 56, 45, 20, 65], ⟨279, false, (21701/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 32, 12, 57, 65, 2], ⟨347, true, (68759/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [2, 33, 13, 58, 2], ⟨167, false, (350289/1000000)⟩⟩]
def state63 : List Endpoint := [⟨167, false, (350289/1000000)⟩, ⟨347, true, (68759/500000)⟩, ⟨279, false, (21701/50000)⟩, ⟨146, false, (284117/500000)⟩, ⟨346, true, (270043/1000000)⟩, ⟨579, true, (98007/1000000)⟩, ⟨569, true, (58399/500000)⟩, ⟨679, true, (135713/1000000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 0, [79, 78, 12], ⟨23, true, (157959/500000)⟩⟩, ⟨.polynomial 45, [80, 18, 70], ⟨27, true, (152241/500000)⟩⟩, ⟨.polynomial 48, [79, 23, 38], ⟨49, true, (93869/250000)⟩⟩, ⟨.polynomial 49, [14, 74, 66], ⟨235, true, (265147/500000)⟩⟩, ⟨.polynomial 50, [16, 74, 34], ⟨123, true, (421127/1000000)⟩⟩, ⟨.polynomial 74, [43, 75, 20], ⟨124, true, (726193/1000000)⟩⟩, ⟨.polynomial 62, [15, 26, 42], ⟨249, true, (7127/15625)⟩⟩, ⟨.polynomial 51, [79, 77, 20], ⟨125, true, (8673/20000)⟩⟩]
def state64 : List Endpoint := [⟨125, true, (8673/20000)⟩, ⟨249, true, (7127/15625)⟩, ⟨124, true, (726193/1000000)⟩, ⟨123, true, (421127/1000000)⟩, ⟨235, true, (265147/500000)⟩, ⟨49, true, (93869/250000)⟩, ⟨27, true, (152241/500000)⟩, ⟨23, true, (157959/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 53, [22, 44, 15], ⟨469, true, (72129/200000)⟩⟩, ⟨.polynomial 63, [88, 42, 7, 87, 65], ⟨67, true, (118513/1000000)⟩⟩, ⟨.polynomial 54, [9, 48, 89, 28, 65], ⟨236, true, (130047/1000000)⟩⟩, ⟨.polynomial 10, [40, 70, 88, 5, 37], ⟨247, true, (19821/100000)⟩⟩, ⟨.polynomial 56, [92, 79, 37, 7, 61], ⟨13, true, (209311/1000000)⟩⟩, ⟨.polynomial 11, [7, 71, 36, 44, 60], ⟨149, true, (19463/125000)⟩⟩, ⟨.polynomial 57, [84, 5, 82, 29, 57], ⟨246, true, (191609/1000000)⟩⟩, ⟨.polynomial 57, [85, 6, 83, 30, 31], ⟨169, true, (114423/500000)⟩⟩]
def state65 : List Endpoint := [⟨169, true, (114423/500000)⟩, ⟨246, true, (191609/1000000)⟩, ⟨149, true, (19463/125000)⟩, ⟨13, true, (209311/1000000)⟩, ⟨247, true, (19821/100000)⟩, ⟨236, true, (130047/1000000)⟩, ⟨67, true, (118513/1000000)⟩, ⟨469, true, (72129/200000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 70, [75, 23, 30, 35, 16], ⟨479, true, (25143/250000)⟩⟩, ⟨.polynomial 65, [10, 75, 40, 77, 62], ⟨259, true, (8789/62500)⟩⟩, ⟨.polynomial 14, [88, 51, 87, 5, 42, 96, 74], ⟨167, true, (175597/1000000)⟩⟩, ⟨.polynomial 16, [37, 94, 86, 98, 13, 97, 71], ⟨46, true, (41317/200000)⟩⟩, ⟨.polynomial 58, [16, 95, 84, 99, 12, 98, 72], ⟨56, true, (39127/200000)⟩⟩, ⟨.polynomial 17, [39, 53, 88, 19, 16, 98, 70], ⟨37, true, (124117/500000)⟩⟩, ⟨.polynomial 18, [40, 96, 89, 49, 17, 19, 71], ⟨39, true, (38871/100000)⟩⟩, ⟨.polynomial 19, [48, 94, 82, 51, 100, 15, 73], ⟨17, true, (155953/1000000)⟩⟩]
def state66 : List Endpoint := [⟨17, true, (155953/1000000)⟩, ⟨39, true, (38871/100000)⟩, ⟨37, true, (124117/500000)⟩, ⟨56, true, (39127/200000)⟩, ⟨46, true, (41317/200000)⟩, ⟨167, true, (175597/1000000)⟩, ⟨259, true, (8789/62500)⟩, ⟨479, true, (25143/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 20, [4, 47, 15, 104, 21, 94, 73], ⟨69, true, (175731/1000000)⟩⟩, ⟨.polynomial 68, [83, 13, 11, 96, 85, 49, 27], ⟨145, true, (153231/1000000)⟩⟩, ⟨.polynomial 22, [20, 104, 51, 15, 106, 30, 81], ⟨136, true, (198717/1000000)⟩⟩, ⟨.polynomial 71, [26, 32, 4, 98, 54, 90, 78], ⟨57, true, (66861/500000)⟩⟩, ⟨.polynomial 75, [22, 33, 14, 99, 51, 90, 76], ⟨157, true, (14167/100000)⟩⟩, ⟨.polynomial 60, [108, 107, 18], ⟨23, true, (316047/1000000)⟩⟩, ⟨.polynomial 24, [109, 10, 15], ⟨24, true, (245597/500000)⟩⟩, ⟨.polynomial 25, [110, 10, 103], ⟨25, true, (76327/200000)⟩⟩]
def state67 : List Endpoint := [⟨25, true, (76327/200000)⟩, ⟨24, true, (245597/500000)⟩, ⟨23, true, (316047/1000000)⟩, ⟨157, true, (14167/100000)⟩, ⟨57, true, (66861/500000)⟩, ⟨136, true, (198717/1000000)⟩, ⟨145, true, (153231/1000000)⟩, ⟨69, true, (175731/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨25, true, (76327/200000)⟩, ⟨24, true, (245597/500000)⟩, ⟨23, true, (316047/1000000)⟩, ⟨157, true, (14167/100000)⟩, ⟨57, true, (66861/500000)⟩, ⟨136, true, (198717/1000000)⟩, ⟨145, true, (153231/1000000)⟩, ⟨69, true, (175731/1000000)⟩, ⟨17, true, (155953/1000000)⟩, ⟨37, true, (124117/500000)⟩, ⟨46, true, (41317/200000)⟩, ⟨167, true, (175597/1000000)⟩, ⟨259, true, (8789/62500)⟩, ⟨479, true, (25143/250000)⟩, ⟨169, true, (114423/500000)⟩, ⟨246, true, (191609/1000000)⟩, ⟨149, true, (19463/125000)⟩, ⟨247, true, (19821/100000)⟩, ⟨236, true, (130047/1000000)⟩, ⟨67, true, (118513/1000000)⟩, ⟨125, true, (8673/20000)⟩, ⟨235, true, (265147/500000)⟩, ⟨347, true, (68759/500000)⟩, ⟨146, false, (284117/500000)⟩, ⟨569, true, (58399/500000)⟩, ⟨679, true, (135713/1000000)⟩, ⟨127, false, (575769/1000000)⟩, ⟨27, false, (63219/125000)⟩, ⟨237, true, (172147/500000)⟩, ⟨467, true, (24989/200000)⟩, ⟨146, true, (442019/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 24, 28, 33, 35, 38, 39, 40, 42, 43, 46, 47, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 66, [69, 19, 59], ⟨27, true, (304513/1000000)⟩⟩, ⟨.polynomial 26, [70, 8, 59], ⟨29, true, (361731/1000000)⟩⟩, ⟨.polynomial 61, [12, 33, 25], ⟨14, false, (570417/1000000)⟩⟩, ⟨.polynomial 27, [70, 11, 52], ⟨14, true, (341953/1000000)⟩⟩, ⟨.polynomial 73, [19, 64, 34], ⟨124, true, (181657/250000)⟩⟩, ⟨.polynomial 32, [65, 64, 16], ⟨127, true, (361597/1000000)⟩⟩, ⟨.polynomial 33, [66, 64, 20], ⟨129, true, (207423/500000)⟩⟩, ⟨.polynomial 72, [36, 20, 32], ⟨469, true, (36123/100000)⟩⟩]
def state68 : List Endpoint := [⟨469, true, (36123/100000)⟩, ⟨129, true, (207423/500000)⟩, ⟨127, true, (361597/1000000)⟩, ⟨124, true, (181657/250000)⟩, ⟨14, true, (341953/1000000)⟩, ⟨14, false, (570417/1000000)⟩, ⟨29, true, (361731/1000000)⟩, ⟨27, true, (304513/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 67, [6, 35], ⟨79, true, (182897/1000000)⟩⟩, ⟨.polynomial 34, [5, 53], ⟨15, true, (11131/100000)⟩⟩, ⟨.polynomial 76, [38, 42], ⟨278, true, (65123/250000)⟩⟩, ⟨.polynomial 35, [5, 47], ⟨279, true, (158147/1000000)⟩⟩, ⟨.polynomial 69, [5, 38], ⟨179, true, (2267/12500)⟩⟩, ⟨.polynomial 36, [15], ⟨234, true, (316047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [60, 32, 82, 83, 13, 23], ⟨67, true, (7413/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [61, 33, 83, 84, 60, 1], ⟨246, false, (20379/62500)⟩⟩]
def state69 : List Endpoint := [⟨246, false, (20379/62500)⟩, ⟨67, true, (7413/62500)⟩, ⟨234, true, (316047/1000000)⟩, ⟨179, true, (2267/12500)⟩, ⟨279, true, (158147/1000000)⟩, ⟨278, true, (65123/250000)⟩, ⟨15, true, (11131/100000)⟩, ⟨79, true, (182897/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [62, 34, 84, 85, 12, 11, 73], ⟨146, true, (442191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [63, 35, 85, 86, 84, 34, 39], ⟨467, true, (15641/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [64, 36, 86, 87, 8, 38, 72], ⟨156, true, (15479/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [64, 34, 29, 88, 21, 5], ⟨236, true, (65181/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [64, 72, 24, 87, 22, 6, 41], ⟨237, true, (344923/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 70, 29, 88, 22, 16], ⟨247, true, (24819/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [62, 74, 83, 0, 80, 14, 46], ⟨679, true, (17/125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 72, 17, 1, 35, 73, 71], ⟨579, true, (98053/1000000)⟩⟩]
def state70 : List Endpoint := [⟨579, true, (98053/1000000)⟩, ⟨679, true, (17/125)⟩, ⟨247, true, (24819/125000)⟩, ⟨237, true, (344923/1000000)⟩, ⟨236, true, (65181/500000)⟩, ⟨156, true, (15479/62500)⟩, ⟨467, true, (15641/125000)⟩, ⟨146, true, (442191/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [60, 38, 82, 84, 10, 81, 79], ⟨346, true, (270437/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [61, 39, 83, 85, 64, 41], ⟨146, false, (17753/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [62, 40, 84, 86, 87, 29, 2], ⟨567, true, (1271/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [1, 38, 9, 76, 1], ⟨167, false, (21873/62500)⟩⟩, ⟨.polynomial 0, [97, 96, 8], ⟨23, true, (158181/500000)⟩⟩, ⟨.polynomial 45, [98, 14, 88], ⟨27, true, (9519/31250)⟩⟩, ⟨.polynomial 48, [97, 21, 43], ⟨49, true, (376469/1000000)⟩⟩, ⟨.polynomial 49, [10, 92, 84], ⟨235, true, (530923/1000000)⟩⟩]
def state71 : List Endpoint := [⟨235, true, (530923/1000000)⟩, ⟨49, true, (376469/1000000)⟩, ⟨27, true, (9519/31250)⟩, ⟨23, true, (158181/500000)⟩, ⟨167, false, (21873/62500)⟩, ⟨567, true, (1271/12500)⟩, ⟨146, false, (17753/31250)⟩, ⟨346, true, (270437/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨235, true, (530923/1000000)⟩, ⟨49, true, (376469/1000000)⟩, ⟨27, true, (9519/31250)⟩, ⟨23, true, (158181/500000)⟩, ⟨167, false, (21873/62500)⟩, ⟨567, true, (1271/12500)⟩, ⟨146, false, (17753/31250)⟩, ⟨346, true, (270437/1000000)⟩, ⟨579, true, (98053/1000000)⟩, ⟨679, true, (17/125)⟩, ⟨247, true, (24819/125000)⟩, ⟨236, true, (65181/500000)⟩, ⟨156, true, (15479/62500)⟩, ⟨467, true, (15641/125000)⟩, ⟨146, true, (442191/1000000)⟩, ⟨246, false, (20379/62500)⟩, ⟨234, true, (316047/1000000)⟩, ⟨179, true, (2267/12500)⟩, ⟨279, true, (158147/1000000)⟩, ⟨278, true, (65123/250000)⟩, ⟨79, true, (182897/1000000)⟩, ⟨129, true, (207423/500000)⟩, ⟨127, true, (361597/1000000)⟩, ⟨14, true, (341953/1000000)⟩, ⟨29, true, (361731/1000000)⟩, ⟨25, true, (76327/200000)⟩, ⟨136, true, (198717/1000000)⟩, ⟨145, true, (153231/1000000)⟩, ⟨37, true, (124117/500000)⟩, ⟨479, true, (25143/250000)⟩, ⟨246, true, (191609/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 25, 26, 28, 30, 32, 37, 38, 41, 45, 47, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 50, [11, 58, 26], ⟨123, true, (422079/1000000)⟩⟩, ⟨.polynomial 74, [31, 59, 15], ⟨124, true, (1817/2500)⟩⟩, ⟨.polynomial 62, [12, 20, 31], ⟨249, true, (457271/1000000)⟩⟩, ⟨.polynomial 51, [63, 61, 15], ⟨125, true, (6776/15625)⟩⟩, ⟨.polynomial 77, [63, 23, 51], ⟨258, true, (111623/250000)⟩⟩, ⟨.polynomial 78, [57, 18, 10], ⟨456, true, (4997/15625)⟩⟩, ⟨.polynomial 53, [19, 35, 15], ⟨469, true, (3617/10000)⟩⟩, ⟨.polynomial 63, [74, 35, 9, 73, 53], ⟨67, true, (29657/250000)⟩⟩]
def state72 : List Endpoint := [⟨67, true, (29657/250000)⟩, ⟨469, true, (3617/10000)⟩, ⟨456, true, (4997/15625)⟩, ⟨258, true, (111623/250000)⟩, ⟨125, true, (6776/15625)⟩, ⟨249, true, (457271/1000000)⟩, ⟨124, true, (1817/2500)⟩, ⟨123, true, (422079/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 54, [11, 38, 75, 24, 53], ⟨236, true, (130449/1000000)⟩⟩, ⟨.polynomial 56, [77, 64, 32, 8, 48], ⟨13, true, (209701/1000000)⟩⟩, ⟨.polynomial 11, [8, 58, 31, 37, 47], ⟨149, true, (156267/1000000)⟩⟩, ⟨.polynomial 57, [69, 4, 67, 25, 44], ⟨246, true, (95951/500000)⟩⟩, ⟨.polynomial 57, [70, 5, 68, 26, 27], ⟨169, true, (45857/200000)⟩⟩, ⟨.polynomial 70, [62, 22, 26, 30, 17], ⟨479, true, (12623/125000)⟩⟩, ⟨.polynomial 65, [11, 62, 35, 64, 49], ⟨259, true, (8807/62500)⟩⟩, ⟨.polynomial 14, [73, 43, 72, 5, 37, 81, 61], ⟨167, true, (87927/500000)⟩⟩]
def state73 : List Endpoint := [⟨167, true, (87927/500000)⟩, ⟨259, true, (8807/62500)⟩, ⟨479, true, (12623/125000)⟩, ⟨169, true, (45857/200000)⟩, ⟨246, true, (95951/500000)⟩, ⟨149, true, (156267/1000000)⟩, ⟨13, true, (209701/1000000)⟩, ⟨236, true, (130449/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 16, [32, 79, 71, 83, 14, 82, 58], ⟨46, true, (103377/500000)⟩⟩, ⟨.polynomial 18, [33, 79, 72, 41, 16, 18, 56], ⟨39, true, (194991/500000)⟩⟩, ⟨.polynomial 19, [41, 77, 67, 43, 83, 14, 58], ⟨17, true, (155977/1000000)⟩⟩, ⟨.polynomial 20, [2, 40, 12, 87, 20, 77, 58], ⟨69, true, (8809/50000)⟩⟩, ⟨.polynomial 22, [18, 86, 43, 11, 88, 27, 65], ⟨136, true, (99529/500000)⟩⟩, ⟨.polynomial 71, [24, 29, 3, 80, 45, 74, 62], ⟨57, true, (67019/500000)⟩⟩, ⟨.polynomial 75, [20, 30, 11, 81, 43, 74, 60], ⟨157, true, (8869/62500)⟩⟩, ⟨.polynomial 60, [90, 89, 14], ⟨23, true, (316449/1000000)⟩⟩]
def state74 : List Endpoint := [⟨23, true, (316449/1000000)⟩, ⟨157, true, (8869/62500)⟩, ⟨57, true, (67019/500000)⟩, ⟨136, true, (99529/500000)⟩, ⟨69, true, (8809/50000)⟩, ⟨17, true, (155977/1000000)⟩, ⟨39, true, (194991/500000)⟩, ⟨46, true, (103377/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨23, true, (316449/1000000)⟩, ⟨157, true, (8869/62500)⟩, ⟨57, true, (67019/500000)⟩, ⟨136, true, (99529/500000)⟩, ⟨69, true, (8809/50000)⟩, ⟨17, true, (155977/1000000)⟩, ⟨46, true, (103377/500000)⟩, ⟨167, true, (87927/500000)⟩, ⟨259, true, (8807/62500)⟩, ⟨479, true, (12623/125000)⟩, ⟨169, true, (45857/200000)⟩, ⟨246, true, (95951/500000)⟩, ⟨236, true, (130449/1000000)⟩, ⟨67, true, (29657/250000)⟩, ⟨456, true, (4997/15625)⟩, ⟨258, true, (111623/250000)⟩, ⟨235, true, (530923/1000000)⟩, ⟨146, false, (17753/31250)⟩, ⟨146, true, (442191/1000000)⟩, ⟨234, true, (316047/1000000)⟩, ⟨79, true, (182897/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 24, 30, 38, 40, 44, 55, 56, 58, 60, 63, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 87, 88, 89, 90, 91, 92] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 60, [29, 45, 12], ⟨26, false, (104979/500000)⟩⟩, ⟨.polynomial 24, [47, 7, 12], ⟨24, true, (61457/125000)⟩⟩, ⟨.polynomial 66, [48, 15, 40], ⟨27, true, (76157/250000)⟩⟩, ⟨.polynomial 26, [49, 7, 40], ⟨29, true, (18109/50000)⟩⟩, ⟨.polynomial 61, [10, 25, 21], ⟨14, false, (57011/100000)⟩⟩, ⟨.polynomial 27, [49, 10, 36], ⟨14, true, (341977/1000000)⟩⟩, ⟨.polynomial 28, [50, 26, 15], ⟨49, true, (376881/1000000)⟩⟩, ⟨.polynomial 79, [26, 29, 43], ⟨248, true, (160047/1000000)⟩⟩]
def state75 : List Endpoint := [⟨248, true, (160047/1000000)⟩, ⟨49, true, (376881/1000000)⟩, ⟨14, true, (341977/1000000)⟩, ⟨14, false, (57011/100000)⟩, ⟨29, true, (18109/50000)⟩, ⟨27, true, (76157/250000)⟩, ⟨24, true, (61457/125000)⟩, ⟨26, false, (104979/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 73, [19, 47, 26], ⟨124, true, (727093/1000000)⟩⟩, ⟨.polynomial 32, [48, 47, 16], ⟨127, true, (180927/500000)⟩⟩, ⟨.polynomial 33, [49, 47, 20], ⟨129, true, (83057/200000)⟩⟩, ⟨.polynomial 36, [11], ⟨234, true, (316449/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [40, 23, 18, 58, 12, 0], ⟨236, true, (65331/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [40, 47, 15, 57, 13, 1, 29], ⟨237, true, (86339/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [9, 45, 19, 58, 12, 5], ⟨247, true, (19881/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [41, 50, 55, 1, 7, 51, 48], ⟨478, true, (633/6250)⟩⟩]
def state76 : List Endpoint := [⟨478, true, (633/6250)⟩, ⟨247, true, (19881/100000)⟩, ⟨237, true, (86339/250000)⟩, ⟨236, true, (65331/500000)⟩, ⟨234, true, (316449/1000000)⟩, ⟨129, true, (83057/200000)⟩, ⟨127, true, (180927/500000)⟩, ⟨124, true, (727093/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [41, 47, 6, 1, 24, 48, 46], ⟨579, true, (98083/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [41, 27, 54, 56, 57, 18, 0], ⟨567, true, (50861/500000)⟩⟩]
def state77 : List Endpoint := [⟨567, true, (50861/500000)⟩, ⟨579, true, (98083/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-316449/1000000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-18109/50000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-376881/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-341977/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-316449/1000000),[])]
def factor8 : Polynomial := [(1,[2]), (-1,[1]), ((-530923/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-111623/250000),[])]
def factor10 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-83057/200000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((104979/500000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-65331/500000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((247407/1000000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((10628/15625),[]), (1,[3, 6])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-45857/200000),[])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-99529/500000),[])]
def factor20 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-95951/500000),[])]
def factor21 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-76157/250000),[])]
def factor22 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-86339/250000),[])]
def factor23 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-633/6250),[])]
def factor24 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor25 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-98083/1000000),[])]
def factor26 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-155977/1000000),[])]
def factor27 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-50861/500000),[])]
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
def factor42 : Polynomial := [(1,[6]), (-1,[1])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (316449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((316449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (18109/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((18109/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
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
  · have he := hb (⟨49, true, (376881/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((376881/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (341977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((341977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨234, true, (316449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((316449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (530923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((530923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (111623/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((111623/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (83057/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((83057/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨26, false, (104979/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((104979/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (65331/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((65331/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨456, true, (4997/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((4997/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (45857/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((45857/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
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
  · have he := hb (⟨136, true, (99529/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((99529/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (95951/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((95951/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (76157/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((76157/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (86339/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((86339/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (633/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((633/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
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
  · have he := hb (⟨579, true, (98083/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((98083/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (155977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((155977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨567, true, (50861/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((50861/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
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
  · have he := p.order.1
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((427861/1000000),(484263/1000000)), ((289347/1000000),(65341/200000)), ((409453/500000),(207557/250000)), ((336303/500000),(176713/250000)), ((409453/500000),(207557/250000)), ((381117/500000),(768923/1000000)), ((250333/1000000),(138701/500000)), ((49809/250000),(137713/500000)), ((21129/31250),(391347/500000)), ((277383/500000),(337931/500000)), ((441353/500000),1), ((159061/1000000),(193307/1000000)), ((213883/500000),(27443/62500)), ((492189/500000),1)]

def box0 : Box := [((420257/1000000),(31657/55000)), ((203841/1000000),(65341/200000)), ((134659/200000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((704917/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((194169/500000),(31657/55000)), ((798753/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(420257/1000000)⟩, ⟨0,1,false,(65341/200000)⟩, ⟨0,2,true,(134659/200000)⟩, ⟨1,12,true,(194169/500000)⟩, ⟨1,13,true,(335059/500000)⟩, ⟨2,1,true,(203841/1000000)⟩, ⟨2,5,true,(704917/1000000)⟩, ⟨3,13,true,(798753/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((420257/1000000),(267259/500000)), ((203841/1000000),(65341/200000)), ((183691/250000),(220/251)), ((470449/1000000),(220/251)), ((548753/1000000),(220/251)), ((381117/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((698019/1000000),1), ((69129/500000),(31657/55000)), ((213883/500000),(31657/55000)), ((798753/1000000),1)]
def cutGroup1 : List Cut := [⟨4,0,false,(267259/500000)⟩, ⟨4,5,true,(381117/500000)⟩, ⟨5,4,true,(548753/1000000)⟩, ⟨6,11,true,(69129/500000)⟩, ⟨7,3,true,(470449/1000000)⟩, ⟨8,2,true,(183691/250000)⟩, ⟨9,10,true,(698019/1000000)⟩, ⟨10,12,true,(213883/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((420257/1000000),(267259/500000)), ((203841/1000000),(65341/200000)), ((183691/250000),(34961/40000)), ((488889/1000000),(220/251)), ((409453/500000),(220/251)), ((381117/500000),(198187/250000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((441353/500000),1), ((69129/500000),(525863/1000000)), ((213883/500000),(242677/500000)), ((492189/500000),1)]
def cutGroup2 : List Cut := [⟨11,2,false,(34961/40000)⟩, ⟨11,3,true,(488889/1000000)⟩, ⟨11,10,true,(441353/500000)⟩, ⟨11,11,false,(525863/1000000)⟩, ⟨12,4,true,(409453/500000)⟩, ⟨12,5,false,(198187/250000)⟩, ⟨12,12,false,(242677/500000)⟩, ⟨12,13,true,(492189/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((420257/1000000),(267259/500000)), ((203841/1000000),(65341/200000)), ((183691/250000),(34961/40000)), ((488889/1000000),(149951/200000)), ((409453/500000),(220/251)), ((381117/500000),(198187/250000)), ((24967/100000),(203987/500000)), ((48741/250000),(524637/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((441353/500000),1), ((69129/500000),(525863/1000000)), ((213883/500000),(242677/500000)), ((492189/500000),1)]
def cutGroup3 : List Cut := [⟨13,6,false,(730287/1000000)⟩, ⟨14,7,true,(48741/250000)⟩, ⟨15,7,false,(606303/1000000)⟩, ⟨16,3,false,(149951/200000)⟩, ⟨16,6,false,(478431/1000000)⟩, ⟨17,7,false,(524637/1000000)⟩, ⟨18,6,true,(24967/100000)⟩, ⟨19,6,false,(203987/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((420257/1000000),(267259/500000)), ((203841/1000000),(65341/200000)), ((183691/250000),(34961/40000)), ((488889/1000000),(149951/200000)), ((409453/500000),(220/251)), ((381117/500000),(198187/250000)), ((24967/100000),(50053/125000)), ((49809/250000),(338547/1000000)), ((36089/100000),(405829/500000)), ((103063/200000),(39071/50000)), ((441353/500000),1), ((69129/500000),(525863/1000000)), ((213883/500000),(242677/500000)), ((492189/500000),1)]
def cutGroup4 : List Cut := [⟨19,7,false,(338547/1000000)⟩, ⟨20,6,false,(50053/125000)⟩, ⟨20,7,true,(49809/250000)⟩, ⟨21,8,true,(36089/100000)⟩, ⟨22,9,true,(103063/200000)⟩, ⟨23,8,false,(171737/200000)⟩, ⟨24,8,false,(405829/500000)⟩, ⟨25,9,false,(39071/50000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((427861/1000000),(267259/500000)), ((203841/1000000),(65341/200000)), ((183691/250000),(34961/40000)), ((488889/1000000),(149951/200000)), ((409453/500000),(220/251)), ((381117/500000),(198187/250000)), ((250333/1000000),(374253/1000000)), ((49809/250000),(137713/500000)), ((555579/1000000),(405829/500000)), ((103063/200000),(337931/500000)), ((441353/500000),1), ((69129/500000),(525863/1000000)), ((213883/500000),(242677/500000)), ((492189/500000),1)]
def cutGroup5 : List Cut := [⟨26,8,true,(20937/50000)⟩, ⟨27,8,true,(423599/1000000)⟩, ⟨28,8,true,(555579/1000000)⟩, ⟨29,9,false,(337931/500000)⟩, ⟨30,0,true,(427861/1000000)⟩, ⟨30,6,false,(374253/1000000)⟩, ⟨30,7,false,(137713/500000)⟩, ⟨31,6,true,(250333/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((427861/1000000),(267259/500000)), ((289347/1000000),(65341/200000)), ((409453/500000),(34961/40000)), ((488889/1000000),(176713/250000)), ((409453/500000),(34961/40000)), ((381117/500000),(198187/250000)), ((250333/1000000),(138701/500000)), ((49809/250000),(137713/500000)), ((21129/31250),(391347/500000)), ((277383/500000),(337931/500000)), ((441353/500000),1), ((69129/500000),(525863/1000000)), ((213883/500000),(242677/500000)), ((492189/500000),1)]
def cutGroup6 : List Cut := [⟨32,1,true,(289347/1000000)⟩, ⟨32,6,false,(138701/500000)⟩, ⟨33,8,false,(391347/500000)⟩, ⟨34,3,false,(176713/250000)⟩, ⟨34,9,true,(277383/500000)⟩, ⟨35,8,true,(21129/31250)⟩, ⟨36,2,true,(409453/500000)⟩, ⟨36,4,false,(34961/40000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨37,11,true,(159061/1000000)⟩, ⟨38,2,false,(207557/250000)⟩, ⟨38,3,true,(336303/500000)⟩, ⟨38,11,false,(193307/1000000)⟩, ⟨39,4,false,(207557/250000)⟩, ⟨40,5,false,(768923/1000000)⟩, ⟨40,12,false,(27443/62500)⟩, ⟨41,0,false,(484263/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor42.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor42 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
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
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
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
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact coordinate_false p hs hstate77

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rpmmmp
