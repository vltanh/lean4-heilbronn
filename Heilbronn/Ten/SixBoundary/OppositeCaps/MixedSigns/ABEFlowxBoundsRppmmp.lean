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

/-! The scalar contradiction of the AB/EF route BoundsRppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmmp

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

namespace Stage0

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩]) ht0 (by rfl)
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: tb8
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (0,4,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb16 := (Bracket.fact (0,4,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb17 := (Bracket.fact (2,5,7) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (2,5,6) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb19 := (Bracket.fact (0,8,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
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
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 9 0 4 5 6
def clause : Clause := [[(-1,[45, 269]), (-1,[456, 29]), (1,[56, 249]), (-1,[46, 259])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [48, 44, 47, 45, 0], ⟨234, true, (107811/1000000)⟩⟩, ⟨.polynomial 1, [47, 36, 44, 42, 2], ⟨246, true, (120173/1000000)⟩⟩, ⟨.polynomial 2, [50, 33, 49, 34, 10], ⟨138, true, (99119/1000000)⟩⟩, ⟨.polynomial 3, [67, 25, 58, 48, 14], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [66, 25, 55, 49, 15], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 5, [64, 22, 56, 35, 15], ⟨139, true, (99119/1000000)⟩⟩, ⟨.polynomial 6, [49, 23, 1, 30, 7], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 7, [36, 50, 22, 6, 1, 5, 11], ⟨369, true, (19733/200000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (19733/200000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨139, true, (99119/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨247, true, (120173/1000000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (107811/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [65, 48, 30, 71, 63, 50, 13], ⟨17, true, (112813/1000000)⟩⟩, ⟨.polynomial 9, [37, 44, 32, 48, 36, 4, 12], ⟨156, true, (66427/500000)⟩⟩, ⟨.polynomial 10, [66, 7, 60, 42, 64, 39, 22], ⟨468, true, (56543/500000)⟩⟩, ⟨.polynomial 11, [52, 5, 46, 41, 50, 40, 18], ⟨569, true, (56543/500000)⟩⟩, ⟨.polynomial 12, [75, 34, 52, 69, 72, 40, 16], ⟨57, true, (98519/1000000)⟩⟩, ⟨.polynomial 13, [12, 3, 45, 54, 61, 40, 17], ⟨356, true, (150183/1000000)⟩⟩, ⟨.polynomial 14, [75, 70, 12], ⟨24, true, (306173/1000000)⟩⟩, ⟨.polynomial 15, [70, 2, 41], ⟨45, true, (284519/1000000)⟩⟩]
def state1 : List Endpoint := [⟨45, true, (284519/1000000)⟩, ⟨24, true, (306173/1000000)⟩, ⟨356, true, (150183/1000000)⟩, ⟨57, true, (98519/1000000)⟩, ⟨569, true, (56543/500000)⟩, ⟨468, true, (56543/500000)⟩, ⟨156, true, (66427/500000)⟩, ⟨17, true, (112813/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [71, 7, 38], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 17, [73, 67, 6], ⟨48, true, (149543/500000)⟩⟩, ⟨.polynomial 18, [14, 58, 44], ⟨245, true, (306173/1000000)⟩⟩, ⟨.polynomial 19, [60, 54, 7], ⟨259, true, (149543/500000)⟩⟩, ⟨.polynomial 20, [2, 34], ⟨248, true, (24339/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [34, 7, 74, 79, 3, 52, 46], ⟨468, true, (128311/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [33, 44, 13, 77, 7, 67], ⟨247, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [32, 39, 73, 75, 88, 71, 70], ⟨236, true, (28993/250000)⟩⟩]
def state2 : List Endpoint := [⟨236, true, (28993/250000)⟩, ⟨247, true, (123529/1000000)⟩, ⟨468, true, (128311/1000000)⟩, ⟨248, true, (24339/250000)⟩, ⟨259, true, (149543/500000)⟩, ⟨245, true, (306173/1000000)⟩, ⟨48, true, (149543/500000)⟩, ⟨14, true, (298813/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [30, 16, 59, 0, 86, 83, 75], ⟨16, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [29, 48, 63, 23, 5, 49, 42], ⟨569, true, (158599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [29, 44, 60, 3, 88, 9, 77], ⟨17, true, (158513/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [28, 1, 62, 68, 8, 70], ⟨246, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [29, 2, 63, 69, 31, 52], ⟨469, false, (1297/2000)⟩⟩, ⟨.polynomial 21, [90, 85, 1], ⟨24, true, (309529/1000000)⟩⟩, ⟨.polynomial 22, [85, 3, 52], ⟨14, true, (344513/1000000)⟩⟩, ⟨.polynomial 23, [87, 81, 9], ⟨48, true, (314311/1000000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (314311/1000000)⟩, ⟨14, true, (344513/1000000)⟩, ⟨24, true, (309529/1000000)⟩, ⟨469, false, (1297/2000)⟩, ⟨246, true, (123529/1000000)⟩, ⟨17, true, (158513/1000000)⟩, ⟨569, true, (158599/1000000)⟩, ⟨16, true, (28993/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨48, true, (314311/1000000)⟩, ⟨14, true, (344513/1000000)⟩, ⟨24, true, (309529/1000000)⟩, ⟨469, false, (1297/2000)⟩, ⟨17, true, (158513/1000000)⟩, ⟨569, true, (158599/1000000)⟩, ⟨16, true, (28993/250000)⟩, ⟨236, true, (28993/250000)⟩, ⟨247, true, (123529/1000000)⟩, ⟨248, true, (24339/250000)⟩, ⟨45, true, (284519/1000000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 16, 25, 27, 32, 33, 34, 35, 36, 37, 41, 43, 45, 46, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 70, 72, 73, 75, 77, 79, 81, 82, 83, 87, 88, 90, 92, 93, 94, 95, 97] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 24, [7, 42, 35], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 25, [9, 44, 33], ⟨245, true, (309529/1000000)⟩⟩, ⟨.polynomial 26, [46, 41, 7], ⟨259, true, (344599/1000000)⟩⟩, ⟨.polynomial 27, [5, 15, 59, 48, 20], ⟨29, true, (53981/500000)⟩⟩, ⟨.polynomial 0, [3, 13, 51, 50, 17], ⟨234, true, (111923/1000000)⟩⟩, ⟨.polynomial 1, [3, 44, 50, 49, 19], ⟨246, true, (123943/1000000)⟩⟩, ⟨.polynomial 3, [8, 34, 57, 52, 26], ⟨247, true, (123943/1000000)⟩⟩, ⟨.polynomial 4, [63, 18, 57, 53, 27], ⟨129, true, (97783/1000000)⟩⟩]
def state4 : List Endpoint := [⟨129, true, (97783/1000000)⟩, ⟨247, true, (123943/1000000)⟩, ⟨246, true, (123943/1000000)⟩, ⟨234, true, (111923/1000000)⟩, ⟨29, true, (53981/500000)⟩, ⟨259, true, (344599/1000000)⟩, ⟨245, true, (309529/1000000)⟩, ⟨123, true, (75493/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 6, [53, 32, 0, 38, 22], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 28, [51, 60, 49, 10, 50, 61, 31], ⟨167, true, (96573/1000000)⟩⟩, ⟨.polynomial 29, [37, 7, 35, 54, 36, 53, 28], ⟨679, true, (19317/200000)⟩⟩, ⟨.polynomial 30, [21, 50, 44, 7, 63, 8, 27], ⟨56, true, (50559/500000)⟩⟩, ⟨.polynomial 9, [46, 51, 41, 9, 45, 4, 28], ⟨156, true, (481/3125)⟩⟩, ⟨.polynomial 12, [70, 41, 56, 14, 67, 47, 30], ⟨57, true, (105471/1000000)⟩⟩, ⟨.polynomial 13, [9, 1, 51, 58, 13, 47, 31], ⟨356, true, (160809/1000000)⟩⟩, ⟨.polynomial 14, [70, 67, 9], ⟨24, true, (309943/1000000)⟩⟩]
def state5 : List Endpoint := [⟨24, true, (309943/1000000)⟩, ⟨356, true, (160809/1000000)⟩, ⟨57, true, (105471/1000000)⟩, ⟨156, true, (481/3125)⟩, ⟨56, true, (50559/500000)⟩, ⟨679, true, (19317/200000)⟩, ⟨167, true, (96573/1000000)⟩, ⟨149, true, (97791/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [71, 4, 60], ⟨25, true, (143559/500000)⟩⟩, ⟨.polynomial 15, [68, 3, 49], ⟨45, true, (291471/1000000)⟩⟩, ⟨.polynomial 18, [11, 61, 50], ⟨245, true, (309943/1000000)⟩⟩, ⟨.polynomial 32, [61, 59, 9], ⟨127, true, (282573/1000000)⟩⟩, ⟨.polynomial 33, [60, 59, 9], ⟨279, true, (56517/200000)⟩⟩, ⟨.polynomial 34, [49, 48, 11], ⟨146, true, (282573/1000000)⟩⟩, ⟨.polynomial 35, [49, 47, 11], ⟨469, true, (56517/200000)⟩⟩, ⟨.polynomial 20, [23, 45], ⟨248, true, (12789/125000)⟩⟩]
def state6 : List Endpoint := [⟨248, true, (12789/125000)⟩, ⟨469, true, (56517/200000)⟩, ⟨146, true, (282573/1000000)⟩, ⟨279, true, (56517/200000)⟩, ⟨127, true, (282573/1000000)⟩, ⟨245, true, (309943/1000000)⟩, ⟨45, true, (291471/1000000)⟩, ⟨25, true, (143559/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [45, 9, 12, 77, 24, 60, 55], ⟨468, true, (133603/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [45, 53, 29, 76, 9, 71], ⟨247, true, (61997/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [45, 49, 75, 32, 84, 25, 73], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [44, 5, 69, 21, 24, 57, 51], ⟨569, true, (174113/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [44, 5, 67, 22, 84, 29, 78], ⟨16, true, (59843/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [45, 54, 8, 3, 85, 30, 79], ⟨17, true, (21761/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [44, 2, 69, 74, 11, 75], ⟨246, true, (61997/500000)⟩⟩, ⟨.polynomial 21, [86, 83, 0], ⟨24, true, (154997/500000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (154997/500000)⟩, ⟨246, true, (61997/500000)⟩, ⟨17, true, (21761/125000)⟩, ⟨16, true, (59843/500000)⟩, ⟨569, true, (174113/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨247, true, (61997/500000)⟩, ⟨468, true, (133603/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨24, true, (154997/500000)⟩, ⟨17, true, (21761/125000)⟩, ⟨16, true, (59843/500000)⟩, ⟨569, true, (174113/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨247, true, (61997/500000)⟩, ⟨468, true, (133603/1000000)⟩, ⟨248, true, (12789/125000)⟩, ⟨469, true, (56517/200000)⟩, ⟨146, true, (282573/1000000)⟩, ⟨127, true, (282573/1000000)⟩, ⟨45, true, (291471/1000000)⟩, ⟨25, true, (143559/500000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨469, false, (1297/2000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 23, 24, 35, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 22, [51, 1, 30], ⟨14, true, (45011/125000)⟩⟩, ⟨.polynomial 23, [53, 50, 7], ⟨48, true, (319603/1000000)⟩⟩, ⟨.polynomial 24, [6, 44, 38], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 25, [8, 46, 36], ⟨245, true, (154997/500000)⟩⟩, ⟨.polynomial 26, [48, 44, 7], ⟨259, true, (360113/1000000)⟩⟩, ⟨.polynomial 27, [5, 19, 61, 50, 25], ⟨29, true, (108219/1000000)⟩⟩, ⟨.polynomial 0, [3, 13, 53, 52, 22], ⟨234, true, (28513/250000)⟩⟩, ⟨.polynomial 1, [3, 47, 52, 51, 24], ⟨246, true, (124001/1000000)⟩⟩]
def state8 : List Endpoint := [⟨246, true, (124001/1000000)⟩, ⟨234, true, (28513/250000)⟩, ⟨29, true, (108219/1000000)⟩, ⟨259, true, (360113/1000000)⟩, ⟨245, true, (154997/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (319603/1000000)⟩, ⟨14, true, (45011/125000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 3, [8, 38, 59, 54, 31], ⟨247, true, (124001/1000000)⟩⟩, ⟨.polynomial 4, [65, 22, 59, 55, 32], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 6, [55, 37, 0, 41, 27], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 28, [53, 62, 52, 10, 21, 63, 36], ⟨167, true, (49577/500000)⟩⟩, ⟨.polynomial 29, [41, 7, 40, 56, 20, 55, 33], ⟨679, true, (99159/1000000)⟩⟩, ⟨.polynomial 30, [24, 53, 47, 7, 65, 8, 32], ⟨56, true, (103583/1000000)⟩⟩, ⟨.polynomial 9, [49, 54, 23, 9, 48, 4, 33], ⟨156, true, (160329/1000000)⟩⟩, ⟨.polynomial 12, [27, 45, 58, 14, 69, 50, 35], ⟨57, true, (21597/200000)⟩⟩]
def state9 : List Endpoint := [⟨57, true, (21597/200000)⟩, ⟨156, true, (160329/1000000)⟩, ⟨56, true, (103583/1000000)⟩, ⟨679, true, (99159/1000000)⟩, ⟨167, true, (49577/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨247, true, (124001/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [9, 1, 54, 60, 13, 50, 36], ⟨356, true, (4073/25000)⟩⟩, ⟨.polynomial 14, [72, 69, 9], ⟨24, true, (310001/1000000)⟩⟩, ⟨.polynomial 31, [73, 4, 62], ⟨25, true, (289583/1000000)⟩⟩, ⟨.polynomial 15, [70, 3, 52], ⟨45, true, (58797/200000)⟩⟩, ⟨.polynomial 18, [11, 63, 53], ⟨245, true, (310001/1000000)⟩⟩, ⟨.polynomial 32, [63, 62, 9], ⟨127, true, (142577/500000)⟩⟩, ⟨.polynomial 33, [63, 62, 9], ⟨279, true, (285159/1000000)⟩⟩, ⟨.polynomial 34, [53, 52, 11], ⟨146, true, (142577/500000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (142577/500000)⟩, ⟨279, true, (285159/1000000)⟩, ⟨127, true, (142577/500000)⟩, ⟨245, true, (310001/1000000)⟩, ⟨45, true, (58797/200000)⟩, ⟨25, true, (289583/1000000)⟩, ⟨24, true, (310001/1000000)⟩, ⟨356, true, (4073/25000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 35, [53, 52, 11], ⟨469, true, (285159/1000000)⟩⟩, ⟨.polynomial 20, [23, 50], ⟨248, true, (52017/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 9, 12, 79, 24, 63, 58], ⟨468, true, (1689/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [50, 57, 28, 78, 9, 73], ⟨247, true, (62001/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [50, 54, 77, 30, 85, 25, 75], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 5, 71, 21, 24, 60, 56], ⟨569, true, (179901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [49, 5, 70, 22, 86, 29, 80], ⟨16, true, (121339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [50, 59, 8, 3, 87, 30, 81], ⟨17, true, (89947/500000)⟩⟩]
def state11 : List Endpoint := [⟨17, true, (89947/500000)⟩, ⟨16, true, (121339/1000000)⟩, ⟨569, true, (179901/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨247, true, (62001/500000)⟩, ⟨468, true, (1689/12500)⟩, ⟨248, true, (52017/500000)⟩, ⟨469, true, (285159/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨17, true, (89947/500000)⟩, ⟨16, true, (121339/1000000)⟩, ⟨569, true, (179901/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨247, true, (62001/500000)⟩, ⟨468, true, (1689/12500)⟩, ⟨248, true, (52017/500000)⟩, ⟨469, true, (285159/1000000)⟩, ⟨146, true, (142577/500000)⟩, ⟨127, true, (142577/500000)⟩, ⟨245, true, (310001/1000000)⟩, ⟨45, true, (58797/200000)⟩, ⟨25, true, (289583/1000000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (1297/2000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 21, 22, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [17, 2, 39, 43, 10, 44], ⟨246, true, (62001/500000)⟩⟩, ⟨.polynomial 21, [55, 52, 0], ⟨24, true, (155001/500000)⟩⟩, ⟨.polynomial 22, [52, 2, 31], ⟨14, true, (182947/500000)⟩⟩, ⟨.polynomial 23, [54, 51, 8], ⟨48, true, (2007/6250)⟩⟩, ⟨.polynomial 24, [7, 45, 39], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 26, [48, 44, 7], ⟨259, true, (365901/1000000)⟩⟩, ⟨.polynomial 27, [4, 20, 61, 50, 26], ⟨29, true, (1691/15625)⟩⟩, ⟨.polynomial 0, [2, 13, 53, 52, 23], ⟨234, true, (114721/1000000)⟩⟩]
def state12 : List Endpoint := [⟨234, true, (114721/1000000)⟩, ⟨29, true, (1691/15625)⟩, ⟨259, true, (365901/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨48, true, (2007/6250)⟩, ⟨14, true, (182947/500000)⟩, ⟨24, true, (155001/500000)⟩, ⟨246, true, (62001/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 28, [49, 58, 48, 5, 17, 59, 32], ⟨167, true, (25071/250000)⟩⟩, ⟨.polynomial 29, [37, 3, 36, 52, 16, 51, 30], ⟨679, true, (50143/500000)⟩⟩, ⟨.polynomial 30, [21, 49, 43, 3, 61, 4, 29], ⟨56, true, (52233/500000)⟩⟩, ⟨.polynomial 9, [45, 50, 19, 5, 44, 25, 30], ⟨156, true, (163273/1000000)⟩⟩, ⟨.polynomial 12, [24, 41, 54, 9, 65, 46, 32], ⟨57, true, (54431/500000)⟩⟩, ⟨.polynomial 13, [5, 1, 50, 56, 8, 46, 33], ⟨356, true, (163539/1000000)⟩⟩, ⟨.polynomial 31, [68, 3, 57], ⟨25, true, (145233/500000)⟩⟩, ⟨.polynomial 15, [65, 2, 47], ⟨45, true, (147431/500000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (147431/500000)⟩, ⟨25, true, (145233/500000)⟩, ⟨356, true, (163539/1000000)⟩, ⟨57, true, (54431/500000)⟩, ⟨156, true, (163273/1000000)⟩, ⟨56, true, (52233/500000)⟩, ⟨679, true, (50143/500000)⟩, ⟨167, true, (25071/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 32, [57, 56, 7], ⟨127, true, (71571/250000)⟩⟩, ⟨.polynomial 33, [57, 56, 7], ⟨279, true, (143143/500000)⟩⟩, ⟨.polynomial 34, [47, 46, 9], ⟨146, true, (71571/250000)⟩⟩, ⟨.polynomial 35, [47, 46, 9], ⟨469, true, (143143/500000)⟩⟩, ⟨.polynomial 20, [16, 44], ⟨248, true, (6533/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [44, 7, 10, 73, 17, 57, 52], ⟨468, true, (135563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [44, 47, 70, 23, 78, 17, 68], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [43, 4, 64, 22, 17, 53, 49], ⟨569, true, (22767/125000)⟩⟩]
def state14 : List Endpoint := [⟨569, true, (22767/125000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨468, true, (135563/1000000)⟩, ⟨248, true, (6533/62500)⟩, ⟨469, true, (143143/500000)⟩, ⟨146, true, (71571/250000)⟩, ⟨279, true, (143143/500000)⟩, ⟨127, true, (71571/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [43, 4, 63, 23, 79, 21, 73], ⟨16, true, (24391/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [44, 52, 7, 29, 80, 22, 74], ⟨17, true, (91067/500000)⟩⟩, ⟨.polynomial 22, [76, 0, 55], ⟨14, true, (184067/500000)⟩⟩, ⟨.polynomial 23, [78, 75, 5], ⟨48, true, (321563/1000000)⟩⟩, ⟨.polynomial 24, [5, 69, 63], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 26, [72, 68, 5], ⟨259, true, (46017/125000)⟩⟩, ⟨.polynomial 0, [1, 9, 76, 75, 46], ⟨234, true, (57453/500000)⟩⟩, ⟨.polynomial 28, [72, 81, 71, 4, 14, 82, 55], ⟨167, true, (50369/500000)⟩⟩]
def state15 : List Endpoint := [⟨167, true, (50369/500000)⟩, ⟨234, true, (57453/500000)⟩, ⟨259, true, (46017/125000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨48, true, (321563/1000000)⟩, ⟨14, true, (184067/500000)⟩, ⟨17, true, (91067/500000)⟩, ⟨16, true, (24391/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨167, true, (50369/500000)⟩, ⟨234, true, (57453/500000)⟩, ⟨259, true, (46017/125000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨48, true, (321563/1000000)⟩, ⟨14, true, (184067/500000)⟩, ⟨16, true, (24391/200000)⟩, ⟨469, true, (143143/500000)⟩, ⟨146, true, (71571/250000)⟩, ⟨45, true, (147431/500000)⟩, ⟨25, true, (145233/500000)⟩, ⟨29, true, (1691/15625)⟩, ⟨246, true, (62001/500000)⟩, ⟨247, true, (62001/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (1297/2000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 7, 12, 13, 16, 17, 25, 31, 36, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [28, 2, 27, 43, 7, 42, 21], ⟨679, true, (100739/1000000)⟩⟩, ⟨.polynomial 30, [10, 40, 34, 12, 52, 3, 20], ⟨56, true, (26199/250000)⟩⟩, ⟨.polynomial 9, [36, 41, 10, 4, 35, 17, 21], ⟨156, true, (6579/40000)⟩⟩, ⟨.polynomial 12, [13, 32, 45, 8, 56, 37, 23], ⟨57, true, (54597/500000)⟩⟩, ⟨.polynomial 13, [5, 1, 41, 47, 7, 37, 24], ⟨356, true, (32749/200000)⟩⟩, ⟨.polynomial 31, [59, 3, 48], ⟨25, true, (72699/250000)⟩⟩, ⟨.polynomial 15, [56, 2, 38], ⟨45, true, (147597/500000)⟩⟩, ⟨.polynomial 32, [48, 47, 7], ⟨127, true, (143369/500000)⟩⟩]
def state16 : List Endpoint := [⟨127, true, (143369/500000)⟩, ⟨45, true, (147597/500000)⟩, ⟨25, true, (72699/250000)⟩, ⟨356, true, (32749/200000)⟩, ⟨57, true, (54597/500000)⟩, ⟨156, true, (6579/40000)⟩, ⟨56, true, (26199/250000)⟩, ⟨679, true, (100739/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [48, 47, 7], ⟨279, true, (286739/1000000)⟩⟩, ⟨.polynomial 34, [38, 37, 9], ⟨146, true, (143369/500000)⟩⟩, ⟨.polynomial 35, [38, 37, 9], ⟨469, true, (286739/1000000)⟩⟩, ⟨.polynomial 20, [15, 35], ⟨248, true, (104673/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [35, 7, 10, 64, 16, 48, 43], ⟨468, true, (135699/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [35, 38, 61, 19, 69, 16, 59], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [34, 4, 55, 26, 16, 44, 40], ⟨569, true, (5719/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [34, 4, 54, 27, 70, 20, 64], ⟨16, true, (7637/62500)⟩⟩]
def state17 : List Endpoint := [⟨16, true, (7637/62500)⟩, ⟨569, true, (5719/31250)⟩, ⟨236, true, (14901/125000)⟩, ⟨468, true, (135699/1000000)⟩, ⟨248, true, (104673/1000000)⟩, ⟨469, true, (286739/1000000)⟩, ⟨146, true, (143369/500000)⟩, ⟨279, true, (286739/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [35, 43, 7, 29, 71, 21, 65], ⟨17, true, (5719/31250)⟩⟩, ⟨.polynomial 22, [67, 0, 46], ⟨14, true, (23063/62500)⟩⟩, ⟨.polynomial 23, [69, 66, 5], ⟨48, true, (321699/1000000)⟩⟩, ⟨.polynomial 24, [5, 60, 54], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 26, [63, 59, 5], ⟨259, true, (23063/62500)⟩⟩, ⟨.polynomial 0, [1, 9, 67, 66, 38], ⟨234, true, (114959/1000000)⟩⟩, ⟨.polynomial 28, [63, 72, 62, 4, 14, 73, 46], ⟨167, true, (100917/1000000)⟩⟩, ⟨.polynomial 29, [51, 2, 50, 66, 12, 65, 44], ⟨679, true, (50459/500000)⟩⟩]
def state18 : List Endpoint := [⟨679, true, (50459/500000)⟩, ⟨167, true, (100917/1000000)⟩, ⟨234, true, (114959/1000000)⟩, ⟨259, true, (23063/62500)⟩, ⟨123, true, (38151/125000)⟩, ⟨48, true, (321699/1000000)⟩, ⟨14, true, (23063/62500)⟩, ⟨17, true, (5719/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 30, [17, 63, 57, 35, 75, 3, 43], ⟨56, true, (26231/250000)⟩⟩, ⟨.polynomial 9, [59, 64, 15, 4, 58, 40, 44], ⟨156, true, (164951/1000000)⟩⟩, ⟨.polynomial 12, [20, 55, 68, 8, 79, 60, 46], ⟨57, true, (109321/1000000)⟩⟩, ⟨.polynomial 13, [5, 1, 64, 70, 7, 60, 47], ⟨356, true, (163819/1000000)⟩⟩, ⟨.polynomial 31, [82, 3, 71], ⟨25, true, (72731/250000)⟩⟩, ⟨.polynomial 15, [79, 2, 61], ⟨45, true, (295321/1000000)⟩⟩, ⟨.polynomial 32, [71, 70, 7], ⟨127, true, (286917/1000000)⟩⟩, ⟨.polynomial 33, [71, 70, 7], ⟨279, true, (143459/500000)⟩⟩]
def state19 : List Endpoint := [⟨279, true, (143459/500000)⟩, ⟨127, true, (286917/1000000)⟩, ⟨45, true, (295321/1000000)⟩, ⟨25, true, (72731/250000)⟩, ⟨356, true, (163819/1000000)⟩, ⟨57, true, (109321/1000000)⟩, ⟨156, true, (164951/1000000)⟩, ⟨56, true, (26231/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [61, 60, 9], ⟨146, true, (286917/1000000)⟩⟩, ⟨.polynomial 35, [61, 60, 9], ⟨469, true, (143459/500000)⟩⟩, ⟨.polynomial 20, [15, 58], ⟨248, true, (104717/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 7, 10, 87, 16, 71, 66], ⟨468, true, (2121/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [58, 61, 84, 20, 92, 16, 82], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 4, 78, 49, 16, 67, 63], ⟨569, true, (3667/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 65, 6, 51, 93, 20, 87], ⟨17, true, (3667/20000)⟩⟩, ⟨.polynomial 22, [89, 0, 68], ⟨14, true, (7387/20000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (7387/20000)⟩, ⟨17, true, (3667/20000)⟩, ⟨569, true, (3667/20000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨468, true, (2121/15625)⟩, ⟨248, true, (104717/1000000)⟩, ⟨469, true, (143459/500000)⟩, ⟨146, true, (286917/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨14, true, (7387/20000)⟩, ⟨569, true, (3667/20000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨468, true, (2121/15625)⟩, ⟨248, true, (104717/1000000)⟩, ⟨469, true, (143459/500000)⟩, ⟨146, true, (286917/1000000)⟩, ⟨127, true, (286917/1000000)⟩, ⟨45, true, (295321/1000000)⟩, ⟨25, true, (72731/250000)⟩, ⟨29, true, (1691/15625)⟩, ⟨246, true, (62001/500000)⟩, ⟨247, true, (62001/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (1297/2000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 23, [48, 45, 3], ⟨48, true, (20109/62500)⟩⟩, ⟨.polynomial 24, [3, 39, 33], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 26, [42, 38, 3], ⟨259, true, (7387/20000)⟩⟩, ⟨.polynomial 0, [1, 7, 46, 45, 19], ⟨234, true, (4599/40000)⟩⟩, ⟨.polynomial 28, [42, 51, 41, 4, 11, 52, 26], ⟨167, true, (25247/250000)⟩⟩, ⟨.polynomial 29, [30, 2, 29, 45, 10, 44, 25], ⟨679, true, (25247/250000)⟩⟩, ⟨.polynomial 30, [14, 42, 36, 16, 54, 3, 24], ⟨56, true, (104973/1000000)⟩⟩, ⟨.polynomial 9, [38, 43, 13, 4, 37, 21, 25], ⟨156, true, (82569/500000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (82569/500000)⟩, ⟨56, true, (104973/1000000)⟩, ⟨679, true, (25247/250000)⟩, ⟨167, true, (25247/250000)⟩, ⟨234, true, (4599/40000)⟩, ⟨259, true, (7387/20000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨48, true, (20109/62500)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 12, [17, 34, 47, 8, 58, 39, 27], ⟨57, true, (109371/1000000)⟩⟩, ⟨.polynomial 13, [5, 1, 43, 49, 7, 39, 28], ⟨356, true, (163847/1000000)⟩⟩, ⟨.polynomial 31, [61, 3, 50], ⟨25, true, (290973/1000000)⟩⟩, ⟨.polynomial 15, [58, 2, 40], ⟨45, true, (295371/1000000)⟩⟩, ⟨.polynomial 32, [50, 49, 7], ⟨127, true, (71747/250000)⟩⟩, ⟨.polynomial 33, [50, 49, 7], ⟨279, true, (71747/250000)⟩⟩, ⟨.polynomial 34, [40, 39, 9], ⟨146, true, (71747/250000)⟩⟩, ⟨.polynomial 35, [40, 39, 9], ⟨469, true, (71747/250000)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (71747/250000)⟩, ⟨146, true, (71747/250000)⟩, ⟨279, true, (71747/250000)⟩, ⟨127, true, (71747/250000)⟩, ⟨45, true, (295371/1000000)⟩, ⟨25, true, (290973/1000000)⟩, ⟨356, true, (163847/1000000)⟩, ⟨57, true, (109371/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [15, 38], ⟨248, true, (104731/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [38, 7, 10, 66, 16, 50, 45], ⟨468, true, (1697/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [37, 3, 56, 29, 15, 45, 41], ⟨569, true, (45871/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [37, 43, 5, 31, 71, 19, 65], ⟨17, true, (45871/250000)⟩⟩, ⟨.polynomial 22, [67, 0, 46], ⟨14, true, (92371/250000)⟩⟩, ⟨.polynomial 23, [69, 66, 3], ⟨48, true, (2011/6250)⟩⟩, ⟨.polynomial 26, [62, 58, 3], ⟨259, true, (92371/250000)⟩⟩, ⟨.polynomial 0, [21, 6, 66, 65, 39], ⟨234, true, (5749/50000)⟩⟩]
def state23 : List Endpoint := [⟨234, true, (5749/50000)⟩, ⟨259, true, (92371/250000)⟩, ⟨48, true, (2011/6250)⟩, ⟨14, true, (92371/250000)⟩, ⟨17, true, (45871/250000)⟩, ⟨569, true, (45871/250000)⟩, ⟨468, true, (1697/12500)⟩, ⟨248, true, (104731/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 28, [62, 71, 61, 3, 11, 72, 46], ⟨167, true, (20203/200000)⟩⟩, ⟨.polynomial 29, [50, 2, 49, 65, 9, 64, 45], ⟨679, true, (20203/200000)⟩⟩, ⟨.polynomial 30, [14, 62, 56, 36, 74, 3, 44], ⟨56, true, (104993/1000000)⟩⟩, ⟨.polynomial 9, [58, 63, 12, 4, 57, 41, 45], ⟨156, true, (41303/250000)⟩⟩, ⟨.polynomial 12, [17, 54, 67, 7, 78, 59, 47], ⟨57, true, (109391/1000000)⟩⟩, ⟨.polynomial 13, [5, 1, 63, 69, 27, 59, 48], ⟨356, true, (163857/1000000)⟩⟩, ⟨.polynomial 15, [77, 1, 59], ⟨45, true, (295391/1000000)⟩⟩, ⟨.polynomial 32, [69, 68, 6], ⟨127, true, (57403/200000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (57403/200000)⟩, ⟨45, true, (295391/1000000)⟩, ⟨356, true, (163857/1000000)⟩, ⟨57, true, (109391/1000000)⟩, ⟨156, true, (41303/250000)⟩, ⟨56, true, (104993/1000000)⟩, ⟨679, true, (20203/200000)⟩, ⟨167, true, (20203/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨127, true, (57403/200000)⟩, ⟨45, true, (295391/1000000)⟩, ⟨356, true, (163857/1000000)⟩, ⟨156, true, (41303/250000)⟩, ⟨56, true, (104993/1000000)⟩, ⟨679, true, (20203/200000)⟩, ⟨167, true, (20203/200000)⟩, ⟨234, true, (5749/50000)⟩, ⟨259, true, (92371/250000)⟩, ⟨48, true, (2011/6250)⟩, ⟨14, true, (92371/250000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨29, true, (1691/15625)⟩, ⟨246, true, (62001/500000)⟩, ⟨247, true, (62001/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (1297/2000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 30, 34, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 33, [39, 38, 5], ⟨279, true, (57403/200000)⟩⟩, ⟨.polynomial 34, [30, 29, 7], ⟨146, true, (57403/200000)⟩⟩, ⟨.polynomial 35, [30, 29, 7], ⟨469, true, (57403/200000)⟩⟩, ⟨.polynomial 20, [12, 28], ⟨248, true, (104737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [28, 6, 8, 55, 13, 39, 35], ⟨468, true, (27153/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [27, 3, 45, 19, 13, 35, 31], ⟨569, true, (11471/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [27, 33, 5, 21, 58, 16, 54], ⟨17, true, (11471/62500)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [27, 10, 47, 49, 14, 44, 43], ⟨346, true, (150211/1000000)⟩⟩]
def state25 : List Endpoint := [⟨346, true, (150211/1000000)⟩, ⟨17, true, (11471/62500)⟩, ⟨569, true, (11471/62500)⟩, ⟨468, true, (27153/200000)⟩, ⟨248, true, (104737/1000000)⟩, ⟨469, true, (57403/200000)⟩, ⟨146, true, (57403/200000)⟩, ⟨279, true, (57403/200000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 22, [57, 1, 37], ⟨14, true, (5774/15625)⟩⟩, ⟨.polynomial 23, [59, 56, 4], ⟨48, true, (64353/200000)⟩⟩, ⟨.polynomial 26, [52, 48, 4], ⟨259, true, (5774/15625)⟩⟩, ⟨.polynomial 0, [22, 7, 56, 55, 30], ⟨234, true, (114983/1000000)⟩⟩, ⟨.polynomial 28, [52, 61, 51, 3, 12, 62, 37], ⟨167, true, (50513/500000)⟩⟩, ⟨.polynomial 29, [41, 2, 40, 55, 10, 54, 36], ⟨679, true, (50513/500000)⟩⟩, ⟨.polynomial 30, [15, 52, 46, 27, 64, 3, 35], ⟨56, true, (21/200)⟩⟩, ⟨.polynomial 9, [48, 53, 13, 4, 47, 32, 36], ⟨156, true, (4131/25000)⟩⟩]
def state26 : List Endpoint := [⟨156, true, (4131/25000)⟩, ⟨56, true, (21/200)⟩, ⟨679, true, (50513/500000)⟩, ⟨167, true, (50513/500000)⟩, ⟨234, true, (114983/1000000)⟩, ⟨259, true, (5774/15625)⟩, ⟨48, true, (64353/200000)⟩, ⟨14, true, (5774/15625)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [32, 28, 33, 8, 59, 50, 38], ⟨369, true, (6481/62500)⟩⟩, ⟨.polynomial 13, [5, 1, 53, 59, 28, 49, 39], ⟨356, true, (163861/1000000)⟩⟩, ⟨.polynomial 37, [30, 56, 1], ⟨239, true, (63181/200000)⟩⟩, ⟨.polynomial 32, [59, 58, 6], ⟨127, true, (143513/500000)⟩⟩, ⟨.polynomial 33, [59, 58, 6], ⟨279, true, (143513/500000)⟩⟩, ⟨.polynomial 34, [50, 49, 8], ⟨146, true, (143513/500000)⟩⟩, ⟨.polynomial 35, [50, 49, 8], ⟨469, true, (143513/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 5, 8, 74, 13, 58, 54], ⟨468, true, (135767/1000000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (135767/1000000)⟩, ⟨469, true, (143513/500000)⟩, ⟨146, true, (143513/500000)⟩, ⟨279, true, (143513/500000)⟩, ⟨127, true, (143513/500000)⟩, ⟨239, true, (63181/200000)⟩, ⟨356, true, (163861/1000000)⟩, ⟨369, true, (6481/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨468, true, (135767/1000000)⟩, ⟨469, true, (143513/500000)⟩, ⟨146, true, (143513/500000)⟩, ⟨279, true, (143513/500000)⟩, ⟨127, true, (143513/500000)⟩, ⟨239, true, (63181/200000)⟩, ⟨679, true, (50513/500000)⟩, ⟨234, true, (114983/1000000)⟩, ⟨259, true, (5774/15625)⟩, ⟨14, true, (5774/15625)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨246, true, (62001/500000)⟩, ⟨247, true, (62001/500000)⟩, ⟨469, false, (1297/2000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 10, 12, 13, 15, 35, 36, 38, 39, 42, 45, 46, 47, 49, 50, 51, 52, 53, 54, 58, 59, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [16, 2, 28, 12, 8, 23, 19], ⟨569, true, (183557/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [16, 2, 27, 13, 40, 10, 36], ⟨16, true, (122341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [17, 22, 5, 15, 41, 11, 37], ⟨17, true, (183557/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [17, 9, 23, 24, 10, 14, 8], ⟨237, true, (72201/500000)⟩⟩, ⟨.polynomial 38, [42, 2, 28], ⟨13, true, (308341/1000000)⟩⟩, ⟨.polynomial 22, [41, 2, 27], ⟨14, true, (369557/1000000)⟩⟩, ⟨.polynomial 23, [43, 40, 6], ⟨48, true, (321767/1000000)⟩⟩, ⟨.polynomial 26, [37, 33, 6], ⟨259, true, (369557/1000000)⟩⟩]
def state28 : List Endpoint := [⟨259, true, (369557/1000000)⟩, ⟨48, true, (321767/1000000)⟩, ⟨14, true, (369557/1000000)⟩, ⟨13, true, (308341/1000000)⟩, ⟨237, true, (72201/500000)⟩, ⟨17, true, (183557/1000000)⟩, ⟨16, true, (122341/1000000)⟩, ⟨569, true, (183557/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 28, [36, 44, 35, 2, 12, 45, 26], ⟨167, true, (10103/100000)⟩⟩, ⟨.polynomial 29, [30, 1, 29, 39, 10, 38, 26], ⟨679, true, (10103/100000)⟩⟩, ⟨.polynomial 32, [38, 37, 1], ⟨127, true, (28703/100000)⟩⟩, ⟨.polynomial 33, [38, 37, 1], ⟨279, true, (28703/100000)⟩⟩, ⟨.polynomial 34, [34, 33, 3], ⟨146, true, (28703/100000)⟩⟩, ⟨.polynomial 35, [34, 33, 3], ⟨469, true, (28703/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [30, 1, 42, 26, 6, 37, 33], ⟨569, true, (36713/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [30, 1, 41, 27, 54, 9, 50], ⟨16, true, (122343/1000000)⟩⟩]
def state29 : List Endpoint := [⟨16, true, (122343/1000000)⟩, ⟨569, true, (36713/200000)⟩, ⟨469, true, (28703/100000)⟩, ⟨146, true, (28703/100000)⟩, ⟨279, true, (28703/100000)⟩, ⟨127, true, (28703/100000)⟩, ⟨679, true, (10103/100000)⟩, ⟨167, true, (10103/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [31, 36, 4, 29, 55, 10, 51], ⟨17, true, (36713/200000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (36713/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-308341/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-321767/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-369557/1000000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-63181/200000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305209/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-369557/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-119209/1000000),[])]
def factor9 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-36713/200000),[])]
def factor10 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-122343/1000000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-72201/500000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-36713/200000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-28703/100000),[])]
def factor18 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-28703/100000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor22 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-28703/100000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor25 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor26 : Polynomial := [(-1,[6]), (1,[1])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5]),(-1,[3])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (308341/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((308341/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (321767/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((321767/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (369557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((369557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (63181/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((63181/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (369557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((369557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (36713/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((36713/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (122343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((122343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (72201/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((72201/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (36713/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((36713/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (28703/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((28703/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (28703/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((28703/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (28703/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((28703/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t6
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((30421/200000),(505937/1000000)), ((143061/500000),(262383/500000)), ((152089/250000),(435531/500000)), ((521097/1000000),(435531/500000)), ((7852/15625),(435531/500000)), ((22617/40000),(174953/200000)), ((143061/500000),(262383/500000)), ((48911/200000),(253733/500000)), ((244589/500000),(220/251)), ((447611/1000000),(781333/1000000)), ((782799/1000000),1), ((30421/200000),(137903/250000)), ((128691/1000000),(21987/62500)), ((183003/250000),1)]

def box0 : Box := [((31/251),(253469/500000)), ((31/251),(528279/1000000)), ((43941/100000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((246531/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(69341/125000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(104941/200000)⟩, ⟨0,5,true,(95059/200000)⟩, ⟨1,11,false,(69341/125000)⟩, ⟨2,0,false,(253469/500000)⟩, ⟨2,5,true,(246531/500000)⟩, ⟨3,1,false,(56059/100000)⟩, ⟨3,2,true,(43941/100000)⟩, ⟨4,1,false,(528279/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(253469/500000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((479307/1000000),(220/251)), ((246531/500000),(220/251)), ((31/251),(220/251)), ((79157/500000),(199411/250000)), ((31/251),(220/251)), ((31/251),(220/251)), ((81533/125000),1), ((31/251),(69341/125000)), ((31/251),(253469/500000)), ((719109/1000000),1)]
def cutGroup1 : List Cut := [⟨4,2,true,(471721/1000000)⟩, ⟨5,12,false,(553493/1000000)⟩, ⟨5,13,true,(719109/1000000)⟩, ⟨6,4,true,(479307/1000000)⟩, ⟨6,12,false,(253469/500000)⟩, ⟨7,10,true,(81533/125000)⟩, ⟨8,7,true,(79157/500000)⟩, ⟨9,7,false,(199411/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(253469/500000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((479307/1000000),(220/251)), ((246531/500000),(220/251)), ((43301/200000),(153019/250000)), ((43301/200000),(303957/500000)), ((121891/500000),(220/251)), ((191771/1000000),(156699/200000)), ((81533/125000),1), ((31/251),(69341/125000)), ((31/251),(253469/500000)), ((719109/1000000),1)]
def cutGroup2 : List Cut := [⟨10,6,true,(40619/250000)⟩, ⟨11,6,false,(153019/250000)⟩, ⟨11,7,false,(303957/500000)⟩, ⟨12,9,true,(191771/1000000)⟩, ⟨13,8,true,(121891/500000)⟩, ⟨14,9,false,(156699/200000)⟩, ⟨15,7,true,(43301/200000)⟩, ⟨16,6,true,(43301/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(253469/500000)), ((31/251),(528279/1000000)), ((479307/1000000),(220/251)), ((23343/55000),(220/251)), ((479307/1000000),(220/251)), ((246531/500000),(220/251)), ((43301/200000),(153019/250000)), ((43301/200000),(117893/200000)), ((419561/1000000),(220/251)), ((80501/200000),(156699/200000)), ((81533/125000),1), ((31/251),(69341/125000)), ((31/251),(253469/500000)), ((719109/1000000),1)]
def cutGroup3 : List Cut := [⟨17,8,true,(3387/12500)⟩, ⟨18,7,false,(117893/200000)⟩, ⟨19,9,true,(298041/1000000)⟩, ⟨20,8,true,(322549/1000000)⟩, ⟨21,9,true,(80501/200000)⟩, ⟨22,8,true,(82107/200000)⟩, ⟨23,2,true,(479307/1000000)⟩, ⟨24,8,true,(419561/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((140911/1000000),(253469/500000)), ((43301/200000),(528279/1000000)), ((21711/40000),(220/251)), ((94959/200000),(220/251)), ((479307/1000000),(220/251)), ((21711/40000),(220/251)), ((43301/200000),(528279/1000000)), ((43301/200000),(580439/1000000)), ((419561/1000000),(220/251)), ((419561/1000000),(156699/200000)), ((81533/125000),1), ((31/251),(69341/125000)), ((31/251),(253469/500000)), ((719109/1000000),1)]
def cutGroup4 : List Cut := [⟨25,7,false,(580439/1000000)⟩, ⟨25,9,true,(419561/1000000)⟩, ⟨26,1,true,(43301/200000)⟩, ⟨26,6,false,(528279/1000000)⟩, ⟨27,3,true,(94959/200000)⟩, ⟨28,2,true,(21711/40000)⟩, ⟨28,5,true,(21711/40000)⟩, ⟨29,0,true,(140911/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((140911/1000000),(253469/500000)), ((43301/200000),(528279/1000000)), ((7059/12500),(87357/100000)), ((94959/200000),(220/251)), ((48371/100000),(220/251)), ((21711/40000),(220/251)), ((43301/200000),(528279/1000000)), ((43301/200000),(580439/1000000)), ((419561/1000000),(220/251)), ((419561/1000000),(156699/200000)), ((740803/1000000),1), ((140911/1000000),(69341/125000)), ((12643/100000),(404997/1000000)), ((362271/500000),1)]
def cutGroup5 : List Cut := [⟨30,12,true,(12643/100000)⟩, ⟨31,11,true,(140911/1000000)⟩, ⟨4,2,true,(7059/12500)⟩, ⟨5,12,false,(404997/1000000)⟩, ⟨5,13,true,(362271/500000)⟩, ⟨6,4,true,(48371/100000)⟩, ⟨7,2,false,(87357/100000)⟩, ⟨7,10,true,(740803/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((140911/1000000),(253469/500000)), ((43301/200000),(528279/1000000)), ((7059/12500),(87357/100000)), ((94959/200000),(220/251)), ((48371/100000),(220/251)), ((21711/40000),(876011/1000000)), ((259743/1000000),(528279/1000000)), ((233911/1000000),(276221/500000)), ((432967/1000000),(220/251)), ((419911/1000000),(156687/200000)), ((740803/1000000),1), ((140911/1000000),(69341/125000)), ((12643/100000),(404997/1000000)), ((362271/500000),1)]
def cutGroup6 : List Cut := [⟨32,5,false,(876011/1000000)⟩, ⟨11,7,false,(276221/500000)⟩, ⟨14,9,false,(156687/200000)⟩, ⟨15,7,true,(233911/1000000)⟩, ⟨16,6,true,(259743/1000000)⟩, ⟨20,8,true,(421613/1000000)⟩, ⟨21,9,true,(419911/1000000)⟩, ⟨22,8,true,(432967/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((70769/500000),(253469/500000)), ((43301/200000),(528279/1000000)), ((7059/12500),(873379/1000000)), ((94959/200000),(437747/500000)), ((48371/100000),(873379/1000000)), ((21711/40000),(437747/500000)), ((259743/1000000),(528279/1000000)), ((233911/1000000),(276221/500000)), ((432967/1000000),(220/251)), ((419911/1000000),(156687/200000)), ((740803/1000000),1), ((70769/500000),(69341/125000)), ((12643/100000),(404997/1000000)), ((362271/500000),1)]
def cutGroup7 : List Cut := [⟨33,3,false,(876011/1000000)⟩, ⟨23,4,false,(87357/100000)⟩, ⟨34,0,true,(70769/500000)⟩, ⟨35,11,true,(70769/500000)⟩, ⟨36,2,false,(873379/1000000)⟩, ⟨37,4,false,(873379/1000000)⟩, ⟨38,3,false,(437747/500000)⟩, ⟨39,5,false,(437747/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((30311/200000),(253469/500000)), ((259743/1000000),(528279/1000000)), ((7059/12500),(873379/1000000)), ((7852/15625),(873379/1000000)), ((48371/100000),(873379/1000000)), ((139047/250000),(437747/500000)), ((259743/1000000),(528279/1000000)), ((233911/1000000),(276221/500000)), ((462799/1000000),(220/251)), ((436967/1000000),(156687/200000)), ((740803/1000000),1), ((70769/500000),(69341/125000)), ((12671/100000),(404997/1000000)), ((362271/500000),1)]
def cutGroup8 : List Cut := [⟨40,12,true,(12671/100000)⟩, ⟨24,8,true,(462799/1000000)⟩, ⟨25,9,true,(436967/1000000)⟩, ⟨26,1,true,(259743/1000000)⟩, ⟨41,3,false,(873379/1000000)⟩, ⟨27,3,true,(7852/15625)⟩, ⟨28,5,true,(139047/250000)⟩, ⟨29,0,true,(30311/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((30311/200000),(505937/1000000)), ((259743/1000000),(262383/500000)), ((152089/250000),(873379/1000000)), ((7852/15625),(873379/1000000)), ((48371/100000),(873379/1000000)), ((139047/250000),(437747/500000)), ((259743/1000000),(528279/1000000)), ((233911/1000000),(276221/500000)), ((462799/1000000),(220/251)), ((436967/1000000),(156687/200000)), ((740803/1000000),1), ((30311/200000),(137903/250000)), ((128463/1000000),(21987/62500)), ((362271/500000),1)]
def cutGroup9 : List Cut := [⟨1,11,false,(137903/250000)⟩, ⟨2,0,false,(505937/1000000)⟩, ⟨30,12,true,(128463/1000000)⟩, ⟨31,11,true,(30311/200000)⟩, ⟨3,2,true,(17989/31250)⟩, ⟨4,1,false,(262383/500000)⟩, ⟨4,2,true,(152089/250000)⟩, ⟨5,12,false,(21987/62500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((30311/200000),(505937/1000000)), ((259743/1000000),(262383/500000)), ((152089/250000),(21779/25000)), ((7852/15625),(873379/1000000)), ((122057/250000),(873379/1000000)), ((139047/250000),(437577/500000)), ((259743/1000000),(528279/1000000)), ((48911/200000),(253733/500000)), ((462799/1000000),(220/251)), ((436967/1000000),(781333/1000000)), ((782799/1000000),1), ((30311/200000),(137903/250000)), ((128463/1000000),(21987/62500)), ((183003/250000),1)]
def cutGroup10 : List Cut := [⟨5,13,true,(183003/250000)⟩, ⟨6,4,true,(122057/250000)⟩, ⟨7,2,false,(21779/25000)⟩, ⟨7,10,true,(782799/1000000)⟩, ⟨32,5,false,(437577/500000)⟩, ⟨11,7,false,(253733/500000)⟩, ⟨14,9,false,(781333/1000000)⟩, ⟨15,7,true,(48911/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((30421/200000),(505937/1000000)), ((259743/1000000),(262383/500000)), ((152089/250000),(435531/500000)), ((7852/15625),(873379/1000000)), ((122057/250000),(435531/500000)), ((139047/250000),(174953/200000)), ((143061/500000),(528279/1000000)), ((48911/200000),(253733/500000)), ((462799/1000000),(220/251)), ((436967/1000000),(781333/1000000)), ((782799/1000000),1), ((30421/200000),(137903/250000)), ((128691/1000000),(21987/62500)), ((183003/250000),1)]
def cutGroup11 : List Cut := [⟨16,6,true,(143061/500000)⟩, ⟨23,4,false,(21779/25000)⟩, ⟨34,0,true,(30421/200000)⟩, ⟨35,11,true,(30421/200000)⟩, ⟨36,2,false,(435531/500000)⟩, ⟨37,4,false,(435531/500000)⟩, ⟨39,5,false,(174953/200000)⟩, ⟨40,12,true,(128691/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨24,8,true,(244589/500000)⟩, ⟨25,9,true,(447611/1000000)⟩, ⟨26,1,true,(143061/500000)⟩, ⟨26,6,false,(262383/500000)⟩, ⟨41,3,false,(435531/500000)⟩, ⟨41,4,true,(7852/15625)⟩, ⟨27,3,true,(521097/1000000)⟩, ⟨28,5,true,(22617/40000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBHP hBPS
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  exact coordinate_bounds p hs hstate30


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-98343843787/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-20455496871/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-6854403359/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-101879948603/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((10174050393/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-20918532557/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-3735736019/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-2168573297/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,1,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-54534851179/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-88597128813/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((82809330057/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: tb11
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (0,4,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb18 := (Bracket.fact (2,5,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (2,5,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (0,8,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    apply Bracket.fact_intro (3,9,7) false
    change sarea (W 3) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (3,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (3,9,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,9,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((29247/50000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (3,9,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨128, false, (391151908667/500000000000)⟩, ⟨259, false, (742371/1000000)⟩, ⟨249, false, (425505080861/500000000000)⟩, ⟨124, false, (436852745117/500000000000)⟩, ⟨245, false, (300554741309/500000000000)⟩, ⟨239, false, (29247/50000)⟩, ⟨123, false, (5116850391/10000000000)⟩, ⟨235, false, (29247/50000)⟩, ⟨234, false, (12737975157/25000000000)⟩, ⟨18, false, (36133/50000)⟩, ⟨15, false, (15737041623/25000000000)⟩, ⟨14, false, (36133/50000)⟩, ⟨45, false, (10351034191/15625000000)⟩, ⟨13, false, (15737041623/25000000000)⟩, ⟨34, false, (3295934051/4000000000)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1985872831/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (25789068479/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (32925785229/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (8169667251/20000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (138703424791/250000000000)⟩, ⟨34, true, (5884117143/15625000000)⟩, ⟨29, true, (129794569617/1000000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (31903843463/100000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,1,8) false (391151908667/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((391151908667/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (742371/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((742371/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (425505080861/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((425505080861/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (436852745117/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((436852745117/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (300554741309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((300554741309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (29247/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((29247/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (5116850391/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((5116850391/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (29247/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((29247/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (12737975157/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((12737975157/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (36133/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((36133/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (15737041623/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((15737041623/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (36133/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((36133/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (10351034191/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((10351034191/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (15737041623/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((15737041623/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3295934051/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3295934051/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (1985872831/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1985872831/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (25789068479/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-25789068479/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (32925785229/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-32925785229/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (8169667251/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-8169667251/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (138703424791/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-138703424791/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (5884117143/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-5884117143/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (129794569617/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-129794569617/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (31903843463/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-31903843463/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [47, 43, 46, 44, 0], ⟨234, true, (115669/1000000)⟩⟩, ⟨.polynomial 1, [46, 36, 43, 41, 2], ⟨246, true, (121891/1000000)⟩⟩, ⟨.polynomial 2, [66, 33, 59, 48, 9], ⟨38, true, (25749/250000)⟩⟩, ⟨.polynomial 3, [50, 36, 49, 37, 11], ⟨138, true, (147081/1000000)⟩⟩, ⟨.polynomial 4, [62, 28, 56, 38, 15], ⟨347, true, (116259/1000000)⟩⟩, ⟨.polynomial 5, [67, 28, 54, 49, 16], ⟨129, true, (101279/1000000)⟩⟩, ⟨.polynomial 6, [62, 24, 55, 38, 16], ⟨139, true, (117421/1000000)⟩⟩, ⟨.polynomial 7, [49, 25, 1, 33, 8], ⟨149, true, (24907/250000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (24907/250000)⟩, ⟨139, true, (117421/1000000)⟩, ⟨129, true, (101279/1000000)⟩, ⟨347, true, (116259/1000000)⟩, ⟨138, true, (147081/1000000)⟩, ⟨38, true, (25749/250000)⟩, ⟨246, true, (121891/1000000)⟩, ⟨234, true, (115669/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [38, 50, 24, 7, 1, 6, 11], ⟨369, true, (20513/200000)⟩⟩, ⟨.polynomial 9, [63, 48, 33, 72, 61, 50, 13], ⟨17, true, (77861/500000)⟩⟩, ⟨.polynomial 10, [35, 49, 32, 51, 34, 50, 14], ⟨167, true, (120751/1000000)⟩⟩, ⟨.polynomial 11, [33, 49, 30, 51, 32, 50, 15], ⟨679, true, (50359/500000)⟩⟩, ⟨.polynomial 12, [65, 8, 60, 46, 63, 42, 25], ⟨468, true, (140781/1000000)⟩⟩, ⟨.polynomial 13, [53, 6, 48, 45, 51, 43, 19], ⟨569, true, (82897/500000)⟩⟩, ⟨.polynomial 14, [77, 38, 53, 68, 74, 42, 17], ⟨57, true, (52121/500000)⟩⟩, ⟨.polynomial 15, [76, 68, 13], ⟨24, true, (307891/1000000)⟩⟩]
def state1 : List Endpoint := [⟨24, true, (307891/1000000)⟩, ⟨57, true, (52121/500000)⟩, ⟨569, true, (82897/500000)⟩, ⟨468, true, (140781/1000000)⟩, ⟨679, true, (50359/500000)⟩, ⟨167, true, (120751/1000000)⟩, ⟨17, true, (77861/500000)⟩, ⟨369, true, (20513/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 6, 40], ⟨14, true, (170861/500000)⟩⟩, ⟨.polynomial 17, [70, 65, 4], ⟨48, true, (326781/1000000)⟩⟩, ⟨.polynomial 18, [58, 53, 4], ⟨259, true, (175897/500000)⟩⟩, ⟨.polynomial 19, [55, 54, 7], ⟨279, true, (143359/500000)⟩⟩, ⟨.polynomial 20, [44, 42, 9], ⟨146, true, (306751/1000000)⟩⟩, ⟨.polynomial 21, [3, 36], ⟨248, true, (106371/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [34, 49, 7, 74, 71, 14, 40], ⟨179, true, (47021/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [34, 47, 13, 75, 7, 67], ⟨247, true, (64467/500000)⟩⟩]
def state2 : List Endpoint := [⟨247, true, (64467/500000)⟩, ⟨179, true, (47021/500000)⟩, ⟨248, true, (106371/1000000)⟩, ⟨146, true, (306751/1000000)⟩, ⟨279, true, (143359/500000)⟩, ⟨259, true, (175897/500000)⟩, ⟨48, true, (326781/1000000)⟩, ⟨14, true, (170861/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [35, 48, 14, 76, 86, 27], ⟨127, false, (636861/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [36, 49, 15, 77, 84, 27, 19], ⟨279, false, (301119/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [37, 50, 16, 78, 23, 59, 22], ⟨378, true, (50623/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [36, 44, 75, 77, 91, 74, 73], ⟨236, true, (14617/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [34, 58, 65, 0, 8, 57, 5], ⟨679, true, (64223/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [34, 20, 64, 1, 91, 85, 78], ⟨16, true, (30643/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [34, 57, 69, 6, 24, 22, 48], ⟨179, true, (47653/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [34, 10, 68, 29, 12, 57, 49], ⟨569, true, (9193/50000)⟩⟩]
def state3 : List Endpoint := [⟨569, true, (9193/50000)⟩, ⟨179, true, (47653/500000)⟩, ⟨16, true, (30643/250000)⟩, ⟨679, true, (64223/500000)⟩, ⟨236, true, (14617/125000)⟩, ⟨378, true, (50623/500000)⟩, ⟨279, false, (301119/500000)⟩, ⟨127, false, (636861/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨569, true, (9193/50000)⟩, ⟨179, true, (47653/500000)⟩, ⟨16, true, (30643/250000)⟩, ⟨679, true, (64223/500000)⟩, ⟨236, true, (14617/125000)⟩, ⟨378, true, (50623/500000)⟩, ⟨279, false, (301119/500000)⟩, ⟨127, false, (636861/1000000)⟩, ⟨247, true, (64467/500000)⟩, ⟨248, true, (106371/1000000)⟩, ⟨146, true, (306751/1000000)⟩, ⟨279, true, (143359/500000)⟩, ⟨48, true, (326781/1000000)⟩, ⟨14, true, (170861/500000)⟩, ⟨167, true, (120751/1000000)⟩, ⟨149, true, (24907/250000)⟩, ⟨347, true, (116259/1000000)⟩, ⟨138, true, (147081/1000000)⟩, ⟨234, true, (115669/1000000)⟩, ⟨128, false, (391151908667/500000000000)⟩, ⟨259, false, (742371/1000000)⟩, ⟨249, false, (425505080861/500000000000)⟩, ⟨124, false, (436852745117/500000000000)⟩, ⟨245, false, (300554741309/500000000000)⟩, ⟨239, false, (29247/50000)⟩, ⟨123, false, (5116850391/10000000000)⟩, ⟨234, false, (12737975157/25000000000)⟩, ⟨18, false, (36133/50000)⟩, ⟨14, false, (36133/50000)⟩, ⟨13, false, (15737041623/25000000000)⟩, ⟨34, false, (3295934051/4000000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1985872831/15625000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (32925785229/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (8169667251/20000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (129794569617/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 21, 24, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 43, 45, 46, 47, 50, 51, 52, 54, 56, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 78, 80, 81, 84, 85, 87, 91, 93, 94, 96] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [21, 33, 11, 8, 60, 13, 54], ⟨17, true, (88399/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [21, 1, 45, 49, 23, 40, 16], ⟨146, false, (313199/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [9, 16, 47, 48, 20, 45, 18], ⟨346, true, (175793/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [10, 17, 48, 49, 55, 20, 8], ⟨368, true, (102101/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [10, 7, 48, 49, 12, 54], ⟨246, true, (3177/25000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 19, 40, 41, 47, 22, 1], ⟨378, true, (5119/50000)⟩⟩, ⟨.polynomial 22, [65, 62, 1], ⟨24, true, (7827/25000)⟩⟩, ⟨.polynomial 23, [64, 9, 48], ⟨13, true, (77143/250000)⟩⟩]
def state4 : List Endpoint := [⟨13, true, (77143/250000)⟩, ⟨24, true, (7827/25000)⟩, ⟨378, true, (5119/50000)⟩, ⟨246, true, (3177/25000)⟩, ⟨368, true, (102101/1000000)⟩, ⟨346, true, (175793/1000000)⟩, ⟨146, false, (313199/500000)⟩, ⟨17, true, (88399/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [63, 7, 44], ⟨14, true, (181399/500000)⟩⟩, ⟨.polynomial 25, [13, 55, 50], ⟨123, true, (37867/125000)⟩⟩, ⟨.polynomial 26, [58, 54, 10], ⟨259, true, (18493/50000)⟩⟩, ⟨.polynomial 27, [56, 55, 14], ⟨279, true, (157223/500000)⟩⟩, ⟨.polynomial 0, [2, 21, 64, 63, 31], ⟨234, true, (123693/1000000)⟩⟩, ⟨.polynomial 3, [3, 55, 65, 56, 39], ⟨138, true, (151449/1000000)⟩⟩, ⟨.polynomial 28, [7, 50, 69, 65, 42], ⟨247, true, (64801/500000)⟩⟩, ⟨.polynomial 5, [75, 30, 69, 66, 43], ⟨129, true, (25533/250000)⟩⟩]
def state5 : List Endpoint := [⟨129, true, (25533/250000)⟩, ⟨247, true, (64801/500000)⟩, ⟨138, true, (151449/1000000)⟩, ⟨234, true, (123693/1000000)⟩, ⟨279, true, (157223/500000)⟩, ⟨259, true, (18493/50000)⟩, ⟨123, true, (37867/125000)⟩, ⟨14, true, (181399/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 7, [66, 48, 0, 53, 36], ⟨149, true, (49867/500000)⟩⟩, ⟨.polynomial 29, [58, 29, 13, 8, 3, 73, 47], ⟨168, true, (9893/100000)⟩⟩, ⟨.polynomial 10, [28, 65, 53, 67, 54, 66, 41], ⟨167, true, (25009/200000)⟩⟩, ⟨.polynomial 12, [75, 5, 72, 62, 31, 60, 48], ⟨468, true, (29697/200000)⟩⟩, ⟨.polynomial 30, [3, 24, 4, 17, 70, 61, 42], ⟨369, true, (107769/1000000)⟩⟩, ⟨.polynomial 17, [77, 74, 1], ⟨48, true, (66897/200000)⟩⟩, ⟨.polynomial 20, [58, 57, 3], ⟨146, true, (62209/200000)⟩⟩, ⟨.polynomial 21, [1, 54], ⟨248, true, (108879/1000000)⟩⟩]
def state6 : List Endpoint := [⟨248, true, (108879/1000000)⟩, ⟨146, true, (62209/200000)⟩, ⟨48, true, (66897/200000)⟩, ⟨369, true, (107769/1000000)⟩, ⟨468, true, (29697/200000)⟩, ⟨167, true, (25009/200000)⟩, ⟨168, true, (9893/100000)⟩, ⟨149, true, (49867/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [52, 60, 23, 79, 82, 45, 8], ⟨279, false, (602129/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 7, 78, 27, 86, 15, 77], ⟨236, true, (7501/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [51, 67, 72, 0, 14, 66, 27], ⟨679, true, (133789/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [51, 6, 71, 1, 87, 19, 81], ⟨16, true, (127273/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [51, 66, 75, 13, 12, 11, 60], ⟨179, true, (47727/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [51, 6, 75, 24, 18, 66, 61], ⟨569, true, (47891/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [51, 63, 18, 15, 90, 21, 84], ⟨17, true, (192689/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [51, 1, 75, 79, 53, 70, 14], ⟨146, false, (39149/62500)⟩⟩]
def state7 : List Endpoint := [⟨146, false, (39149/62500)⟩, ⟨17, true, (192689/1000000)⟩, ⟨569, true, (47891/250000)⟩, ⟨179, true, (47727/500000)⟩, ⟨16, true, (127273/1000000)⟩, ⟨679, true, (133789/1000000)⟩, ⟨236, true, (7501/62500)⟩, ⟨279, false, (602129/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨146, false, (39149/62500)⟩, ⟨17, true, (192689/1000000)⟩, ⟨569, true, (47891/250000)⟩, ⟨179, true, (47727/500000)⟩, ⟨16, true, (127273/1000000)⟩, ⟨679, true, (133789/1000000)⟩, ⟨236, true, (7501/62500)⟩, ⟨279, false, (602129/1000000)⟩, ⟨248, true, (108879/1000000)⟩, ⟨146, true, (62209/200000)⟩, ⟨48, true, (66897/200000)⟩, ⟨167, true, (25009/200000)⟩, ⟨149, true, (49867/500000)⟩, ⟨247, true, (64801/500000)⟩, ⟨138, true, (151449/1000000)⟩, ⟨234, true, (123693/1000000)⟩, ⟨378, true, (5119/50000)⟩, ⟨127, false, (636861/1000000)⟩, ⟨347, true, (116259/1000000)⟩, ⟨128, false, (391151908667/500000000000)⟩, ⟨259, false, (742371/1000000)⟩, ⟨249, false, (425505080861/500000000000)⟩, ⟨124, false, (436852745117/500000000000)⟩, ⟨245, false, (300554741309/500000000000)⟩, ⟨239, false, (29247/50000)⟩, ⟨123, false, (5116850391/10000000000)⟩, ⟨234, false, (12737975157/25000000000)⟩, ⟨18, false, (36133/50000)⟩, ⟨14, false, (36133/50000)⟩, ⟨13, false, (15737041623/25000000000)⟩, ⟨34, false, (3295934051/4000000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (32925785229/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (8169667251/20000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (129794569617/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 17, 18, 19, 26, 39, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [17, 11, 44, 45, 15, 42, 18], ⟨346, true, (177671/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [18, 12, 45, 46, 52, 15, 17], ⟨368, true, (12863/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [9, 7, 45, 46, 15, 51], ⟨246, true, (63603/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [3, 14, 38, 39, 44, 17, 1], ⟨378, true, (25787/250000)⟩⟩, ⟨.polynomial 22, [62, 59, 1], ⟨24, true, (156603/500000)⟩⟩, ⟨.polynomial 23, [61, 9, 45], ⟨13, true, (313273/1000000)⟩⟩, ⟨.polynomial 24, [60, 7, 42], ⟨14, true, (378689/1000000)⟩⟩, ⟨.polynomial 25, [13, 52, 47], ⟨123, true, (9563/31250)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (9563/31250)⟩, ⟨14, true, (378689/1000000)⟩, ⟨13, true, (313273/1000000)⟩, ⟨24, true, (156603/500000)⟩, ⟨378, true, (25787/250000)⟩, ⟨246, true, (63603/500000)⟩, ⟨368, true, (12863/125000)⟩, ⟨346, true, (177671/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [55, 51, 10], ⟨259, true, (94391/250000)⟩⟩, ⟨.polynomial 27, [53, 52, 14], ⟨279, true, (319789/1000000)⟩⟩, ⟨.polynomial 0, [2, 18, 61, 60, 29], ⟨234, true, (31273/250000)⟩⟩, ⟨.polynomial 3, [3, 52, 62, 53, 37], ⟨138, true, (38003/250000)⟩⟩, ⟨.polynomial 28, [7, 48, 66, 62, 40], ⟨247, true, (64809/500000)⟩⟩, ⟨.polynomial 5, [72, 25, 66, 63, 41], ⟨129, true, (51073/500000)⟩⟩, ⟨.polynomial 7, [63, 46, 0, 51, 34], ⟨149, true, (12467/125000)⟩⟩, ⟨.polynomial 29, [55, 25, 13, 8, 3, 70, 45], ⟨168, true, (51101/500000)⟩⟩]
def state9 : List Endpoint := [⟨168, true, (51101/500000)⟩, ⟨149, true, (12467/125000)⟩, ⟨129, true, (51073/500000)⟩, ⟨247, true, (64809/500000)⟩, ⟨138, true, (38003/250000)⟩, ⟨234, true, (31273/250000)⟩, ⟨279, true, (319789/1000000)⟩, ⟨259, true, (94391/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 10, [25, 62, 51, 64, 52, 63, 39], ⟨167, true, (125709/1000000)⟩⟩, ⟨.polynomial 12, [72, 5, 69, 59, 27, 57, 46], ⟨468, true, (74853/500000)⟩⟩, ⟨.polynomial 30, [3, 24, 4, 17, 67, 58, 40], ⟨369, true, (108343/1000000)⟩⟩, ⟨.polynomial 17, [74, 71, 1], ⟨48, true, (167853/500000)⟩⟩, ⟨.polynomial 20, [56, 55, 3], ⟨146, true, (311709/1000000)⟩⟩, ⟨.polynomial 21, [1, 52], ⟨248, true, (27319/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [50, 58, 23, 76, 79, 43, 8], ⟨279, false, (602127/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [50, 7, 75, 27, 83, 15, 74], ⟨236, true, (120413/1000000)⟩⟩]
def state10 : List Endpoint := [⟨236, true, (120413/1000000)⟩, ⟨279, false, (602127/1000000)⟩, ⟨248, true, (27319/250000)⟩, ⟨146, true, (311709/1000000)⟩, ⟨48, true, (167853/500000)⟩, ⟨369, true, (108343/1000000)⟩, ⟨468, true, (74853/500000)⟩, ⟨167, true, (125709/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [49, 64, 69, 0, 14, 63, 27], ⟨679, true, (33699/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [49, 6, 68, 1, 84, 19, 78], ⟨16, true, (128021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [49, 64, 72, 13, 12, 11, 58], ⟨179, true, (95457/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 6, 72, 24, 18, 64, 59], ⟨569, true, (97261/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [49, 61, 18, 15, 87, 21, 81], ⟨17, true, (40071/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [46, 12, 73, 74, 18, 71, 47], ⟨346, true, (35591/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [47, 13, 74, 75, 81, 18, 26], ⟨368, true, (103099/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [8, 6, 74, 75, 18, 80], ⟨246, true, (127209/1000000)⟩⟩]
def state11 : List Endpoint := [⟨246, true, (127209/1000000)⟩, ⟨368, true, (103099/1000000)⟩, ⟨346, true, (35591/200000)⟩, ⟨17, true, (40071/200000)⟩, ⟨569, true, (97261/500000)⟩, ⟨179, true, (95457/1000000)⟩, ⟨16, true, (128021/1000000)⟩, ⟨679, true, (33699/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨246, true, (127209/1000000)⟩, ⟨368, true, (103099/1000000)⟩, ⟨346, true, (35591/200000)⟩, ⟨17, true, (40071/200000)⟩, ⟨569, true, (97261/500000)⟩, ⟨179, true, (95457/1000000)⟩, ⟨16, true, (128021/1000000)⟩, ⟨679, true, (33699/250000)⟩, ⟨236, true, (120413/1000000)⟩, ⟨248, true, (27319/250000)⟩, ⟨146, true, (311709/1000000)⟩, ⟨48, true, (167853/500000)⟩, ⟨167, true, (125709/1000000)⟩, ⟨149, true, (12467/125000)⟩, ⟨129, true, (51073/500000)⟩, ⟨247, true, (64809/500000)⟩, ⟨138, true, (38003/250000)⟩, ⟨146, false, (39149/62500)⟩, ⟨127, false, (636861/1000000)⟩, ⟨347, true, (116259/1000000)⟩, ⟨128, false, (391151908667/500000000000)⟩, ⟨249, false, (425505080861/500000000000)⟩, ⟨124, false, (436852745117/500000000000)⟩, ⟨245, false, (300554741309/500000000000)⟩, ⟨239, false, (29247/50000)⟩, ⟨123, false, (5116850391/10000000000)⟩, ⟨234, false, (12737975157/25000000000)⟩, ⟨18, false, (36133/50000)⟩, ⟨13, false, (15737041623/25000000000)⟩, ⟨34, false, (3295934051/4000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (32925785229/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (8169667251/20000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 17, 18, 19, 20, 32, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 91, 92] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [17, 12, 33, 34, 38, 16, 1], ⟨378, true, (5163/50000)⟩⟩, ⟨.polynomial 23, [54, 7, 38], ⟨13, true, (314021/1000000)⟩⟩, ⟨.polynomial 24, [53, 5, 36], ⟨14, true, (77271/200000)⟩⟩, ⟨.polynomial 25, [11, 45, 40], ⟨123, true, (306413/1000000)⟩⟩, ⟨.polynomial 26, [48, 44, 8], ⟨259, true, (190261/500000)⟩⟩, ⟨.polynomial 27, [46, 45, 12], ⟨279, true, (80199/250000)⟩⟩, ⟨.polynomial 0, [2, 15, 54, 53, 26], ⟨234, true, (125303/1000000)⟩⟩, ⟨.polynomial 3, [3, 45, 55, 46, 33], ⟨138, true, (38021/250000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (38021/250000)⟩, ⟨234, true, (125303/1000000)⟩, ⟨279, true, (80199/250000)⟩, ⟨259, true, (190261/500000)⟩, ⟨123, true, (306413/1000000)⟩, ⟨14, true, (77271/200000)⟩, ⟨13, true, (314021/1000000)⟩, ⟨378, true, (5163/50000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [45, 19, 9, 5, 0, 60, 37], ⟨168, true, (25849/250000)⟩⟩, ⟨.polynomial 10, [19, 52, 42, 54, 43, 53, 32], ⟨167, true, (31453/250000)⟩⟩, ⟨.polynomial 12, [62, 2, 59, 49, 21, 47, 38], ⟨468, true, (149897/1000000)⟩⟩, ⟨.polynomial 30, [24, 19, 25, 13, 57, 48, 33], ⟨369, true, (54211/500000)⟩⟩, ⟨.polynomial 17, [64, 61, 1], ⟨48, true, (335897/1000000)⟩⟩, ⟨.polynomial 20, [47, 46, 3], ⟨146, true, (77953/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [41, 5, 63, 20, 69, 10, 62], ⟨236, true, (7529/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [40, 52, 57, 0, 9, 51, 20], ⟨679, true, (6749/50000)⟩⟩]
def state13 : List Endpoint := [⟨679, true, (6749/50000)⟩, ⟨236, true, (7529/62500)⟩, ⟨146, true, (77953/250000)⟩, ⟨48, true, (335897/1000000)⟩, ⟨369, true, (54211/500000)⟩, ⟨468, true, (149897/1000000)⟩, ⟨167, true, (31453/250000)⟩, ⟨168, true, (25849/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [40, 4, 56, 1, 70, 14, 66], ⟨16, true, (6407/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [39, 3, 59, 17, 12, 52, 47], ⟨569, true, (48903/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 49, 12, 33, 72, 15, 68], ⟨17, true, (101791/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [37, 9, 60, 61, 12, 58, 38], ⟨346, true, (88999/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [38, 10, 61, 62, 68, 12, 19], ⟨368, true, (51563/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [38, 11, 54, 55, 59, 13, 0], ⟨378, true, (4131/40000)⟩⟩, ⟨.polynomial 23, [75, 5, 59], ⟨13, true, (15707/50000)⟩⟩, ⟨.polynomial 24, [74, 4, 57], ⟨14, true, (194791/500000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (194791/500000)⟩, ⟨13, true, (15707/50000)⟩, ⟨378, true, (4131/40000)⟩, ⟨368, true, (51563/500000)⟩, ⟨346, true, (88999/500000)⟩, ⟨17, true, (101791/500000)⟩, ⟨569, true, (48903/250000)⟩, ⟨16, true, (6407/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 25, [9, 66, 61], ⟨123, true, (9577/31250)⟩⟩, ⟨.polynomial 26, [69, 65, 7], ⟨259, true, (95403/250000)⟩⟩, ⟨.polynomial 27, [67, 66, 10], ⟨279, true, (16049/50000)⟩⟩, ⟨.polynomial 3, [2, 65, 75, 66, 53], ⟨138, true, (152093/1000000)⟩⟩, ⟨.polynomial 29, [65, 15, 7, 4, 0, 80, 57], ⟨168, true, (20767/200000)⟩⟩, ⟨.polynomial 10, [15, 72, 62, 74, 63, 73, 52], ⟨167, true, (31457/250000)⟩⟩, ⟨.polynomial 12, [82, 2, 79, 69, 17, 67, 58], ⟨468, true, (149927/1000000)⟩⟩, ⟨.polynomial 30, [44, 16, 45, 11, 77, 68, 53], ⟨369, true, (6777/62500)⟩⟩]
def state15 : List Endpoint := [⟨369, true, (6777/62500)⟩, ⟨468, true, (149927/1000000)⟩, ⟨167, true, (31457/250000)⟩, ⟨168, true, (20767/200000)⟩, ⟨138, true, (152093/1000000)⟩, ⟨279, true, (16049/50000)⟩, ⟨259, true, (95403/250000)⟩, ⟨123, true, (9577/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨369, true, (6777/62500)⟩, ⟨468, true, (149927/1000000)⟩, ⟨167, true, (31457/250000)⟩, ⟨168, true, (20767/200000)⟩, ⟨138, true, (152093/1000000)⟩, ⟨279, true, (16049/50000)⟩, ⟨259, true, (95403/250000)⟩, ⟨123, true, (9577/31250)⟩, ⟨14, true, (194791/500000)⟩, ⟨13, true, (15707/50000)⟩, ⟨378, true, (4131/40000)⟩, ⟨16, true, (6407/50000)⟩, ⟨246, true, (127209/1000000)⟩, ⟨179, true, (95457/1000000)⟩, ⟨247, true, (64809/500000)⟩, ⟨127, false, (636861/1000000)⟩, ⟨249, false, (425505080861/500000000000)⟩, ⟨124, false, (436852745117/500000000000)⟩, ⟨245, false, (300554741309/500000000000)⟩, ⟨239, false, (29247/50000)⟩, ⟨123, false, (5116850391/10000000000)⟩, ⟨234, false, (12737975157/25000000000)⟩, ⟨18, false, (36133/50000)⟩, ⟨13, false, (15737041623/25000000000)⟩, ⟨34, false, (3295934051/4000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (32925785229/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (8169667251/20000000000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 32, 37, 47, 50, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 86, 87] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [46, 43, 1], ⟨48, true, (335927/1000000)⟩⟩, ⟨.polynomial 20, [30, 29, 3], ⟨146, true, (77957/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [24, 5, 45, 13, 50, 9, 44], ⟨236, true, (12047/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [23, 35, 40, 0, 8, 34, 16], ⟨679, true, (67507/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [23, 4, 39, 1, 51, 13, 48], ⟨16, true, (128159/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [22, 3, 42, 17, 11, 35, 30], ⟨569, true, (98003/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [22, 32, 11, 20, 53, 14, 50], ⟨17, true, (204863/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [22, 9, 43, 44, 49, 11, 17], ⟨368, true, (103129/1000000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (103129/1000000)⟩, ⟨17, true, (204863/1000000)⟩, ⟨569, true, (98003/500000)⟩, ⟨16, true, (128159/1000000)⟩, ⟨679, true, (67507/500000)⟩, ⟨236, true, (12047/100000)⟩, ⟨146, true, (77957/250000)⟩, ⟨48, true, (335927/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 24, [53, 1, 37], ⟨14, true, (390863/1000000)⟩⟩, ⟨.polynomial 25, [6, 46, 41], ⟨123, true, (30647/100000)⟩⟩, ⟨.polynomial 26, [49, 45, 4], ⟨259, true, (191003/500000)⟩⟩, ⟨.polynomial 27, [47, 46, 7], ⟨279, true, (160507/500000)⟩⟩, ⟨.polynomial 3, [2, 45, 54, 46, 33], ⟨138, true, (76047/500000)⟩⟩, ⟨.polynomial 29, [45, 12, 5, 4, 0, 59, 37], ⟨168, true, (104001/1000000)⟩⟩, ⟨.polynomial 10, [12, 52, 42, 54, 43, 53, 32], ⟨167, true, (12583/100000)⟩⟩, ⟨.polynomial 12, [61, 2, 58, 49, 14, 47, 38], ⟨468, true, (37483/250000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (37483/250000)⟩, ⟨167, true, (12583/100000)⟩, ⟨168, true, (104001/1000000)⟩, ⟨138, true, (76047/500000)⟩, ⟨279, true, (160507/500000)⟩, ⟨259, true, (191003/500000)⟩, ⟨123, true, (30647/100000)⟩, ⟨14, true, (390863/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 17, [62, 59, 0], ⟨48, true, (83983/250000)⟩⟩, ⟨.polynomial 20, [46, 45, 2], ⟨146, true, (31183/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [40, 4, 61, 13, 66, 8, 60], ⟨236, true, (120471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [39, 51, 56, 0, 7, 50, 32], ⟨679, true, (6751/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [37, 2, 57, 32, 9, 50, 45], ⟨569, true, (196147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [37, 47, 9, 35, 68, 12, 65], ⟨17, true, (102679/500000)⟩⟩, ⟨.polynomial 24, [67, 0, 51], ⟨14, true, (195679/500000)⟩⟩, ⟨.polynomial 25, [4, 60, 55], ⟨123, true, (306471/1000000)⟩⟩]
def state18 : List Endpoint := [⟨123, true, (306471/1000000)⟩, ⟨14, true, (195679/500000)⟩, ⟨17, true, (102679/500000)⟩, ⟨569, true, (196147/1000000)⟩, ⟨679, true, (6751/50000)⟩, ⟨236, true, (120471/1000000)⟩, ⟨146, true, (31183/100000)⟩, ⟨48, true, (83983/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨123, true, (306471/1000000)⟩, ⟨14, true, (195679/500000)⟩, ⟨569, true, (196147/1000000)⟩, ⟨679, true, (6751/50000)⟩, ⟨236, true, (120471/1000000)⟩, ⟨146, true, (31183/100000)⟩, ⟨48, true, (83983/250000)⟩, ⟨246, true, (127209/1000000)⟩, ⟨179, true, (95457/1000000)⟩, ⟨247, true, (64809/500000)⟩, ⟨249, false, (425505080861/500000000000)⟩, ⟨124, false, (436852745117/500000000000)⟩, ⟨123, false, (5116850391/10000000000)⟩, ⟨234, false, (12737975157/25000000000)⟩, ⟨13, false, (15737041623/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (32925785229/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 3, 4, 5, 6, 7, 36, 37, 38, 40, 41, 44, 45, 47, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 71, 72] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 26, [27, 24, 2], ⟨259, true, (382147/1000000)⟩⟩, ⟨.polynomial 27, [26, 25, 4], ⟨279, true, (16051/50000)⟩⟩, ⟨.polynomial 3, [2, 24, 31, 25, 15], ⟨138, true, (30419/200000)⟩⟩, ⟨.polynomial 12, [36, 0, 33, 26, 9, 24, 17], ⟨468, true, (149933/1000000)⟩⟩, ⟨.polynomial 17, [37, 34, 0], ⟨48, true, (335933/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [17, 26, 31, 9, 3, 25, 13], ⟨679, true, (135021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [17, 11, 32, 13, 5, 25, 21], ⟨569, true, (98099/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [17, 23, 5, 16, 41, 8, 38], ⟨17, true, (205547/1000000)⟩⟩]
def state19 : List Endpoint := [⟨17, true, (205547/1000000)⟩, ⟨569, true, (98099/500000)⟩, ⟨679, true, (135021/1000000)⟩, ⟨48, true, (335933/1000000)⟩, ⟨468, true, (149933/1000000)⟩, ⟨138, true, (30419/200000)⟩, ⟨279, true, (16051/50000)⟩, ⟨259, true, (382147/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [40, 0, 26], ⟨14, true, (391547/1000000)⟩⟩, ⟨.polynomial 26, [36, 33, 2], ⟨259, true, (191099/500000)⟩⟩, ⟨.polynomial 27, [35, 34, 4], ⟨279, true, (321021/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [22, 16, 37, 18, 1, 30, 26], ⟨569, true, (24527/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [22, 28, 1, 21, 46, 3, 43], ⟨17, true, (102809/500000)⟩⟩, ⟨.polynomial 24, [45, 0, 31], ⟨14, true, (195809/500000)⟩⟩, ⟨.polynomial 26, [41, 38, 2], ⟨259, true, (47777/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [26, 20, 41, 22, 0, 34, 30], ⟨569, true, (98111/500000)⟩⟩]
def state20 : List Endpoint := [⟨569, true, (98111/500000)⟩, ⟨259, true, (47777/125000)⟩, ⟨14, true, (195809/500000)⟩, ⟨17, true, (102809/500000)⟩, ⟨569, true, (24527/125000)⟩, ⟨279, true, (321021/1000000)⟩, ⟨259, true, (191099/500000)⟩, ⟨14, true, (391547/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [26, 32, 5, 25, 50, 2, 47], ⟨17, true, (41129/200000)⟩⟩, ⟨.polynomial 24, [49, 0, 35], ⟨14, true, (78329/200000)⟩⟩, ⟨.polynomial 26, [45, 42, 2], ⟨259, true, (191111/500000)⟩⟩]
def state21 : List Endpoint := [⟨259, true, (191111/500000)⟩, ⟨14, true, (78329/200000)⟩, ⟨17, true, (41129/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-335933/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-78329/200000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-306471/1000000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-191111/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor22 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor23 : Polynomial := [(-1,[6]), (1,[1])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
def factor25 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor27 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (335933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((335933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (78329/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((78329/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (306471/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((306471/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (191111/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((191111/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((84619/500000),(241077/500000)), ((5119/15625),(103447/200000)), ((668173/1000000),(433451/500000)), ((110651/200000),(433451/500000)), ((545007/1000000),(433451/500000)), ((290947/500000),(109183/125000)), ((5119/15625),(126229/250000)), ((32741/125000),(55811/125000)), ((33167/62500),(866961/1000000)), ((58123/125000),(194423/250000)), ((839901/1000000),1), ((84619/500000),(106407/200000)), ((132059/1000000),(15213/50000)), ((374487/500000),1)]

def box0 : Box := [((15899/100000),(6039/12500)), ((143061/500000),(130179/250000)), ((159117/250000),(435531/500000)), ((521097/1000000),(435531/500000)), ((7852/15625),(435531/500000)), ((22617/40000),(174953/200000)), ((143061/500000),(262383/500000)), ((48911/200000),(253733/500000)), ((244589/500000),(220/251)), ((447611/1000000),(781333/1000000)), ((782799/1000000),1), ((15899/100000),(535129/1000000)), ((129929/1000000),(324269/1000000)), ((183003/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(15899/100000)⟩, ⟨1,11,false,(535129/1000000)⟩, ⟨2,0,false,(6039/12500)⟩, ⟨3,12,true,(129929/1000000)⟩, ⟨4,11,true,(15899/100000)⟩, ⟨5,1,false,(130179/250000)⟩, ⟨5,2,true,(159117/250000)⟩, ⟨6,12,false,(324269/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((15899/100000),(6039/12500)), ((143061/500000),(130179/250000)), ((159117/250000),(217349/250000)), ((521097/1000000),(435531/500000)), ((254553/500000),(435531/500000)), ((22617/40000),(874517/1000000)), ((143061/500000),(519929/1000000)), ((48911/200000),(479739/1000000)), ((244589/500000),(220/251)), ((447611/1000000),(779827/1000000)), ((809587/1000000),1), ((15899/100000),(535129/1000000)), ((129929/1000000),(324269/1000000)), ((737767/1000000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(737767/1000000)⟩, ⟨7,4,true,(254553/500000)⟩, ⟨8,2,false,(217349/250000)⟩, ⟨8,10,true,(809587/1000000)⟩, ⟨9,5,false,(874517/1000000)⟩, ⟨10,6,false,(519929/1000000)⟩, ⟨10,7,false,(479739/1000000)⟩, ⟨11,9,false,(779827/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((39861/250000),(6039/12500)), ((143061/500000),(130179/250000)), ((159117/250000),(13583/15625)), ((521097/1000000),(435531/500000)), ((254553/500000),(13583/15625)), ((22617/40000),(43711/50000)), ((30419/100000),(519929/1000000)), ((25199/100000),(479739/1000000)), ((244589/500000),(220/251)), ((447611/1000000),(779827/1000000)), ((809587/1000000),1), ((39861/250000),(535129/1000000)), ((129929/1000000),(324269/1000000)), ((737767/1000000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(25199/100000)⟩, ⟨13,6,true,(30419/100000)⟩, ⟨14,4,false,(217349/250000)⟩, ⟨15,0,true,(39861/250000)⟩, ⟨16,11,true,(39861/250000)⟩, ⟨17,2,false,(13583/15625)⟩, ⟨18,4,false,(13583/15625)⟩, ⟨19,5,false,(43711/50000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((39861/250000),(6039/12500)), ((30419/100000),(130179/250000)), ((159117/250000),(13583/15625)), ((133657/250000),(13583/15625)), ((521097/1000000),(13583/15625)), ((572293/1000000),(43711/50000)), ((30419/100000),(519929/1000000)), ((25199/100000),(479739/1000000)), ((253623/500000),(220/251)), ((227523/500000),(779827/1000000)), ((809587/1000000),1), ((39861/250000),(535129/1000000)), ((13011/100000),(324269/1000000)), ((737767/1000000),1)]
def cutGroup3 : List Cut := [⟨20,12,true,(13011/100000)⟩, ⟨21,8,true,(253623/500000)⟩, ⟨22,9,true,(227523/500000)⟩, ⟨23,1,true,(30419/100000)⟩, ⟨24,3,false,(13583/15625)⟩, ⟨24,4,true,(521097/1000000)⟩, ⟨25,3,true,(133657/250000)⟩, ⟨26,5,true,(572293/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((82283/500000),(19303/40000)), ((30419/100000),(518747/1000000)), ((130951/200000),(13583/15625)), ((133657/250000),(13583/15625)), ((521097/1000000),(13583/15625)), ((572293/1000000),(43711/50000)), ((30419/100000),(519929/1000000)), ((25199/100000),(479739/1000000)), ((253623/500000),(220/251)), ((227523/500000),(779827/1000000)), ((809587/1000000),1), ((82283/500000),(533379/1000000)), ((131049/1000000),(38447/125000)), ((737767/1000000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(82283/500000)⟩, ⟨1,11,false,(533379/1000000)⟩, ⟨2,0,false,(19303/40000)⟩, ⟨3,12,true,(131049/1000000)⟩, ⟨4,11,true,(82283/500000)⟩, ⟨5,1,false,(518747/1000000)⟩, ⟨5,2,true,(130951/200000)⟩, ⟨6,12,false,(38447/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((82283/500000),(19303/40000)), ((30419/100000),(518747/1000000)), ((130951/200000),(434019/500000)), ((133657/250000),(13583/15625)), ((521097/1000000),(13583/15625)), ((572293/1000000),(874029/1000000)), ((30419/100000),(127843/250000)), ((25199/100000),(230301/500000)), ((253623/500000),(434019/500000)), ((227523/500000),(779827/1000000)), ((827093/1000000),1), ((82283/500000),(533379/1000000)), ((131049/1000000),(38447/125000)), ((743751/1000000),1)]
def cutGroup5 : List Cut := [⟨6,13,true,(2967/4000)⟩, ⟨8,2,false,(434019/500000)⟩, ⟨8,10,true,(827093/1000000)⟩, ⟨9,5,false,(874029/1000000)⟩, ⟨9,13,true,(743751/1000000)⟩, ⟨10,6,false,(127843/250000)⟩, ⟨10,7,false,(230301/500000)⟩, ⟨27,8,false,(434019/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((82469/500000),(19303/40000)), ((30419/100000),(518747/1000000)), ((130951/200000),(13562/15625)), ((133657/250000),(13583/15625)), ((521097/1000000),(13562/15625)), ((572293/1000000),(874029/1000000)), ((992/3125),(127843/250000)), ((128783/500000),(230301/500000)), ((253623/500000),(434019/500000)), ((227523/500000),(778637/1000000)), ((827093/1000000),1), ((82469/500000),(533379/1000000)), ((131049/1000000),(38447/125000)), ((743751/1000000),1)]
def cutGroup6 : List Cut := [⟨11,9,false,(778637/1000000)⟩, ⟨12,7,true,(128783/500000)⟩, ⟨13,6,true,(992/3125)⟩, ⟨14,4,false,(434019/500000)⟩, ⟨15,0,true,(82469/500000)⟩, ⟨16,11,true,(82469/500000)⟩, ⟨17,2,false,(13562/15625)⟩, ⟨18,4,false,(13562/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((82469/500000),(19303/40000)), ((992/3125),(518747/1000000)), ((130951/200000),(13562/15625)), ((545007/1000000),(13562/15625)), ((133657/250000),(13562/15625)), ((572293/1000000),(873799/1000000)), ((992/3125),(127843/250000)), ((128783/500000),(230301/500000)), ((32531/62500),(434019/500000)), ((230311/500000),(778637/1000000)), ((827093/1000000),1), ((82469/500000),(533379/1000000)), ((32799/250000),(38447/125000)), ((743751/1000000),1)]
def cutGroup7 : List Cut := [⟨19,5,false,(873799/1000000)⟩, ⟨20,12,true,(32799/250000)⟩, ⟨21,8,true,(32531/62500)⟩, ⟨22,9,true,(230311/500000)⟩, ⟨23,1,true,(992/3125)⟩, ⟨24,3,false,(13562/15625)⟩, ⟨24,4,true,(133657/250000)⟩, ⟨25,3,true,(545007/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((5279/31250),(241077/500000)), ((992/3125),(103447/200000)), ((668173/1000000),(13562/15625)), ((545007/1000000),(13562/15625)), ((133657/250000),(13562/15625)), ((288811/500000),(873799/1000000)), ((992/3125),(127843/250000)), ((128783/500000),(230301/500000)), ((32531/62500),(434019/500000)), ((230311/500000),(778637/1000000)), ((827093/1000000),1), ((5279/31250),(106407/200000)), ((131939/1000000),(38447/125000)), ((743751/1000000),1)]
def cutGroup8 : List Cut := [⟨26,5,true,(288811/500000)⟩, ⟨0,0,true,(5279/31250)⟩, ⟨1,11,false,(106407/200000)⟩, ⟨2,0,false,(241077/500000)⟩, ⟨3,12,true,(131939/1000000)⟩, ⟨4,11,true,(5279/31250)⟩, ⟨5,1,false,(103447/200000)⟩, ⟨5,2,true,(668173/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((5279/31250),(241077/500000)), ((992/3125),(103447/200000)), ((668173/1000000),(866961/1000000)), ((545007/1000000),(13562/15625)), ((133657/250000),(13562/15625)), ((288811/500000),(873647/1000000)), ((992/3125),(126229/250000)), ((128783/500000),(55811/125000)), ((32531/62500),(434019/500000)), ((230311/500000),(778637/1000000)), ((839901/1000000),1), ((5279/31250),(106407/200000)), ((131939/1000000),(15213/50000)), ((374487/500000),1)]
def cutGroup9 : List Cut := [⟨6,12,false,(15213/50000)⟩, ⟨6,13,true,(93103/125000)⟩, ⟨8,2,false,(866961/1000000)⟩, ⟨8,10,true,(839901/1000000)⟩, ⟨9,5,false,(873647/1000000)⟩, ⟨9,13,true,(374487/500000)⟩, ⟨10,6,false,(126229/250000)⟩, ⟨10,7,false,(55811/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((84619/500000),(241077/500000)), ((992/3125),(103447/200000)), ((668173/1000000),(433451/500000)), ((545007/1000000),(13562/15625)), ((133657/250000),(866961/1000000)), ((288811/500000),(873647/1000000)), ((5119/15625),(126229/250000)), ((32741/125000),(55811/125000)), ((32531/62500),(866961/1000000)), ((230311/500000),(194423/250000)), ((839901/1000000),1), ((84619/500000),(106407/200000)), ((131939/1000000),(15213/50000)), ((374487/500000),1)]
def cutGroup10 : List Cut := [⟨27,8,false,(866961/1000000)⟩, ⟨11,9,false,(194423/250000)⟩, ⟨12,7,true,(32741/125000)⟩, ⟨13,6,true,(5119/15625)⟩, ⟨14,4,false,(866961/1000000)⟩, ⟨15,0,true,(84619/500000)⟩, ⟨16,11,true,(84619/500000)⟩, ⟨17,2,false,(433451/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((84619/500000),(241077/500000)), ((5119/15625),(103447/200000)), ((668173/1000000),(433451/500000)), ((545007/1000000),(433451/500000)), ((545007/1000000),(433451/500000)), ((288811/500000),(109183/125000)), ((5119/15625),(126229/250000)), ((32741/125000),(55811/125000)), ((33167/62500),(866961/1000000)), ((58123/125000),(194423/250000)), ((839901/1000000),1), ((84619/500000),(106407/200000)), ((132059/1000000),(15213/50000)), ((374487/500000),1)]
def cutGroup11 : List Cut := [⟨18,4,false,(433451/500000)⟩, ⟨19,5,false,(109183/125000)⟩, ⟨20,12,true,(132059/1000000)⟩, ⟨21,8,true,(33167/62500)⟩, ⟨22,9,true,(58123/125000)⟩, ⟨23,1,true,(5119/15625)⟩, ⟨24,3,false,(433451/500000)⟩, ⟨24,4,true,(545007/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨25,3,true,(110651/200000)⟩, ⟨26,5,true,(290947/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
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
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hkept4 := retain_endpoints hstate3 retainChecked4
  have hstate4 := replayWithCorners_sound hs hx hr hkept4 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  exact coordinate_bounds p hbox hs hstate21


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmmp
