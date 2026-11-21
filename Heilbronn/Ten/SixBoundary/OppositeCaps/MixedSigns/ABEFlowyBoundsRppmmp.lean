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

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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

def kept21 : List Endpoint := [⟨14, true, (7387/20000)⟩, ⟨569, true, (3667/20000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨468, true, (2121/15625)⟩, ⟨248, true, (104717/1000000)⟩, ⟨469, true, (143459/500000)⟩, ⟨146, true, (286917/1000000)⟩, ⟨127, true, (286917/1000000)⟩, ⟨45, true, (295321/1000000)⟩, ⟨25, true, (72731/250000)⟩, ⟨29, true, (1691/15625)⟩, ⟨246, true, (62001/500000)⟩, ⟨247, true, (62001/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (1297/2000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 2, 3, 4, 5, 6, 7, 9, 10, 11, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept21 := by decide +kernel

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

def kept25 : List Endpoint := [⟨127, true, (57403/200000)⟩, ⟨45, true, (295391/1000000)⟩, ⟨356, true, (163857/1000000)⟩, ⟨156, true, (41303/250000)⟩, ⟨56, true, (104993/1000000)⟩, ⟨679, true, (20203/200000)⟩, ⟨167, true, (20203/200000)⟩, ⟨234, true, (5749/50000)⟩, ⟨259, true, (92371/250000)⟩, ⟨48, true, (2011/6250)⟩, ⟨14, true, (92371/250000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨29, true, (1691/15625)⟩, ⟨246, true, (62001/500000)⟩, ⟨247, true, (62001/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (1297/2000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 30, 34, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 84] = some kept25 := by decide +kernel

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

def kept28 : List Endpoint := [⟨468, true, (135767/1000000)⟩, ⟨469, true, (143513/500000)⟩, ⟨146, true, (143513/500000)⟩, ⟨279, true, (143513/500000)⟩, ⟨127, true, (143513/500000)⟩, ⟨239, true, (63181/200000)⟩, ⟨679, true, (50513/500000)⟩, ⟨234, true, (114983/1000000)⟩, ⟨259, true, (5774/15625)⟩, ⟨14, true, (5774/15625)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨246, true, (62001/500000)⟩, ⟨247, true, (62001/500000)⟩, ⟨469, false, (1297/2000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 10, 12, 13, 15, 35, 36, 38, 39, 42, 45, 46, 47, 49, 50, 51, 52, 53, 54, 58, 59, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76] = some kept28 := by decide +kernel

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
def factor26 : Polynomial := [(-1,[7]), (1,[0])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5]),(-1,[3])]
def factor33 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor41 : Polynomial := [(1,[6]), (-1,[1])]
def factor42 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation43
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] false
end CoordinateRelation43
def factor43 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[11]), (1,[3, 10]), (-1,[0, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state30, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := p.order.2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := p.projected_budgets.2.t1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.order.1
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,8,4,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation43.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation43.rel.index facts true).getD [] = (CoordinateRelation43.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation43.rel.terms) hs (by decide +kernel) hr
    unfold factor43
    norm_num [CoordinateRelation43.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((286099/1000000),(125961/250000)), ((152041/1000000),(507631/1000000)), ((35323/62500),(174967/200000)), ((4387/10000),(43571/50000)), ((13027/25000),(174967/200000)), ((6293/10000),(43571/50000)), ((4891/20000),(507631/1000000)), ((286099/1000000),(125961/250000)), ((223803/500000),(220/251)), ((97831/200000),(195043/250000)), ((727941/1000000),1), ((64261/500000),(268161/500000)), ((152041/1000000),(101191/200000)), ((799691/1000000),1)]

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

def box4 : Box := [((43301/200000),(253469/500000)), ((140911/1000000),(528279/1000000)), ((21711/40000),(220/251)), ((23343/55000),(220/251)), ((479307/1000000),(220/251)), ((284147/500000),(220/251)), ((43301/200000),(153019/250000)), ((43301/200000),(253469/500000)), ((419561/1000000),(220/251)), ((419561/1000000),(156699/200000)), ((81533/125000),1), ((31/251),(69341/125000)), ((31/251),(253469/500000)), ((719109/1000000),1)]
def cutGroup4 : List Cut := [⟨25,7,false,(580439/1000000)⟩, ⟨25,9,true,(419561/1000000)⟩, ⟨26,0,true,(43301/200000)⟩, ⟨26,7,false,(253469/500000)⟩, ⟨27,2,true,(21711/40000)⟩, ⟨27,5,true,(21711/40000)⟩, ⟨28,1,true,(140911/1000000)⟩, ⟨0,5,true,(284147/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((43301/200000),(253469/500000)), ((140911/1000000),(528279/1000000)), ((21711/40000),(876011/1000000)), ((23343/55000),(220/251)), ((7884/15625),(220/251)), ((293031/500000),(87357/100000)), ((43301/200000),(153019/250000)), ((43301/200000),(253469/500000)), ((419561/1000000),(220/251)), ((419561/1000000),(156699/200000)), ((44677/62500),1), ((12643/100000),(69341/125000)), ((140911/1000000),(253469/500000)), ((93931/125000),1)]
def cutGroup5 : List Cut := [⟨2,5,true,(293031/500000)⟩, ⟨29,12,true,(140911/1000000)⟩, ⟨30,11,true,(12643/100000)⟩, ⟨5,13,true,(93931/125000)⟩, ⟨6,4,true,(7884/15625)⟩, ⟨7,2,false,(876011/1000000)⟩, ⟨7,10,true,(44677/62500)⟩, ⟨31,5,false,(87357/100000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((43301/200000),(253469/500000)), ((140911/1000000),(528279/1000000)), ((21711/40000),(876011/1000000)), ((23343/55000),(87357/100000)), ((7884/15625),(876011/1000000)), ((293031/500000),(87357/100000)), ((233911/1000000),(276221/500000)), ((259743/1000000),(253469/500000)), ((427941/1000000),(220/251)), ((419561/1000000),(783133/1000000)), ((44677/62500),1), ((12643/100000),(69341/125000)), ((140911/1000000),(253469/500000)), ((758713/1000000),1)]
def cutGroup6 : List Cut := [⟨31,13,true,(758713/1000000)⟩, ⟨11,6,false,(276221/500000)⟩, ⟨14,9,false,(783133/1000000)⟩, ⟨15,7,true,(259743/1000000)⟩, ⟨16,6,true,(233911/1000000)⟩, ⟨22,8,true,(427941/1000000)⟩, ⟨32,3,false,(87357/100000)⟩, ⟨23,4,false,(876011/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((43301/200000),(253469/500000)), ((70787/500000),(528279/1000000)), ((21711/40000),(109439/125000)), ((23343/55000),(873401/1000000)), ((7884/15625),(109439/125000)), ((293031/500000),(873401/1000000)), ((233911/1000000),(276221/500000)), ((259743/1000000),(253469/500000)), ((436967/1000000),(220/251)), ((419561/1000000),(783133/1000000)), ((44677/62500),1), ((126513/1000000),(69341/125000)), ((70787/500000),(253469/500000)), ((758713/1000000),1)]
def cutGroup7 : List Cut := [⟨33,11,true,(126513/1000000)⟩, ⟨34,2,false,(109439/125000)⟩, ⟨35,4,false,(109439/125000)⟩, ⟨36,3,false,(873401/1000000)⟩, ⟨37,5,false,(873401/1000000)⟩, ⟨38,12,true,(70787/500000)⟩, ⟨39,1,true,(70787/500000)⟩, ⟨24,8,true,(436967/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((259743/1000000),(125961/250000)), ((3031/20000),(528279/1000000)), ((111237/200000),(109439/125000)), ((433351/1000000),(873401/1000000)), ((7884/15625),(109439/125000)), ((305963/500000),(873401/1000000)), ((233911/1000000),(276221/500000)), ((259743/1000000),(253469/500000)), ((436967/1000000),(220/251)), ((462799/1000000),(783133/1000000)), ((44677/62500),1), ((126513/1000000),(275817/500000)), ((70787/500000),(253469/500000)), ((758713/1000000),1)]
def cutGroup8 : List Cut := [⟨25,9,true,(462799/1000000)⟩, ⟨26,0,true,(259743/1000000)⟩, ⟨40,3,true,(433351/1000000)⟩, ⟨27,2,true,(111237/200000)⟩, ⟨28,1,true,(3031/20000)⟩, ⟨0,5,true,(305963/500000)⟩, ⟨1,11,false,(275817/500000)⟩, ⟨2,0,false,(125961/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((259743/1000000),(125961/250000)), ((3031/20000),(32879/62500)), ((111237/200000),(875159/1000000)), ((433351/1000000),(873401/1000000)), ((25983/50000),(109439/125000)), ((6293/10000),(873401/1000000)), ((233911/1000000),(276221/500000)), ((259743/1000000),(253469/500000)), ((436967/1000000),(220/251)), ((462799/1000000),(783133/1000000)), ((44677/62500),1), ((128459/1000000),(275817/500000)), ((3031/20000),(101191/200000)), ((774153/1000000),1)]
def cutGroup9 : List Cut := [⟨2,5,true,(6293/10000)⟩, ⟨29,12,true,(3031/20000)⟩, ⟨30,11,true,(128459/1000000)⟩, ⟨4,1,false,(32879/62500)⟩, ⟨5,13,true,(774153/1000000)⟩, ⟨6,4,true,(25983/50000)⟩, ⟨6,12,false,(101191/200000)⟩, ⟨7,2,false,(875159/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((259743/1000000),(125961/250000)), ((3031/20000),(32879/62500)), ((111237/200000),(875159/1000000)), ((433351/1000000),(873401/1000000)), ((25983/50000),(109439/125000)), ((6293/10000),(871541/1000000)), ((4891/20000),(507631/1000000)), ((286099/1000000),(253469/500000)), ((21929/50000),(220/251)), ((462799/1000000),(195043/250000)), ((727941/1000000),1), ((128459/1000000),(275817/500000)), ((3031/20000),(101191/200000)), ((799691/1000000),1)]
def cutGroup10 : List Cut := [⟨7,10,true,(727941/1000000)⟩, ⟨31,5,false,(871541/1000000)⟩, ⟨31,13,true,(799691/1000000)⟩, ⟨11,6,false,(507631/1000000)⟩, ⟨14,9,false,(195043/250000)⟩, ⟨15,7,true,(286099/1000000)⟩, ⟨16,6,true,(4891/20000)⟩, ⟨22,8,true,(21929/50000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((259743/1000000),(125961/250000)), ((3031/20000),(32879/62500)), ((111237/200000),(174967/200000)), ((433351/1000000),(43571/50000)), ((25983/50000),(174967/200000)), ((6293/10000),(43571/50000)), ((4891/20000),(507631/1000000)), ((286099/1000000),(253469/500000)), ((21929/50000),(220/251)), ((462799/1000000),(195043/250000)), ((727941/1000000),1), ((64261/500000),(275817/500000)), ((152041/1000000),(101191/200000)), ((799691/1000000),1)]
def cutGroup11 : List Cut := [⟨32,3,false,(871541/1000000)⟩, ⟨23,4,false,(875159/1000000)⟩, ⟨33,11,true,(64261/500000)⟩, ⟨34,2,false,(174967/200000)⟩, ⟨35,4,false,(174967/200000)⟩, ⟨36,3,false,(43571/50000)⟩, ⟨37,5,false,(43571/50000)⟩, ⟨38,12,true,(152041/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((286099/1000000),(125961/250000)), ((152041/1000000),(507631/1000000)), ((111237/200000),(174967/200000)), ((4387/10000),(43571/50000)), ((13027/25000),(174967/200000)), ((6293/10000),(43571/50000)), ((4891/20000),(507631/1000000)), ((286099/1000000),(125961/250000)), ((223803/500000),(220/251)), ((97831/200000),(195043/250000)), ((727941/1000000),1), ((64261/500000),(275817/500000)), ((152041/1000000),(101191/200000)), ((799691/1000000),1)]
def cutGroup12 : List Cut := [⟨39,1,true,(152041/1000000)⟩, ⟨24,8,true,(223803/500000)⟩, ⟨25,9,true,(97831/200000)⟩, ⟨41,1,false,(507631/1000000)⟩, ⟨26,0,true,(286099/1000000)⟩, ⟨26,7,false,(125961/250000)⟩, ⟨40,3,true,(4387/10000)⟩, ⟨42,4,true,(13027/25000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨27,2,true,(35323/62500)⟩, ⟨43,11,false,(268161/500000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (2,7,8) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-212673146149/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-123438017/8000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1121753143019/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((20091843963/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-39200651261/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((648658147/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((2960258811/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1103860179/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-143507657/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-122501336583/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-32698321409/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,6,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((6828269741/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (2,7,8) false) :: tb12
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht12 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (0,4,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb18 := (Bracket.fact (0,4,6) false) :: tb17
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
  have hf20 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (0,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
          [(1,[5, 10]), (-1,[0, 10])] ((585321/1000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (1,8,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨148, false, (371449/500000)⟩, ⟨146, false, (585321/1000000)⟩, ⟨134, false, (43571/50000)⟩, ⟨128, false, (410235682491/500000000000)⟩, ⟨259, false, (361397/500000)⟩, ⟨249, false, (847959/1000000)⟩, ⟨124, false, (43571/50000)⟩, ⟨245, false, (6860615907/10000000000)⟩, ⟨123, false, (15746428687/25000000000)⟩, ⟨234, false, (15746428687/25000000000)⟩, ⟨18, false, (585321/1000000)⟩, ⟨15, false, (102411859407/200000000000)⟩, ⟨14, false, (585321/1000000)⟩, ⟨45, false, (15859591773/25000000000)⟩, ⟨13, false, (102411859407/200000000000)⟩, ⟨35, false, (174967/200000)⟩, ⟨34, false, (20635308749/25000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3292180219/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (462556449/1000000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3842772427/10000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (23271512623/62500000000)⟩, ⟨29, true, (121585819331/1000000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (371449/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((371449/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (585321/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((585321/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (43571/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((43571/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (410235682491/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((410235682491/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (361397/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((361397/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (847959/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((847959/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (43571/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((43571/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (6860615907/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((6860615907/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (15746428687/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((15746428687/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (15746428687/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((15746428687/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (585321/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((585321/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (102411859407/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((102411859407/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (585321/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((585321/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (15859591773/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((15859591773/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (102411859407/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((102411859407/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (174967/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((174967/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (20635308749/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((20635308749/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (3292180219/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-3292180219/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (462556449/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-462556449/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3842772427/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3842772427/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (23271512623/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-23271512623/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (121585819331/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-121585819331/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(1,[14, 478]), (-1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 4 3 1 6 8
def clause : Clause := [[(-1,[136, 48]), (1,[168, 34]), (-1,[368, 14]), (-1,[138, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [44, 35, 42, 40, 4], ⟨246, true, (125193/1000000)⟩⟩, ⟨.polynomial 1, [47, 33, 46, 34, 10], ⟨138, true, (27373/250000)⟩⟩, ⟨.polynomial 2, [59, 29, 54, 35, 14], ⟨347, true, (26531/200000)⟩⟩, ⟨.polynomial 3, [64, 28, 52, 46, 15], ⟨129, true, (31261/250000)⟩⟩, ⟨.polynomial 4, [60, 26, 53, 35, 15], ⟨139, true, (146339/1000000)⟩⟩, ⟨.polynomial 5, [47, 27, 1, 34, 9], ⟨149, true, (13173/125000)⟩⟩, ⟨.polynomial 6, [60, 45, 33, 68, 58, 47, 13], ⟨17, true, (127731/1000000)⟩⟩, ⟨.polynomial 7, [35, 46, 31, 48, 34, 47, 14], ⟨167, true, (51259/500000)⟩⟩]
def state0 : List Endpoint := [⟨167, true, (51259/500000)⟩, ⟨17, true, (127731/1000000)⟩, ⟨149, true, (13173/125000)⟩, ⟨139, true, (146339/1000000)⟩, ⟨129, true, (31261/250000)⟩, ⟨347, true, (26531/200000)⟩, ⟨138, true, (27373/250000)⟩, ⟨246, true, (125193/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 6, 55, 41, 59, 38, 22], ⟨468, true, (154567/1000000)⟩⟩, ⟨.polynomial 9, [49, 4, 44, 40, 47, 39, 17], ⟨569, true, (70289/500000)⟩⟩, ⟨.polynomial 10, [70, 63, 9], ⟨24, true, (311193/1000000)⟩⟩, ⟨.polynomial 11, [63, 4, 38], ⟨14, true, (313731/1000000)⟩⟩, ⟨.polynomial 12, [65, 59, 3], ⟨48, true, (340567/1000000)⟩⟩, ⟨.polynomial 13, [53, 48, 3], ⟨259, true, (163289/500000)⟩⟩, ⟨.polynomial 14, [51, 50, 6], ⟨127, true, (144259/500000)⟩⟩, ⟨.polynomial 15, [42, 39, 7], ⟨146, true, (144259/500000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (144259/500000)⟩, ⟨127, true, (144259/500000)⟩, ⟨259, true, (163289/500000)⟩, ⟨48, true, (340567/1000000)⟩, ⟨14, true, (313731/1000000)⟩, ⟨24, true, (311193/1000000)⟩, ⟨569, true, (70289/500000)⟩, ⟨468, true, (154567/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [3, 33], ⟨248, true, (110859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [31, 47, 67, 72, 4, 49, 43], ⟨468, true, (5367/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [30, 45, 11, 70, 7, 61], ⟨247, true, (4991/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [31, 46, 12, 71, 80, 25], ⟨127, false, (579729/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [32, 47, 13, 72, 78, 25, 16], ⟨279, false, (269657/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [33, 48, 14, 73, 8, 47], ⟨478, true, (98441/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [32, 42, 69, 72, 85, 68, 67], ⟨236, true, (122553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [29, 7, 60, 22, 9, 52, 45], ⟨569, true, (34067/200000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (34067/200000)⟩, ⟨236, true, (122553/1000000)⟩, ⟨478, true, (98441/1000000)⟩, ⟨279, false, (269657/500000)⟩, ⟨127, false, (579729/1000000)⟩, ⟨247, true, (4991/31250)⟩, ⟨468, true, (5367/31250)⟩, ⟨248, true, (110859/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [30, 51, 9, 5, 69, 56, 22], ⟨378, true, (48011/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [31, 52, 10, 6, 67, 19], ⟨479, true, (93379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [31, 49, 61, 25, 87, 14, 75], ⟨16, true, (14651/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [32, 50, 62, 26, 70, 23], ⟨126, true, (5911/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [33, 2, 62, 9, 89, 16, 77], ⟨17, true, (82813/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [9, 21, 65, 1, 74, 27, 4], ⟨368, true, (48069/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [9, 48, 65, 66, 11, 72], ⟨246, true, (29443/200000)⟩⟩, ⟨.polynomial 17, [91, 84, 0], ⟨24, true, (66643/200000)⟩⟩]
def state3 : List Endpoint := [⟨24, true, (66643/200000)⟩, ⟨246, true, (29443/200000)⟩, ⟨368, true, (48069/500000)⟩, ⟨17, true, (82813/500000)⟩, ⟨126, true, (5911/62500)⟩, ⟨16, true, (14651/125000)⟩, ⟨479, true, (93379/1000000)⟩, ⟨378, true, (48011/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨24, true, (66643/200000)⟩, ⟨246, true, (29443/200000)⟩, ⟨368, true, (48069/500000)⟩, ⟨17, true, (82813/500000)⟩, ⟨126, true, (5911/62500)⟩, ⟨16, true, (14651/125000)⟩, ⟨479, true, (93379/1000000)⟩, ⟨569, true, (34067/200000)⟩, ⟨236, true, (122553/1000000)⟩, ⟨478, true, (98441/1000000)⟩, ⟨279, false, (269657/500000)⟩, ⟨127, false, (579729/1000000)⟩, ⟨468, true, (5367/31250)⟩, ⟨248, true, (110859/1000000)⟩, ⟨146, true, (144259/500000)⟩, ⟨149, true, (13173/125000)⟩, ⟨129, true, (31261/250000)⟩, ⟨347, true, (26531/200000)⟩, ⟨148, false, (371449/500000)⟩, ⟨146, false, (585321/1000000)⟩, ⟨134, false, (43571/50000)⟩, ⟨128, false, (410235682491/500000000000)⟩, ⟨259, false, (361397/500000)⟩, ⟨249, false, (847959/1000000)⟩, ⟨124, false, (43571/50000)⟩, ⟨245, false, (6860615907/10000000000)⟩, ⟨234, false, (15746428687/25000000000)⟩, ⟨18, false, (585321/1000000)⟩, ⟨14, false, (585321/1000000)⟩, ⟨45, false, (15859591773/25000000000)⟩, ⟨13, false, (102411859407/200000000000)⟩, ⟨35, false, (174967/200000)⟩, ⟨34, false, (20635308749/25000000000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3292180219/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (462556449/1000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3842772427/10000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 26, 28, 29, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 59, 61, 62, 63, 64, 65, 67, 68, 71, 72, 73, 74, 75, 77, 79, 80, 81, 84, 85, 87, 91, 92, 93, 95] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 18, [56, 3, 39], ⟨14, true, (175813/500000)⟩⟩, ⟨.polynomial 19, [58, 54, 13], ⟨48, true, (22359/62500)⟩⟩, ⟨.polynomial 20, [29, 7, 55], ⟨168, false, (375113/1000000)⟩⟩, ⟨.polynomial 21, [11, 7, 44], ⟨123, true, (310129/1000000)⟩⟩, ⟨.polynomial 22, [52, 49, 11], ⟨259, true, (71267/200000)⟩⟩, ⟨.polynomial 23, [44, 14, 40], ⟨148, true, (284441/1000000)⟩⟩, ⟨.polynomial 24, [44, 12, 40], ⟨469, true, (279379/1000000)⟩⟩, ⟨.polynomial 25, [3, 20, 59, 58, 28], ⟨234, true, (120567/1000000)⟩⟩]
def state4 : List Endpoint := [⟨234, true, (120567/1000000)⟩, ⟨469, true, (279379/1000000)⟩, ⟨148, true, (284441/1000000)⟩, ⟨259, true, (71267/200000)⟩, ⟨123, true, (310129/1000000)⟩, ⟨168, false, (375113/1000000)⟩, ⟨48, true, (22359/62500)⟩, ⟨14, true, (175813/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [59, 53, 9, 24, 31], ⟨126, true, (97823/1000000)⟩⟩, ⟨.polynomial 1, [5, 52, 61, 53, 35], ⟨138, true, (14261/125000)⟩⟩, ⟨.polynomial 27, [10, 49, 66, 61, 38], ⟨247, true, (163211/1000000)⟩⟩, ⟨.polynomial 28, [67, 5, 9, 50, 39], ⟨478, true, (51017/500000)⟩⟩, ⟨.polynomial 29, [4, 6, 63, 55, 32], ⟨248, true, (113419/1000000)⟩⟩, ⟨.polynomial 30, [2, 28, 63, 52, 37], ⟨479, true, (93803/1000000)⟩⟩, ⟨.polynomial 3, [75, 29, 69, 65, 42], ⟨129, true, (127011/1000000)⟩⟩, ⟨.polynomial 5, [65, 52, 0, 55, 37], ⟨149, true, (105637/1000000)⟩⟩]
def state5 : List Endpoint := [⟨149, true, (105637/1000000)⟩, ⟨129, true, (127011/1000000)⟩, ⟨479, true, (93803/1000000)⟩, ⟨248, true, (113419/1000000)⟩, ⟨478, true, (51017/500000)⟩, ⟨247, true, (163211/1000000)⟩, ⟨138, true, (14261/125000)⟩, ⟨126, true, (97823/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [57, 14, 18, 15, 6, 73, 48], ⟨168, true, (23529/250000)⟩⟩, ⟨.polynomial 7, [31, 64, 55, 66, 56, 65, 42], ⟨167, true, (1622/15625)⟩⟩, ⟨.polynomial 32, [56, 13, 4, 66, 11, 65, 43], ⟨679, true, (9889/100000)⟩⟩, ⟨.polynomial 33, [62, 10, 6, 60, 71, 33, 16], ⟨234, true, (123903/1000000)⟩⟩, ⟨.polynomial 34, [28, 11, 61], ⟨123, true, (9793/31250)⟩⟩, ⟨.polynomial 14, [12, 67, 3], ⟨127, true, (294631/1000000)⟩⟩, ⟨.polynomial 35, [68, 67, 3], ⟨279, true, (28489/100000)⟩⟩, ⟨.polynomial 15, [62, 61, 5], ⟨146, true, (18113/62500)⟩⟩]
def state6 : List Endpoint := [⟨146, true, (18113/62500)⟩, ⟨279, true, (28489/100000)⟩, ⟨127, true, (294631/1000000)⟩, ⟨123, true, (9793/31250)⟩, ⟨234, true, (123903/1000000)⟩, ⟨679, true, (9889/100000)⟩, ⟨167, true, (1622/15625)⟩, ⟨168, true, (23529/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [63, 12, 59], ⟨148, true, (144017/500000)⟩⟩, ⟨.polynomial 37, [63, 11, 6], ⟨469, true, (285693/1000000)⟩⟩, ⟨.polynomial 16, [24, 59], ⟨248, true, (2329/20000)⟩⟩, ⟨.polynomial 38, [86, 37], ⟨29, true, (65957/500000)⟩⟩, ⟨.polynomial 39, [27, 57], ⟨15, true, (5343/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [59, 70, 34, 87, 27, 72, 4], ⟨468, true, (22063/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [58, 69, 33, 86, 2, 53, 15], ⟨279, false, (6717/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [59, 70, 34, 87, 29, 6], ⟨478, true, (20521/200000)⟩⟩]
def state7 : List Endpoint := [⟨478, true, (20521/200000)⟩, ⟨279, false, (6717/12500)⟩, ⟨468, true, (22063/125000)⟩, ⟨15, true, (5343/40000)⟩, ⟨29, true, (65957/500000)⟩, ⟨248, true, (2329/20000)⟩, ⟨469, true, (285693/1000000)⟩, ⟨148, true, (144017/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [59, 15, 85, 37, 94, 11, 84], ⟨236, true, (64007/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 9, 24, 34, 28, 73, 70], ⟨569, true, (180577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [58, 73, 12, 23, 86, 77, 24], ⟨378, true, (96949/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [59, 74, 13, 24, 85, 19], ⟨479, true, (1877/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [59, 10, 81, 37, 97, 35, 91], ⟨16, true, (30341/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [60, 11, 82, 38, 88, 22], ⟨126, true, (19633/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [61, 2, 15, 27, 99, 37, 93], ⟨17, true, (17989/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [50, 21, 85, 1, 19, 83, 56], ⟨346, true, (179711/1000000)⟩⟩]
def state8 : List Endpoint := [⟨346, true, (179711/1000000)⟩, ⟨17, true, (17989/100000)⟩, ⟨126, true, (19633/200000)⟩, ⟨16, true, (30341/250000)⟩, ⟨479, true, (1877/20000)⟩, ⟨378, true, (96949/1000000)⟩, ⟨569, true, (180577/1000000)⟩, ⟨236, true, (64007/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, true, (179711/1000000)⟩, ⟨17, true, (17989/100000)⟩, ⟨126, true, (19633/200000)⟩, ⟨16, true, (30341/250000)⟩, ⟨479, true, (1877/20000)⟩, ⟨378, true, (96949/1000000)⟩, ⟨569, true, (180577/1000000)⟩, ⟨236, true, (64007/500000)⟩, ⟨478, true, (20521/200000)⟩, ⟨279, false, (6717/12500)⟩, ⟨468, true, (22063/125000)⟩, ⟨15, true, (5343/40000)⟩, ⟨248, true, (2329/20000)⟩, ⟨146, true, (18113/62500)⟩, ⟨679, true, (9889/100000)⟩, ⟨167, true, (1622/15625)⟩, ⟨149, true, (105637/1000000)⟩, ⟨129, true, (127011/1000000)⟩, ⟨247, true, (163211/1000000)⟩, ⟨138, true, (14261/125000)⟩, ⟨127, false, (579729/1000000)⟩, ⟨347, true, (26531/200000)⟩, ⟨148, false, (371449/500000)⟩, ⟨146, false, (585321/1000000)⟩, ⟨259, false, (361397/500000)⟩, ⟨249, false, (847959/1000000)⟩, ⟨124, false, (43571/50000)⟩, ⟨245, false, (6860615907/10000000000)⟩, ⟨234, false, (15746428687/25000000000)⟩, ⟨18, false, (585321/1000000)⟩, ⟨14, false, (585321/1000000)⟩, ⟨45, false, (15859591773/25000000000)⟩, ⟨13, false, (102411859407/200000000000)⟩, ⟨35, false, (174967/200000)⟩, ⟨34, false, (20635308749/25000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3292180219/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (462556449/1000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 21, 22, 24, 25, 29, 30, 51, 57, 58, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [20, 15, 47, 2, 52, 19, 5], ⟨368, true, (97051/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [10, 15, 47, 48, 19, 51], ⟨246, true, (37089/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [24, 38, 10, 42, 2, 44, 1], ⟨367, true, (52181/500000)⟩⟩, ⟨.polynomial 17, [63, 60, 1], ⟨24, true, (83589/250000)⟩⟩, ⟨.polynomial 40, [62, 7, 46], ⟨13, true, (76841/250000)⟩⟩, ⟨.polynomial 18, [61, 6, 45], ⟨14, true, (36589/100000)⟩⟩, ⟨.polynomial 19, [63, 59, 16], ⟨48, true, (45313/125000)⟩⟩, ⟨.polynomial 20, [36, 10, 60], ⟨168, false, (370957/1000000)⟩⟩]
def state9 : List Endpoint := [⟨168, false, (370957/1000000)⟩, ⟨48, true, (45313/125000)⟩, ⟨14, true, (36589/100000)⟩, ⟨13, true, (76841/250000)⟩, ⟨24, true, (83589/250000)⟩, ⟨367, true, (52181/500000)⟩, ⟨246, true, (37089/250000)⟩, ⟨368, true, (97051/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 21, [15, 10, 50], ⟨123, true, (319179/1000000)⟩⟩, ⟨.polynomial 22, [58, 55, 15], ⟨259, true, (366577/1000000)⟩⟩, ⟨.polynomial 23, [50, 18, 46], ⟨148, true, (57721/200000)⟩⟩, ⟨.polynomial 24, [50, 15, 25], ⟨469, true, (14287/50000)⟩⟩, ⟨.polynomial 26, [63, 58, 10, 29, 37], ⟨126, true, (19667/200000)⟩⟩, ⟨.polynomial 1, [4, 57, 65, 58, 41], ⟨138, true, (4617/40000)⟩⟩, ⟨.polynomial 27, [10, 54, 70, 65, 44], ⟨247, true, (2553/15625)⟩⟩, ⟨.polynomial 28, [71, 4, 8, 55, 45], ⟨478, true, (25863/250000)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (25863/250000)⟩, ⟨247, true, (2553/15625)⟩, ⟨138, true, (4617/40000)⟩, ⟨126, true, (19667/200000)⟩, ⟨469, true, (14287/50000)⟩, ⟨148, true, (57721/200000)⟩, ⟨259, true, (366577/1000000)⟩, ⟨123, true, (319179/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [1, 32, 66, 56, 42], ⟨479, true, (5867/62500)⟩⟩, ⟨.polynomial 3, [78, 33, 72, 68, 47], ⟨129, true, (31763/250000)⟩⟩, ⟨.polynomial 5, [68, 56, 0, 59, 42], ⟨149, true, (52821/500000)⟩⟩, ⟨.polynomial 31, [61, 12, 18, 13, 5, 76, 53], ⟨168, true, (96869/1000000)⟩⟩, ⟨.polynomial 32, [59, 10, 3, 69, 8, 68, 47], ⟨679, true, (2023/20000)⟩⟩, ⟨.polynomial 33, [65, 8, 33, 63, 73, 34, 13], ⟨234, true, (63251/500000)⟩⟩, ⟨.polynomial 41, [65, 76, 33, 19, 17, 59, 55], ⟨167, true, (20921/200000)⟩⟩, ⟨.polynomial 34, [30, 10, 65], ⟨123, true, (319349/1000000)⟩⟩]
def state11 : List Endpoint := [⟨123, true, (319349/1000000)⟩, ⟨167, true, (20921/200000)⟩, ⟨234, true, (63251/500000)⟩, ⟨679, true, (2023/20000)⟩, ⟨168, true, (96869/1000000)⟩, ⟨149, true, (52821/500000)⟩, ⟨129, true, (31763/250000)⟩, ⟨479, true, (5867/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 14, [11, 71, 1], ⟨127, true, (14797/50000)⟩⟩, ⟨.polynomial 35, [72, 71, 4], ⟨279, true, (5743/20000)⟩⟩, ⟨.polynomial 15, [66, 65, 3], ⟨146, true, (58121/200000)⟩⟩, ⟨.polynomial 36, [67, 11, 63], ⟨148, true, (72363/250000)⟩⟩, ⟨.polynomial 37, [67, 11, 7], ⟨469, true, (144011/500000)⟩⟩, ⟨.polynomial 16, [22, 64], ⟨248, true, (117999/1000000)⟩⟩, ⟨.polynomial 38, [89, 39], ⟨29, true, (132447/1000000)⟩⟩, ⟨.polynomial 39, [25, 62], ⟨15, true, (138993/1000000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (138993/1000000)⟩, ⟨29, true, (132447/1000000)⟩, ⟨248, true, (117999/1000000)⟩, ⟨469, true, (144011/500000)⟩, ⟨148, true, (72363/250000)⟩, ⟨146, true, (58121/200000)⟩, ⟨279, true, (5743/20000)⟩, ⟨127, true, (14797/50000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 74, 35, 90, 25, 76, 4], ⟨468, true, (88813/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [63, 73, 34, 89, 2, 58, 15], ⟨279, false, (537269/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [64, 74, 35, 90, 27, 6], ⟨478, true, (103587/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [64, 15, 88, 38, 97, 11, 87], ⟨236, true, (128963/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 9, 23, 34, 26, 77, 74], ⟨569, true, (184233/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,8, false⟩, [63, 77, 12, 22, 89, 81, 23], ⟨378, true, (24301/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [64, 78, 13, 23, 88, 19], ⟨479, true, (93873/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [64, 10, 85, 37, 100, 33, 94], ⟨16, true, (122929/1000000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (122929/1000000)⟩, ⟨479, true, (93873/1000000)⟩, ⟨378, true, (24301/250000)⟩, ⟨569, true, (184233/1000000)⟩, ⟨236, true, (128963/1000000)⟩, ⟨478, true, (103587/1000000)⟩, ⟨279, false, (537269/1000000)⟩, ⟨468, true, (88813/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨16, true, (122929/1000000)⟩, ⟨479, true, (93873/1000000)⟩, ⟨378, true, (24301/250000)⟩, ⟨569, true, (184233/1000000)⟩, ⟨236, true, (128963/1000000)⟩, ⟨478, true, (103587/1000000)⟩, ⟨279, false, (537269/1000000)⟩, ⟨468, true, (88813/500000)⟩, ⟨15, true, (138993/1000000)⟩, ⟨248, true, (117999/1000000)⟩, ⟨469, true, (144011/500000)⟩, ⟨146, true, (58121/200000)⟩, ⟨279, true, (5743/20000)⟩, ⟨167, true, (20921/200000)⟩, ⟨234, true, (63251/500000)⟩, ⟨679, true, (2023/20000)⟩, ⟨149, true, (52821/500000)⟩, ⟨129, true, (31763/250000)⟩, ⟨247, true, (2553/15625)⟩, ⟨138, true, (4617/40000)⟩, ⟨14, true, (36589/100000)⟩, ⟨246, true, (37089/250000)⟩, ⟨127, false, (579729/1000000)⟩, ⟨347, true, (26531/200000)⟩, ⟨148, false, (371449/500000)⟩, ⟨146, false, (585321/1000000)⟩, ⟨249, false, (847959/1000000)⟩, ⟨124, false, (43571/50000)⟩, ⟨245, false, (6860615907/10000000000)⟩, ⟨234, false, (15746428687/25000000000)⟩, ⟨18, false, (585321/1000000)⟩, ⟨14, false, (585321/1000000)⟩, ⟨45, false, (15859591773/25000000000)⟩, ⟨13, false, (102411859407/200000000000)⟩, ⟨35, false, (174967/200000)⟩, ⟨34, false, (20635308749/25000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3292180219/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (462556449/1000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 17, 18, 19, 21, 22, 25, 26, 34, 38, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [26, 10, 47, 21, 52, 17], ⟨126, true, (98343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [27, 2, 13, 19, 63, 21, 57], ⟨17, true, (18541/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [24, 15, 50, 1, 16, 48, 25], ⟨346, true, (36291/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [25, 16, 51, 2, 56, 22, 5], ⟨368, true, (9731/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [10, 19, 51, 52, 22, 55], ⟨246, true, (37103/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [30, 18, 45, 46, 50, 24, 1], ⟨378, true, (97247/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [30, 43, 11, 47, 3, 49, 2], ⟨367, true, (26153/250000)⟩⟩, ⟨.polynomial 17, [68, 65, 2], ⟨24, true, (83603/250000)⟩⟩]
def state14 : List Endpoint := [⟨24, true, (83603/250000)⟩, ⟨367, true, (26153/250000)⟩, ⟨378, true, (97247/1000000)⟩, ⟨246, true, (37103/250000)⟩, ⟨368, true, (9731/100000)⟩, ⟨346, true, (36291/200000)⟩, ⟨17, true, (18541/100000)⟩, ⟨126, true, (98343/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 40, [67, 8, 51], ⟨13, true, (308929/1000000)⟩⟩, ⟨.polynomial 18, [66, 7, 50], ⟨14, true, (37141/100000)⟩⟩, ⟨.polynomial 19, [68, 64, 17], ⟨48, true, (181813/500000)⟩⟩, ⟨.polynomial 20, [41, 11, 65], ⟨168, false, (23087/62500)⟩⟩, ⟨.polynomial 21, [16, 11, 55], ⟨123, true, (160153/500000)⟩⟩, ⟨.polynomial 22, [63, 60, 16], ⟨259, true, (370233/1000000)⟩⟩, ⟨.polynomial 23, [55, 19, 51], ⟨148, true, (289587/1000000)⟩⟩, ⟨.polynomial 24, [55, 16, 30], ⟨469, true, (288023/1000000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (288023/1000000)⟩, ⟨148, true, (289587/1000000)⟩, ⟨259, true, (370233/1000000)⟩, ⟨123, true, (160153/500000)⟩, ⟨168, false, (23087/62500)⟩, ⟨48, true, (181813/500000)⟩, ⟨14, true, (37141/100000)⟩, ⟨13, true, (308929/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [68, 63, 11, 33, 42], ⟨126, true, (98351/1000000)⟩⟩, ⟨.polynomial 1, [4, 62, 70, 63, 46], ⟨138, true, (115591/1000000)⟩⟩, ⟨.polynomial 27, [10, 59, 75, 70, 49], ⟨247, true, (163401/1000000)⟩⟩, ⟨.polynomial 28, [76, 4, 8, 60, 50], ⟨478, true, (103787/1000000)⟩⟩, ⟨.polynomial 30, [1, 36, 71, 61, 47], ⟨479, true, (46937/500000)⟩⟩, ⟨.polynomial 31, [64, 10, 17, 11, 3, 79, 56], ⟨168, true, (4889/50000)⟩⟩, ⟨.polynomial 32, [62, 8, 1, 72, 6, 71, 50], ⟨679, true, (20391/200000)⟩⟩, ⟨.polynomial 33, [68, 6, 32, 66, 76, 34, 11], ⟨234, true, (127633/1000000)⟩⟩]
def state16 : List Endpoint := [⟨234, true, (127633/1000000)⟩, ⟨679, true, (20391/200000)⟩, ⟨168, true, (4889/50000)⟩, ⟨479, true, (46937/500000)⟩, ⟨478, true, (103787/1000000)⟩, ⟨247, true, (163401/1000000)⟩, ⟨138, true, (115591/1000000)⟩, ⟨126, true, (98351/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 41, [68, 79, 32, 17, 15, 62, 58], ⟨167, true, (52729/500000)⟩⟩, ⟨.polynomial 34, [29, 8, 68], ⟨123, true, (160157/500000)⟩⟩, ⟨.polynomial 35, [74, 73, 3], ⟨279, true, (57591/200000)⟩⟩, ⟨.polynomial 15, [68, 67, 2], ⟨146, true, (145729/500000)⟩⟩, ⟨.polynomial 36, [69, 8, 65], ⟨148, true, (289787/1000000)⟩⟩, ⟨.polynomial 37, [69, 8, 6], ⟨469, true, (288829/1000000)⟩⟩, ⟨.polynomial 16, [19, 66], ⟨248, true, (23673/200000)⟩⟩, ⟨.polynomial 38, [91, 37], ⟨29, true, (16559/125000)⟩⟩]
def state17 : List Endpoint := [⟨29, true, (16559/125000)⟩, ⟨248, true, (23673/200000)⟩, ⟨469, true, (288829/1000000)⟩, ⟨148, true, (289787/1000000)⟩, ⟨146, true, (145729/500000)⟩, ⟨279, true, (57591/200000)⟩, ⟨123, true, (160157/500000)⟩, ⟨167, true, (52729/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨29, true, (16559/125000)⟩, ⟨248, true, (23673/200000)⟩, ⟨469, true, (288829/1000000)⟩, ⟨148, true, (289787/1000000)⟩, ⟨146, true, (145729/500000)⟩, ⟨279, true, (57591/200000)⟩, ⟨123, true, (160157/500000)⟩, ⟨167, true, (52729/500000)⟩, ⟨234, true, (127633/1000000)⟩, ⟨679, true, (20391/200000)⟩, ⟨168, true, (4889/50000)⟩, ⟨479, true, (46937/500000)⟩, ⟨247, true, (163401/1000000)⟩, ⟨138, true, (115591/1000000)⟩, ⟨126, true, (98351/1000000)⟩, ⟨259, true, (370233/1000000)⟩, ⟨48, true, (181813/500000)⟩, ⟨14, true, (37141/100000)⟩, ⟨378, true, (97247/1000000)⟩, ⟨246, true, (37103/250000)⟩, ⟨17, true, (18541/100000)⟩, ⟨16, true, (122929/1000000)⟩, ⟨129, true, (31763/250000)⟩, ⟨127, false, (579729/1000000)⟩, ⟨347, true, (26531/200000)⟩, ⟨148, false, (371449/500000)⟩, ⟨146, false, (585321/1000000)⟩, ⟨249, false, (847959/1000000)⟩, ⟨124, false, (43571/50000)⟩, ⟨245, false, (6860615907/10000000000)⟩, ⟨234, false, (15746428687/25000000000)⟩, ⟨18, false, (585321/1000000)⟩, ⟨14, false, (585321/1000000)⟩, ⟨45, false, (15859591773/25000000000)⟩, ⟨13, false, (102411859407/200000000000)⟩, ⟨35, false, (174967/200000)⟩, ⟨34, false, (20635308749/25000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3292180219/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (462556449/1000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 21, 22, 26, 27, 30, 32, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 94, 95] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 39, [17, 33], ⟨15, true, (14109/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [35, 45, 22, 60, 17, 47, 4], ⟨468, true, (177891/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [34, 44, 22, 59, 2, 29, 24], ⟨279, false, (107453/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [35, 45, 23, 60, 19, 6], ⟨478, true, (51909/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [35, 14, 58, 25, 65, 10, 57], ⟨236, true, (129117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [33, 9, 19, 24, 20, 48, 45], ⟨569, true, (46431/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [33, 8, 54, 25, 66, 23, 62], ⟨16, true, (61767/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [34, 18, 12, 19, 67, 24, 63], ⟨17, true, (23443/125000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (23443/125000)⟩, ⟨16, true, (61767/500000)⟩, ⟨569, true, (46431/250000)⟩, ⟨236, true, (129117/1000000)⟩, ⟨478, true, (51909/500000)⟩, ⟨279, false, (107453/200000)⟩, ⟨468, true, (177891/1000000)⟩, ⟨15, true, (14109/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [31, 15, 57, 22, 16, 55, 32], ⟨346, true, (182213/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [32, 16, 58, 23, 62, 22, 27], ⟨368, true, (1521/15625)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [7, 19, 58, 59, 22, 62], ⟨246, true, (29683/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [37, 18, 52, 53, 57, 24, 1], ⟨378, true, (97279/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [37, 50, 8, 54, 3, 56, 2], ⟨367, true, (104711/1000000)⟩⟩, ⟨.polynomial 40, [72, 6, 57], ⟨13, true, (154767/500000)⟩⟩, ⟨.polynomial 18, [71, 6, 56], ⟨14, true, (46693/125000)⟩⟩, ⟨.polynomial 19, [73, 69, 13], ⟨48, true, (363891/1000000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (363891/1000000)⟩, ⟨14, true, (46693/125000)⟩, ⟨13, true, (154767/500000)⟩, ⟨367, true, (104711/1000000)⟩, ⟨378, true, (97279/1000000)⟩, ⟨246, true, (29683/200000)⟩, ⟨368, true, (1521/15625)⟩, ⟨346, true, (182213/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 20, [47, 9, 70], ⟨168, false, (368787/1000000)⟩⟩, ⟨.polynomial 21, [12, 31, 61], ⟨123, true, (80117/250000)⟩⟩, ⟨.polynomial 22, [69, 66, 12], ⟨259, true, (92931/250000)⟩⟩, ⟨.polynomial 23, [61, 15, 57], ⟨148, true, (144909/500000)⟩⟩, ⟨.polynomial 1, [2, 66, 73, 67, 50], ⟨138, true, (23123/200000)⟩⟩, ⟨.polynomial 28, [78, 1, 5, 63, 53], ⟨478, true, (20773/200000)⟩⟩, ⟨.polynomial 31, [66, 6, 12, 7, 1, 80, 58], ⟨168, true, (98079/1000000)⟩⟩, ⟨.polynomial 32, [64, 4, 34, 74, 25, 73, 52], ⟨679, true, (102267/1000000)⟩⟩]
def state20 : List Endpoint := [⟨679, true, (102267/1000000)⟩, ⟨168, true, (98079/1000000)⟩, ⟨478, true, (20773/200000)⟩, ⟨138, true, (23123/200000)⟩, ⟨148, true, (144909/500000)⟩, ⟨259, true, (92931/250000)⟩, ⟨123, true, (80117/250000)⟩, ⟨168, false, (368787/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 33, [70, 38, 25, 68, 77, 28, 7], ⟨234, true, (2563/20000)⟩⟩, ⟨.polynomial 41, [70, 80, 24, 12, 11, 64, 60], ⟨167, true, (105789/1000000)⟩⟩, ⟨.polynomial 35, [75, 74, 2], ⟨279, true, (288267/1000000)⟩⟩, ⟨.polynomial 15, [69, 68, 1], ⟨146, true, (291789/1000000)⟩⟩, ⟨.polynomial 36, [70, 6, 66], ⟨148, true, (57973/200000)⟩⟩, ⟨.polynomial 37, [70, 40, 5], ⟨469, true, (289141/1000000)⟩⟩, ⟨.polynomial 16, [14, 67], ⟨248, true, (118451/1000000)⟩⟩, ⟨.polynomial 39, [16, 64], ⟨15, true, (141901/1000000)⟩⟩]
def state21 : List Endpoint := [⟨15, true, (141901/1000000)⟩, ⟨248, true, (118451/1000000)⟩, ⟨469, true, (289141/1000000)⟩, ⟨148, true, (57973/200000)⟩, ⟨146, true, (291789/1000000)⟩, ⟨279, true, (288267/1000000)⟩, ⟨167, true, (105789/1000000)⟩, ⟨234, true, (2563/20000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨15, true, (141901/1000000)⟩, ⟨248, true, (118451/1000000)⟩, ⟨469, true, (289141/1000000)⟩, ⟨148, true, (57973/200000)⟩, ⟨146, true, (291789/1000000)⟩, ⟨279, true, (288267/1000000)⟩, ⟨167, true, (105789/1000000)⟩, ⟨234, true, (2563/20000)⟩, ⟨168, true, (98079/1000000)⟩, ⟨138, true, (23123/200000)⟩, ⟨259, true, (92931/250000)⟩, ⟨123, true, (80117/250000)⟩, ⟨48, true, (363891/1000000)⟩, ⟨14, true, (46693/125000)⟩, ⟨378, true, (97279/1000000)⟩, ⟨246, true, (29683/200000)⟩, ⟨17, true, (23443/125000)⟩, ⟨16, true, (61767/500000)⟩, ⟨479, true, (46937/500000)⟩, ⟨247, true, (163401/1000000)⟩, ⟨126, true, (98351/1000000)⟩, ⟨127, false, (579729/1000000)⟩, ⟨347, true, (26531/200000)⟩, ⟨148, false, (371449/500000)⟩, ⟨146, false, (585321/1000000)⟩, ⟨249, false, (847959/1000000)⟩, ⟨124, false, (43571/50000)⟩, ⟨245, false, (6860615907/10000000000)⟩, ⟨234, false, (15746428687/25000000000)⟩, ⟨18, false, (585321/1000000)⟩, ⟨14, false, (585321/1000000)⟩, ⟨45, false, (15859591773/25000000000)⟩, ⟨13, false, (102411859407/200000000000)⟩, ⟨35, false, (174967/200000)⟩, ⟨34, false, (20635308749/25000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3292180219/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (462556449/1000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 14, 16, 17, 20, 21, 24, 25, 43, 44, 46, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [32, 42, 17, 57, 12, 44, 3], ⟨468, true, (177953/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [31, 41, 17, 56, 13, 4], ⟨478, true, (103873/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [31, 10, 54, 19, 61, 13, 53], ⟨236, true, (129141/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [29, 7, 23, 18, 13, 44, 41], ⟨569, true, (23291/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [29, 6, 50, 19, 62, 17, 58], ⟨16, true, (15471/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [30, 23, 10, 24, 63, 18, 59], ⟨17, true, (47093/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [27, 12, 53, 26, 13, 51, 28], ⟨346, true, (182559/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [28, 13, 54, 27, 58, 16, 21], ⟨368, true, (97353/1000000)⟩⟩]
def state22 : List Endpoint := [⟨368, true, (97353/1000000)⟩, ⟨346, true, (182559/1000000)⟩, ⟨17, true, (47093/250000)⟩, ⟨16, true, (15471/125000)⟩, ⟨569, true, (23291/125000)⟩, ⟨236, true, (129141/1000000)⟩, ⟨478, true, (103873/1000000)⟩, ⟨468, true, (177953/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [32, 14, 47, 48, 52, 17, 0], ⟨378, true, (24321/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [32, 45, 7, 49, 2, 51, 1], ⟨367, true, (26189/250000)⟩⟩, ⟨.polynomial 40, [67, 5, 52], ⟨13, true, (38721/125000)⟩⟩, ⟨.polynomial 18, [66, 5, 51], ⟨14, true, (93593/250000)⟩⟩, ⟨.polynomial 19, [68, 64, 11], ⟨48, true, (363953/1000000)⟩⟩, ⟨.polynomial 20, [42, 8, 65], ⟨168, false, (368553/1000000)⟩⟩, ⟨.polynomial 21, [11, 34, 56], ⟨123, true, (80123/250000)⟩⟩, ⟨.polynomial 22, [64, 61, 11], ⟨259, true, (46541/125000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (46541/125000)⟩, ⟨123, true, (80123/250000)⟩, ⟨168, false, (368553/1000000)⟩, ⟨48, true, (363953/1000000)⟩, ⟨14, true, (93593/250000)⟩, ⟨13, true, (38721/125000)⟩, ⟨367, true, (26189/250000)⟩, ⟨378, true, (24321/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 23, [56, 14, 52], ⟨148, true, (289873/1000000)⟩⟩, ⟨.polynomial 1, [2, 61, 68, 62, 45], ⟨138, true, (115619/1000000)⟩⟩, ⟨.polynomial 28, [73, 1, 5, 58, 48], ⟨478, true, (25971/250000)⟩⟩, ⟨.polynomial 31, [61, 6, 11, 7, 1, 75, 53], ⟨168, true, (98189/1000000)⟩⟩, ⟨.polynomial 32, [59, 4, 38, 69, 22, 68, 47], ⟨679, true, (102391/1000000)⟩⟩, ⟨.polynomial 33, [65, 41, 22, 63, 72, 25, 7], ⟨234, true, (8021/62500)⟩⟩, ⟨.polynomial 41, [65, 75, 22, 12, 11, 59, 55], ⟨167, true, (52959/500000)⟩⟩, ⟨.polynomial 35, [70, 69, 2], ⟨279, true, (288391/1000000)⟩⟩]
def state24 : List Endpoint := [⟨279, true, (288391/1000000)⟩, ⟨167, true, (52959/500000)⟩, ⟨234, true, (8021/62500)⟩, ⟨679, true, (102391/1000000)⟩, ⟨168, true, (98189/1000000)⟩, ⟨478, true, (25971/250000)⟩, ⟨138, true, (115619/1000000)⟩, ⟨148, true, (289873/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 15, [64, 63, 1], ⟨146, true, (145959/500000)⟩⟩, ⟨.polynomial 36, [65, 6, 61], ⟨148, true, (72471/250000)⟩⟩, ⟨.polynomial 37, [65, 44, 5], ⟨469, true, (57853/200000)⟩⟩, ⟨.polynomial 16, [14, 62], ⟨248, true, (118471/1000000)⟩⟩, ⟨.polynomial 39, [16, 59], ⟨15, true, (17777/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [61, 71, 24, 86, 16, 73, 3], ⟨468, true, (11123/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [60, 70, 24, 85, 17, 4], ⟨478, true, (51943/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 11, 83, 26, 90, 16, 82], ⟨236, true, (25829/200000)⟩⟩]
def state25 : List Endpoint := [⟨236, true, (25829/200000)⟩, ⟨478, true, (51943/500000)⟩, ⟨468, true, (11123/62500)⟩, ⟨15, true, (17777/125000)⟩, ⟨248, true, (118471/1000000)⟩, ⟨469, true, (57853/200000)⟩, ⟨148, true, (72471/250000)⟩, ⟨146, true, (145959/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨236, true, (25829/200000)⟩, ⟨478, true, (51943/500000)⟩, ⟨468, true, (11123/62500)⟩, ⟨15, true, (17777/125000)⟩, ⟨248, true, (118471/1000000)⟩, ⟨469, true, (57853/200000)⟩, ⟨146, true, (145959/500000)⟩, ⟨279, true, (288391/1000000)⟩, ⟨167, true, (52959/500000)⟩, ⟨234, true, (8021/62500)⟩, ⟨138, true, (115619/1000000)⟩, ⟨259, true, (46541/125000)⟩, ⟨14, true, (93593/250000)⟩, ⟨378, true, (24321/250000)⟩, ⟨246, true, (29683/200000)⟩, ⟨479, true, (46937/500000)⟩, ⟨247, true, (163401/1000000)⟩, ⟨126, true, (98351/1000000)⟩, ⟨127, false, (579729/1000000)⟩, ⟨347, true, (26531/200000)⟩, ⟨148, false, (371449/500000)⟩, ⟨249, false, (847959/1000000)⟩, ⟨124, false, (43571/50000)⟩, ⟨245, false, (6860615907/10000000000)⟩, ⟨18, false, (585321/1000000)⟩, ⟨14, false, (585321/1000000)⟩, ⟨45, false, (15859591773/25000000000)⟩, ⟨13, false, (102411859407/200000000000)⟩, ⟨35, false, (174967/200000)⟩, ⟨34, false, (20635308749/25000000000)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3292180219/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (462556449/1000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 14, 16, 20, 23, 47, 50, 51, 52, 53, 54, 55, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [22, 6, 17, 14, 11, 36, 33], ⟨569, true, (46643/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [22, 6, 42, 15, 54, 13, 50], ⟨16, true, (123859/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [23, 17, 9, 18, 55, 14, 51], ⟨17, true, (94347/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [21, 11, 45, 20, 12, 43, 22], ⟨346, true, (45671/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [22, 12, 46, 21, 50, 14, 17], ⟨368, true, (19471/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [25, 36, 6, 40, 1, 42, 0], ⟨367, true, (26193/250000)⟩⟩, ⟨.polynomial 40, [58, 4, 43], ⟨13, true, (309859/1000000)⟩⟩, ⟨.polynomial 18, [57, 4, 42], ⟨14, true, (187347/500000)⟩⟩]
def state26 : List Endpoint := [⟨14, true, (187347/500000)⟩, ⟨13, true, (309859/1000000)⟩, ⟨367, true, (26193/250000)⟩, ⟨368, true, (19471/200000)⟩, ⟨346, true, (45671/250000)⟩, ⟨17, true, (94347/500000)⟩, ⟨16, true, (123859/1000000)⟩, ⟨569, true, (46643/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 19, [59, 55, 10], ⟨48, true, (5687/15625)⟩⟩, ⟨.polynomial 20, [33, 7, 56], ⟨168, false, (184231/500000)⟩⟩, ⟨.polynomial 21, [10, 27, 47], ⟨123, true, (20031/62500)⟩⟩, ⟨.polynomial 22, [55, 52, 10], ⟨259, true, (93143/250000)⟩⟩, ⟨.polynomial 23, [47, 13, 43], ⟨148, true, (144943/500000)⟩⟩, ⟨.polynomial 28, [63, 0, 4, 48, 38], ⟨478, true, (103889/1000000)⟩⟩, ⟨.polynomial 31, [51, 5, 9, 6, 24, 65, 43], ⟨168, true, (98229/1000000)⟩⟩, ⟨.polynomial 32, [49, 3, 30, 59, 20, 58, 38], ⟨679, true, (102441/1000000)⟩⟩]
def state27 : List Endpoint := [⟨679, true, (102441/1000000)⟩, ⟨168, true, (98229/1000000)⟩, ⟨478, true, (103889/1000000)⟩, ⟨148, true, (144943/500000)⟩, ⟨259, true, (93143/250000)⟩, ⟨123, true, (20031/62500)⟩, ⟨168, false, (184231/500000)⟩, ⟨48, true, (5687/15625)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 33, [55, 33, 20, 53, 62, 22, 6], ⟨234, true, (64203/500000)⟩⟩, ⟨.polynomial 41, [55, 65, 20, 11, 10, 49, 45], ⟨167, true, (6623/62500)⟩⟩, ⟨.polynomial 35, [60, 59, 2], ⟨279, true, (288441/1000000)⟩⟩, ⟨.polynomial 15, [54, 53, 1], ⟨146, true, (4562/15625)⟩⟩, ⟨.polynomial 36, [55, 6, 51], ⟨148, true, (289889/1000000)⟩⟩, ⟨.polynomial 37, [55, 36, 5], ⟨469, true, (57863/200000)⟩⟩, ⟨.polynomial 16, [13, 52], ⟨248, true, (29619/250000)⟩⟩, ⟨.polynomial 39, [15, 49], ⟨15, true, (71169/500000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (71169/500000)⟩, ⟨248, true, (29619/250000)⟩, ⟨469, true, (57863/200000)⟩, ⟨148, true, (289889/1000000)⟩, ⟨146, true, (4562/15625)⟩, ⟨279, true, (288441/1000000)⟩, ⟨167, true, (6623/62500)⟩, ⟨234, true, (64203/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [51, 61, 22, 76, 15, 63, 3], ⟨468, true, (177971/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [49, 10, 72, 23, 79, 14, 71], ⟨236, true, (64573/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [48, 6, 43, 40, 14, 62, 59], ⟨569, true, (18667/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [48, 5, 68, 41, 80, 19, 76], ⟨16, true, (61947/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [49, 43, 9, 44, 81, 20, 77], ⟨17, true, (9441/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [47, 11, 71, 46, 12, 69, 48], ⟨346, true, (182731/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [50, 61, 16, 65, 0, 67, 25], ⟨367, true, (52389/500000)⟩⟩, ⟨.polynomial 40, [83, 3, 68], ⟨13, true, (154947/500000)⟩⟩]
def state29 : List Endpoint := [⟨13, true, (154947/500000)⟩, ⟨367, true, (52389/500000)⟩, ⟨346, true, (182731/1000000)⟩, ⟨17, true, (9441/50000)⟩, ⟨16, true, (61947/500000)⟩, ⟨569, true, (18667/100000)⟩, ⟨236, true, (64573/500000)⟩, ⟨468, true, (177971/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨13, true, (154947/500000)⟩, ⟨367, true, (52389/500000)⟩, ⟨17, true, (9441/50000)⟩, ⟨16, true, (61947/500000)⟩, ⟨569, true, (18667/100000)⟩, ⟨236, true, (64573/500000)⟩, ⟨468, true, (177971/1000000)⟩, ⟨15, true, (71169/500000)⟩, ⟨248, true, (29619/250000)⟩, ⟨469, true, (57863/200000)⟩, ⟨148, true, (289889/1000000)⟩, ⟨146, true, (4562/15625)⟩, ⟨478, true, (103889/1000000)⟩, ⟨368, true, (19471/200000)⟩, ⟨246, true, (29683/200000)⟩, ⟨479, true, (46937/500000)⟩, ⟨247, true, (163401/1000000)⟩, ⟨126, true, (98351/1000000)⟩, ⟨127, false, (579729/1000000)⟩, ⟨347, true, (26531/200000)⟩, ⟨148, false, (371449/500000)⟩, ⟨249, false, (847959/1000000)⟩, ⟨124, false, (43571/50000)⟩, ⟨245, false, (6860615907/10000000000)⟩, ⟨18, false, (585321/1000000)⟩, ⟨45, false, (15859591773/25000000000)⟩, ⟨13, false, (102411859407/200000000000)⟩, ⟨35, false, (174967/200000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (3292180219/6250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (462556449/1000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 18, 27, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 18, [47, 2, 32], ⟨14, true, (18741/50000)⟩⟩, ⟨.polynomial 19, [49, 45, 7], ⟨48, true, (363971/1000000)⟩⟩, ⟨.polynomial 20, [26, 5, 46], ⟨168, false, (368427/1000000)⟩⟩, ⟨.polynomial 21, [8, 20, 37], ⟨123, true, (320497/1000000)⟩⟩, ⟨.polynomial 22, [45, 42, 8], ⟨259, true, (37267/100000)⟩⟩, ⟨.polynomial 32, [36, 0, 20, 46, 14, 45, 28], ⟨679, true, (102461/1000000)⟩⟩, ⟨.polynomial 33, [42, 23, 14, 40, 49, 17, 3], ⟨234, true, (8027/62500)⟩⟩, ⟨.polynomial 41, [42, 52, 14, 8, 7, 36, 34], ⟨167, true, (105987/1000000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (105987/1000000)⟩, ⟨234, true, (8027/62500)⟩, ⟨679, true, (102461/1000000)⟩, ⟨259, true, (37267/100000)⟩, ⟨123, true, (320497/1000000)⟩, ⟨168, false, (368427/1000000)⟩, ⟨48, true, (363971/1000000)⟩, ⟨14, true, (18741/50000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 35, [47, 46, 2], ⟨279, true, (288461/1000000)⟩⟩, ⟨.polynomial 15, [41, 40, 1], ⟨146, true, (291987/1000000)⟩⟩, ⟨.polynomial 37, [41, 25, 4], ⟨469, true, (57867/200000)⟩⟩, ⟨.polynomial 39, [10, 36], ⟨15, true, (71193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [38, 46, 15, 61, 10, 48, 22], ⟨468, true, (44493/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [35, 3, 30, 27, 8, 46, 43], ⟨569, true, (186709/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [35, 3, 52, 28, 64, 13, 60], ⟨16, true, (30977/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [36, 30, 6, 31, 65, 14, 61], ⟨17, true, (18887/100000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (18887/100000)⟩, ⟨16, true, (30977/250000)⟩, ⟨569, true, (186709/1000000)⟩, ⟨468, true, (44493/250000)⟩, ⟨15, true, (71193/500000)⟩, ⟨469, true, (57867/200000)⟩, ⟨146, true, (291987/1000000)⟩, ⟨279, true, (288461/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [34, 8, 55, 33, 9, 53, 35], ⟨346, true, (45687/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,6, true⟩, [37, 45, 29, 49, 0, 51, 30], ⟨367, true, (5239/50000)⟩⟩, ⟨.polynomial 40, [67, 3, 52], ⟨13, true, (77477/250000)⟩⟩, ⟨.polynomial 18, [66, 3, 51], ⟨14, true, (37487/100000)⟩⟩, ⟨.polynomial 19, [68, 64, 7], ⟨48, true, (90993/250000)⟩⟩, ⟨.polynomial 22, [62, 59, 7], ⟨259, true, (372709/1000000)⟩⟩, ⟨.polynomial 32, [53, 0, 37, 63, 11, 62, 45], ⟨679, true, (102469/1000000)⟩⟩, ⟨.polynomial 41, [58, 68, 11, 5, 4, 52, 50], ⟨167, true, (21199/200000)⟩⟩]
def state32 : List Endpoint := [⟨167, true, (21199/200000)⟩, ⟨679, true, (102469/1000000)⟩, ⟨259, true, (372709/1000000)⟩, ⟨48, true, (90993/250000)⟩, ⟨14, true, (37487/100000)⟩, ⟨13, true, (77477/250000)⟩, ⟨367, true, (5239/50000)⟩, ⟨346, true, (45687/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨167, true, (21199/200000)⟩, ⟨679, true, (102469/1000000)⟩, ⟨259, true, (372709/1000000)⟩, ⟨48, true, (90993/250000)⟩, ⟨14, true, (37487/100000)⟩, ⟨123, true, (320497/1000000)⟩, ⟨246, true, (29683/200000)⟩, ⟨479, true, (46937/500000)⟩, ⟨247, true, (163401/1000000)⟩, ⟨126, true, (98351/1000000)⟩, ⟨249, false, (847959/1000000)⟩, ⟨124, false, (43571/50000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 20, 38, 39, 40, 41, 45, 46, 54, 55, 56, 57, 58, 60, 62, 63, 65, 66, 67, 68, 70, 71, 73, 74] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 35, [19, 18, 1], ⟨279, true, (288469/1000000)⟩⟩, ⟨.polynomial 15, [15, 14, 1], ⟨146, true, (58399/200000)⟩⟩, ⟨.polynomial 37, [15, 9, 3], ⟨469, true, (289343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [14, 1, 12, 9, 5, 18, 15], ⟨569, true, (46681/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [14, 1, 22, 10, 31, 8, 28], ⟨16, true, (61957/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [15, 12, 4, 13, 32, 9, 29], ⟨17, true, (188889/1000000)⟩⟩, ⟨.polynomial 40, [32, 1, 22], ⟨13, true, (154957/500000)⟩⟩, ⟨.polynomial 18, [32, 1, 21], ⟨14, true, (374889/1000000)⟩⟩]
def state33 : List Endpoint := [⟨14, true, (374889/1000000)⟩, ⟨13, true, (154957/500000)⟩, ⟨17, true, (188889/1000000)⟩, ⟨16, true, (61957/500000)⟩, ⟨569, true, (46681/250000)⟩, ⟨469, true, (289343/1000000)⟩, ⟨146, true, (58399/200000)⟩, ⟨279, true, (288469/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 22, [28, 26, 4], ⟨259, true, (93181/250000)⟩⟩]
def state34 : List Endpoint := [⟨259, true, (93181/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-154957/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-90993/250000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-374889/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-320497/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-93181/250000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor25 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor26 : Polynomial := [(1,[6]), (-1,[1])]
def factor27 : Polynomial := [(-1,[7]), (1,[0])]
def factor28 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] false
end CoordinateRelation30
def factor30 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[11]), (1,[3, 10]), (-1,[0, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (154957/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((154957/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (90993/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((90993/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (374889/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((374889/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (320497/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((320497/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (93181/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((93181/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,8,4,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((327299/1000000),(494061/1000000)), ((168827/1000000),(111847/250000)), ((145217/250000),(873693/1000000)), ((247471/500000),(868109/1000000)), ((276497/500000),(873693/1000000)), ((34607/50000),(868109/1000000)), ((26157/100000),(111847/250000)), ((327299/1000000),(494061/1000000)), ((232313/500000),(220/251)), ((106071/200000),(775853/1000000)), ((93507/125000),1), ((26373/200000),(248873/500000)), ((168827/1000000),(446239/1000000)), ((857927/1000000),1)]

def box0 : Box := [((286099/1000000),(496531/1000000)), ((158887/1000000),(507631/1000000)), ((35323/62500),(174967/200000)), ((122063/250000),(43571/50000)), ((13027/25000),(174967/200000)), ((165247/250000),(43571/50000)), ((4891/20000),(507631/1000000)), ((286099/1000000),(125961/250000)), ((223803/500000),(220/251)), ((97831/200000),(195043/250000)), ((727941/1000000),1), ((129897/1000000),(63431/125000)), ((158887/1000000),(101191/200000)), ((799691/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(158887/1000000)⟩, ⟨1,5,true,(640353/1000000)⟩, ⟨2,3,true,(122063/250000)⟩, ⟨2,11,false,(63431/125000)⟩, ⟨3,0,false,(496531/1000000)⟩, ⟨3,5,true,(165247/250000)⟩, ⟨4,12,true,(158887/1000000)⟩, ⟨5,11,true,(129897/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((286099/1000000),(496531/1000000)), ((158887/1000000),(63381/125000)), ((35323/62500),(874583/1000000)), ((122063/250000),(43571/50000)), ((531611/1000000),(174967/200000)), ((165247/250000),(870103/1000000)), ((4891/20000),(7502/15625)), ((286099/1000000),(125961/250000)), ((223803/500000),(220/251)), ((97831/200000),(195043/250000)), ((736707/1000000),1), ((129897/1000000),(63431/125000)), ((158887/1000000),(460193/1000000)), ((12951/15625),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(63381/125000)⟩, ⟨7,12,false,(460193/1000000)⟩, ⟨8,4,true,(531611/1000000)⟩, ⟨9,2,false,(874583/1000000)⟩, ⟨9,10,true,(736707/1000000)⟩, ⟨10,5,false,(870103/1000000)⟩, ⟨10,13,true,(12951/15625)⟩, ⟨11,6,false,(7502/15625)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((286099/1000000),(496531/1000000)), ((158887/1000000),(63381/125000)), ((35323/62500),(54647/62500)), ((122063/250000),(870103/1000000)), ((531611/1000000),(54647/62500)), ((165247/250000),(870103/1000000)), ((251887/1000000),(7502/15625)), ((152051/500000),(125961/250000)), ((223803/500000),(220/251)), ((97831/200000),(389129/500000)), ((736707/1000000),1), ((129943/1000000),(63431/125000)), ((158887/1000000),(460193/1000000)), ((12951/15625),1)]
def cutGroup2 : List Cut := [⟨12,9,false,(389129/500000)⟩, ⟨13,7,true,(152051/500000)⟩, ⟨14,6,true,(251887/1000000)⟩, ⟨15,3,false,(870103/1000000)⟩, ⟨16,4,false,(874583/1000000)⟩, ⟨17,11,true,(129943/1000000)⟩, ⟨18,2,false,(54647/62500)⟩, ⟨19,4,false,(54647/62500)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((152051/500000),(496531/1000000)), ((159269/1000000),(7502/15625)), ((35323/62500),(54647/62500)), ((122063/250000),(174003/200000)), ((531611/1000000),(54647/62500)), ((165247/250000),(174003/200000)), ((251887/1000000),(7502/15625)), ((152051/500000),(125961/250000)), ((454943/1000000),(220/251)), ((253579/500000),(389129/500000)), ((736707/1000000),1), ((129943/1000000),(63431/125000)), ((159269/1000000),(460193/1000000)), ((12951/15625),1)]
def cutGroup3 : List Cut := [⟨20,3,false,(174003/200000)⟩, ⟨21,5,false,(174003/200000)⟩, ⟨22,12,true,(159269/1000000)⟩, ⟨23,1,true,(159269/1000000)⟩, ⟨24,8,true,(454943/1000000)⟩, ⟨25,9,true,(253579/500000)⟩, ⟨26,1,false,(7502/15625)⟩, ⟨27,0,true,(152051/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((152051/500000),(247563/500000)), ((10271/62500),(7502/15625)), ((571753/1000000),(54647/62500)), ((24649/50000),(174003/200000)), ((534561/1000000),(54647/62500)), ((678991/1000000),(174003/200000)), ((251887/1000000),(7502/15625)), ((152051/500000),(496531/1000000)), ((454943/1000000),(220/251)), ((253579/500000),(389129/500000)), ((736707/1000000),1), ((129943/1000000),(506043/1000000)), ((159269/1000000),(460193/1000000)), ((12951/15625),1)]
def cutGroup4 : List Cut := [⟨27,7,false,(496531/1000000)⟩, ⟨28,4,true,(534561/1000000)⟩, ⟨29,2,true,(571753/1000000)⟩, ⟨0,1,true,(10271/62500)⟩, ⟨2,3,true,(24649/50000)⟩, ⟨2,11,false,(506043/1000000)⟩, ⟨3,0,false,(247563/500000)⟩, ⟨3,5,true,(678991/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((152051/500000),(247563/500000)), ((10271/62500),(7502/15625)), ((571753/1000000),(10927/12500)), ((24649/50000),(174003/200000)), ((26853/50000),(54647/62500)), ((678991/1000000),(434509/500000)), ((251887/1000000),(7502/15625)), ((152051/500000),(496531/1000000)), ((454943/1000000),(220/251)), ((253579/500000),(389129/500000)), ((9289/12500),1), ((65491/500000),(506043/1000000)), ((10271/62500),(451699/1000000)), ((845689/1000000),1)]
def cutGroup5 : List Cut := [⟨4,12,true,(10271/62500)⟩, ⟨5,11,true,(65491/500000)⟩, ⟨7,12,false,(451699/1000000)⟩, ⟨8,4,true,(26853/50000)⟩, ⟨9,2,false,(10927/12500)⟩, ⟨9,10,true,(9289/12500)⟩, ⟨10,5,false,(434509/500000)⟩, ⟨10,13,true,(845689/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((152051/500000),(247563/500000)), ((10271/62500),(7502/15625)), ((571753/1000000),(13656/15625)), ((24649/50000),(434509/500000)), ((26853/50000),(10927/12500)), ((678991/1000000),(434509/500000)), ((32167/125000),(230621/500000)), ((317251/1000000),(496531/1000000)), ((454943/1000000),(220/251)), ((253579/500000),(194223/250000)), ((9289/12500),1), ((65509/500000),(506043/1000000)), ((10271/62500),(451699/1000000)), ((845689/1000000),1)]
def cutGroup6 : List Cut := [⟨11,6,false,(230621/500000)⟩, ⟨12,9,false,(194223/250000)⟩, ⟨13,7,true,(317251/1000000)⟩, ⟨14,6,true,(32167/125000)⟩, ⟨15,3,false,(434509/500000)⟩, ⟨16,4,false,(10927/12500)⟩, ⟨17,11,true,(65509/500000)⟩, ⟨18,2,false,(13656/15625)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((152051/500000),(247563/500000)), ((82323/500000),(230621/500000)), ((571753/1000000),(13656/15625)), ((24649/50000),(17379/20000)), ((26853/50000),(13656/15625)), ((678991/1000000),(17379/20000)), ((32167/125000),(230621/500000)), ((317251/1000000),(496531/1000000)), ((57549/125000),(220/251)), ((520307/1000000),(194223/250000)), ((9289/12500),1), ((65509/500000),(506043/1000000)), ((82323/500000),(451699/1000000)), ((845689/1000000),1)]
def cutGroup7 : List Cut := [⟨19,4,false,(13656/15625)⟩, ⟨20,3,false,(17379/20000)⟩, ⟨21,5,false,(17379/20000)⟩, ⟨22,12,true,(82323/500000)⟩, ⟨23,1,true,(82323/500000)⟩, ⟨24,8,true,(57549/125000)⟩, ⟨25,9,true,(520307/1000000)⟩, ⟨26,1,false,(230621/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((317251/1000000),(494061/1000000)), ((16857/100000),(230621/500000)), ((576827/1000000),(13656/15625)), ((247471/500000),(17379/20000)), ((68107/125000),(13656/15625)), ((678991/1000000),(17379/20000)), ((32167/125000),(230621/500000)), ((317251/1000000),(247563/500000)), ((57549/125000),(220/251)), ((520307/1000000),(194223/250000)), ((9289/12500),1), ((65509/500000),(252489/500000)), ((82323/500000),(451699/1000000)), ((845689/1000000),1)]
def cutGroup8 : List Cut := [⟨27,0,true,(317251/1000000)⟩, ⟨27,7,false,(247563/500000)⟩, ⟨28,4,true,(68107/125000)⟩, ⟨29,2,true,(576827/1000000)⟩, ⟨0,1,true,(16857/100000)⟩, ⟨2,3,true,(247471/500000)⟩, ⟨2,11,false,(252489/500000)⟩, ⟨3,0,false,(494061/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((317251/1000000),(494061/1000000)), ((16857/100000),(230621/500000)), ((576827/1000000),(873833/1000000)), ((247471/500000),(17379/20000)), ((68107/125000),(13656/15625)), ((34607/50000),(868163/1000000)), ((32167/125000),(230621/500000)), ((317251/1000000),(247563/500000)), ((57549/125000),(220/251)), ((520307/1000000),(194223/250000)), ((93507/125000),1), ((131837/1000000),(252489/500000)), ((16857/100000),(446239/1000000)), ((857927/1000000),1)]
def cutGroup9 : List Cut := [⟨3,5,true,(34607/50000)⟩, ⟨4,12,true,(16857/100000)⟩, ⟨5,11,true,(131837/1000000)⟩, ⟨7,12,false,(446239/1000000)⟩, ⟨9,2,false,(873833/1000000)⟩, ⟨9,10,true,(93507/125000)⟩, ⟨10,5,false,(868163/1000000)⟩, ⟨10,13,true,(857927/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((317251/1000000),(494061/1000000)), ((16857/100000),(230621/500000)), ((576827/1000000),(873693/1000000)), ((247471/500000),(868163/1000000)), ((68107/125000),(873833/1000000)), ((34607/50000),(868163/1000000)), ((26157/100000),(111847/250000)), ((327299/1000000),(247563/500000)), ((57549/125000),(220/251)), ((520307/1000000),(775853/1000000)), ((93507/125000),1), ((26373/200000),(252489/500000)), ((16857/100000),(446239/1000000)), ((857927/1000000),1)]
def cutGroup10 : List Cut := [⟨11,6,false,(111847/250000)⟩, ⟨12,9,false,(775853/1000000)⟩, ⟨13,7,true,(327299/1000000)⟩, ⟨14,6,true,(26157/100000)⟩, ⟨15,3,false,(868163/1000000)⟩, ⟨16,4,false,(873833/1000000)⟩, ⟨17,11,true,(26373/200000)⟩, ⟨18,2,false,(873693/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((317251/1000000),(494061/1000000)), ((168827/1000000),(111847/250000)), ((576827/1000000),(873693/1000000)), ((247471/500000),(868109/1000000)), ((68107/125000),(873693/1000000)), ((34607/50000),(868109/1000000)), ((26157/100000),(111847/250000)), ((327299/1000000),(247563/500000)), ((232313/500000),(220/251)), ((106071/200000),(775853/1000000)), ((93507/125000),1), ((26373/200000),(252489/500000)), ((168827/1000000),(446239/1000000)), ((857927/1000000),1)]
def cutGroup11 : List Cut := [⟨19,4,false,(873693/1000000)⟩, ⟨20,3,false,(868109/1000000)⟩, ⟨21,5,false,(868109/1000000)⟩, ⟨22,12,true,(168827/1000000)⟩, ⟨23,1,true,(168827/1000000)⟩, ⟨24,8,true,(232313/500000)⟩, ⟨25,9,true,(106071/200000)⟩, ⟨26,1,false,(111847/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨27,0,true,(327299/1000000)⟩, ⟨27,7,false,(494061/1000000)⟩, ⟨28,4,true,(276497/500000)⟩, ⟨29,2,true,(145217/250000)⟩, ⟨30,11,false,(248873/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state34, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  exact coordinate_bounds p hbox hs hstate34


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmmp
