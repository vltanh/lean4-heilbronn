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

/-! The scalar contradiction of the AB/EF route rpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rpmpmm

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (8,0,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 2, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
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
  have hf18 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 0) (W 2) := ⟨Bracket.read_sound (b := (8,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (2,8,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abr_small
      rw [← sarea_cycle (V 3) (V 0) (V 1)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,0,7) false
    exact h
  let tb19 := (Bracket.fact (8,0,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abs_small
      rw [sarea_cycle (V 0) (V 1) (V 6)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb20 := (Bracket.fact (2,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨2,0,3,4,6⟩
def clause : Clause := [[(-1,[23, 246]), (1,[24, 236]), (-1,[26, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(1,[246, 169]), (-1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,2,3,6,7⟩
def clause : Clause := [[(1,[23, 67]), (-1,[26, 37]), (-1,[27, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,5,1,9⟩
def clause : Clause := [[(-1,[245, 149]), (-1,[124, 459]), (1,[249, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (0,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (1,[249, 57]), (-1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(-1,[147, 679]), (-1,[467, 179]), (1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(-1,[234]), (1,[248]), (1,[238]), (-1,[348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (2,4,5,8)
def clause : Clause := [[(-1,[245]), (1,[258]), (-1,[248]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C35.terms (by simpa [C35.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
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
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 55, 50], ⟨236, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [9, 36, 22], ⟨247, false, (63/125)⟩⟩, ⟨.polynomial 2, [5, 36, 32], ⟨169, false, (194791/500000)⟩⟩, ⟨.polynomial 3, [61, 52, 59, 55, 16], ⟨13, true, (9167/62500)⟩⟩, ⟨.polynomial 4, [62, 52, 58, 56, 17], ⟨37, true, (8699/62500)⟩⟩, ⟨.polynomial 5, [63, 52, 58, 57, 18], ⟨39, true, (26799/125000)⟩⟩, ⟨.polynomial 6, [63, 56, 61, 57, 20], ⟨56, true, (75469/500000)⟩⟩, ⟨.polynomial 7, [65, 47, 63, 50, 16], ⟨24, true, (153241/500000)⟩⟩]
def state0 : List Endpoint := [⟨24, true, (153241/500000)⟩, ⟨56, true, (75469/500000)⟩, ⟨39, true, (26799/125000)⟩, ⟨37, true, (8699/62500)⟩, ⟨13, true, (9167/62500)⟩, ⟨169, false, (194791/500000)⟩, ⟨247, false, (63/125)⟩, ⟨236, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [66, 48, 64, 51, 21], ⟨123, true, (9161/31250)⟩⟩, ⟨.polynomial 8, [0, 48, 50, 49, 13], ⟨234, true, (109379/1000000)⟩⟩, ⟨.polynomial 9, [50, 40, 48, 44, 13], ⟨246, true, (157213/1000000)⟩⟩, ⟨.polynomial 10, [3, 30, 59, 51, 21], ⟨247, true, (123567/1000000)⟩⟩, ⟨.polynomial 11, [52, 28, 44, 34, 17], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 12, [67, 32, 61, 46, 11], ⟨17, true, (25741/250000)⟩⟩, ⟨.polynomial 13, [51, 64, 48, 65, 50, 10, 28], ⟨156, true, (182411/1000000)⟩⟩, ⟨.polynomial 14, [49, 10, 46, 11, 48, 65, 29], ⟨167, true, (60603/500000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (60603/500000)⟩, ⟨156, true, (182411/1000000)⟩, ⟨17, true, (25741/250000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨247, true, (123567/1000000)⟩, ⟨246, true, (157213/1000000)⟩, ⟨234, true, (109379/1000000)⟩, ⟨123, true, (9161/31250)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [50, 10, 46, 12, 48, 66, 30], ⟨169, true, (2146/15625)⟩⟩, ⟨.polynomial 16, [7, 62, 45, 72, 57, 67, 26], ⟨46, true, (17301/100000)⟩⟩, ⟨.polynomial 17, [8, 4, 46, 72, 9, 66, 25], ⟨37, true, (179051/1000000)⟩⟩, ⟨.polynomial 18, [9, 63, 47, 72, 10, 66, 26], ⟨39, true, (240017/1000000)⟩⟩, ⟨.polynomial 19, [69, 55, 39, 77, 68, 57, 28], ⟨17, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [3, 53, 39, 77, 68, 55, 28], ⟨69, true, (114277/1000000)⟩⟩, ⟨.polynomial 21, [56, 47, 5, 12, 52, 50, 25], ⟨346, true, (61303/500000)⟩⟩, ⟨.polynomial 22, [63, 73, 72, 65, 79, 0, 36], ⟨136, true, (36917/250000)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (36917/250000)⟩, ⟨346, true, (61303/500000)⟩, ⟨69, true, (114277/1000000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨39, true, (240017/1000000)⟩, ⟨37, true, (179051/1000000)⟩, ⟨46, true, (17301/100000)⟩, ⟨169, true, (2146/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [78, 11, 53, 73, 77, 43, 31], ⟨79, true, (96751/1000000)⟩⟩, ⟨.polynomial 24, [80, 7, 14], ⟨24, true, (423223/1000000)⟩⟩, ⟨.polynomial 25, [81, 19, 62], ⟨25, true, (168469/500000)⟩⟩, ⟨.polynomial 26, [82, 5, 57], ⟨29, true, (300277/1000000)⟩⟩, ⟨.polynomial 27, [76, 7, 47], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 28, [77, 4, 46], ⟨49, true, (282751/1000000)⟩⟩, ⟨.polynomial 29, [18, 59, 47], ⟨249, true, (309567/1000000)⟩⟩, ⟨.polynomial 30, [67, 65, 16], ⟨125, true, (368411/1000000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (368411/1000000)⟩, ⟨249, true, (309567/1000000)⟩, ⟨49, true, (282751/1000000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨29, true, (300277/1000000)⟩, ⟨25, true, (168469/500000)⟩, ⟨24, true, (423223/1000000)⟩, ⟨79, true, (96751/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [66, 63, 16], ⟨127, true, (153603/500000)⟩⟩, ⟨.polynomial 32, [67, 63, 16], ⟨129, true, (20209/62500)⟩⟩, ⟨.polynomial 33, [5, 45], ⟨15, true, (97267/1000000)⟩⟩, ⟨.polynomial 34, [2, 38], ⟨279, true, (134359/1000000)⟩⟩, ⟨.polynomial 35, [94], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 36, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 37, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 38, [], ⟨19, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (134359/1000000)⟩, ⟨15, true, (97267/1000000)⟩, ⟨129, true, (20209/62500)⟩, ⟨127, true, (153603/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [55, 83, 91, 96, 14, 92], ⟨56, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,9, true⟩, [56, 84, 92, 97, 14, 22], ⟨69, true, (23187/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [57, 85, 93, 98, 56, 6], ⟨246, false, (334013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [58, 86, 94, 99, 15, 84, 72], ⟨146, true, (102641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [59, 87, 95, 100, 93, 33, 72], ⟨467, true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [60, 88, 96, 101, 11, 14, 70], ⟨156, true, (14103/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [61, 89, 97, 102, 26, 14, 70], ⟨167, true, (28643/200000)⟩⟩]
def state5 : List Endpoint := [⟨167, true, (28643/200000)⟩, ⟨156, true, (14103/62500)⟩, ⟨467, true, (99559/1000000)⟩, ⟨146, true, (102641/250000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨69, true, (23187/200000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨12, false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨167, true, (28643/200000)⟩, ⟨156, true, (14103/62500)⟩, ⟨467, true, (99559/1000000)⟩, ⟨146, true, (102641/250000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨69, true, (23187/200000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (134359/1000000)⟩, ⟨129, true, (20209/62500)⟩, ⟨127, true, (153603/500000)⟩, ⟨249, true, (309567/1000000)⟩, ⟨49, true, (282751/1000000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨29, true, (300277/1000000)⟩, ⟨24, true, (423223/1000000)⟩, ⟨136, true, (36917/250000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨37, true, (179051/1000000)⟩, ⟨46, true, (17301/100000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨246, true, (157213/1000000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20, 22, 24, 27, 29, 30, 35, 37, 45, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78, 79, 82, 83, 84, 88, 89, 92, 93, 94, 96, 98, 99, 103, 104, 106] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [40, 25, 23, 68, 70, 11], ⟨236, true, (101173/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 0,1, false⟩, [40, 56, 6, 69, 8, 9], ⟨16, false, (3262/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [39, 48, 23, 67, 21, 62], ⟨247, true, (27597/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [38, 51, 61, 0, 21, 19, 67], ⟨79, true, (9157/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [39, 52, 62, 1, 59, 49, 46], ⟨679, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [39, 8, 62, 30, 18, 29], ⟨169, true, (81987/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [40, 52, 20, 3, 17, 60], ⟨347, true, (48209/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 0,4, false⟩, [38, 1, 62, 64, 47, 24, 23], ⟨46, false, (18653/50000)⟩⟩]
def state6 : List Endpoint := [⟨46, false, (18653/50000)⟩, ⟨347, true, (48209/500000)⟩, ⟨169, true, (81987/500000)⟩, ⟨679, true, (118069/1000000)⟩, ⟨79, true, (9157/62500)⟩, ⟨247, true, (27597/200000)⟩, ⟨16, false, (3262/15625)⟩, ⟨236, true, (101173/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [39, 2, 63, 65, 68, 23], ⟨246, true, (162151/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [40, 3, 64, 66, 20, 63, 61], ⟨346, true, (121873/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [41, 4, 65, 67, 44, 34], ⟨146, false, (143549/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [42, 5, 66, 68, 44, 39], ⟨469, false, (343127/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [42, 58, 62, 5, 78, 35, 75], ⟨67, true, (101489/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [2, 13, 15, 59, 73, 4], ⟨247, true, (73297/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 14, 16, 60, 68, 4], ⟨347, true, (113067/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [3, 10, 59, 17, 32, 78, 77], ⟨17, true, (128409/1000000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (128409/1000000)⟩, ⟨347, true, (113067/1000000)⟩, ⟨247, true, (73297/500000)⟩, ⟨67, true, (101489/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨146, false, (143549/250000)⟩, ⟨346, true, (121873/500000)⟩, ⟨246, true, (162151/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [5, 14], ⟨14, false, (330647/500000)⟩⟩, ⟨.polynomial 41, [77, 48], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 0, [86, 84, 17], ⟨23, true, (287173/1000000)⟩⟩, ⟨.polynomial 42, [87, 42, 10], ⟨24, true, (428161/1000000)⟩⟩, ⟨.polynomial 43, [88, 26, 79], ⟨25, true, (349371/1000000)⟩⟩, ⟨.polynomial 44, [89, 8, 77], ⟨27, true, (287489/1000000)⟩⟩, ⟨.polynomial 45, [87, 6, 68], ⟨14, true, (314409/1000000)⟩⟩, ⟨.polynomial 46, [88, 19, 67], ⟨49, true, (10391/31250)⟩⟩]
def state8 : List Endpoint := [⟨49, true, (10391/31250)⟩, ⟨14, true, (314409/1000000)⟩, ⟨27, true, (287489/1000000)⟩, ⟨25, true, (349371/1000000)⟩, ⟨24, true, (428161/1000000)⟩, ⟨23, true, (287173/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨14, false, (330647/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [23, 81, 44], ⟨123, true, (341841/1000000)⟩⟩, ⟨.polynomial 1, [11, 83, 73], ⟨245, true, (166297/500000)⟩⟩, ⟨.polynomial 48, [85, 83, 27], ⟨125, true, (6432/15625)⟩⟩, ⟨.polynomial 49, [84, 83, 27], ⟨127, true, (65843/200000)⟩⟩, ⟨.polynomial 2, [85, 83, 22], ⟨129, true, (174987/500000)⟩⟩, ⟨.polynomial 50, [31, 73, 24], ⟨469, true, (77657/250000)⟩⟩, ⟨.polynomial 6, [9, 96, 98, 97, 71], ⟨56, true, (166039/1000000)⟩⟩, ⟨.polynomial 51, [12, 22, 99, 42, 71], ⟨236, true, (10509/100000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (10509/100000)⟩, ⟨56, true, (166039/1000000)⟩, ⟨469, true, (77657/250000)⟩, ⟨129, true, (174987/500000)⟩, ⟨127, true, (65843/200000)⟩, ⟨125, true, (6432/15625)⟩, ⟨245, true, (166297/500000)⟩, ⟨123, true, (341841/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨236, true, (10509/100000)⟩, ⟨56, true, (166039/1000000)⟩, ⟨469, true, (77657/250000)⟩, ⟨129, true, (174987/500000)⟩, ⟨127, true, (65843/200000)⟩, ⟨125, true, (6432/15625)⟩, ⟨245, true, (166297/500000)⟩, ⟨123, true, (341841/1000000)⟩, ⟨49, true, (10391/31250)⟩, ⟨14, true, (314409/1000000)⟩, ⟨27, true, (287489/1000000)⟩, ⟨25, true, (349371/1000000)⟩, ⟨24, true, (428161/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨14, false, (330647/500000)⟩, ⟨17, true, (128409/1000000)⟩, ⟨347, true, (113067/1000000)⟩, ⟨146, false, (143549/250000)⟩, ⟨346, true, (121873/500000)⟩, ⟨46, false, (18653/50000)⟩, ⟨16, false, (3262/15625)⟩, ⟨146, true, (102641/250000)⟩, ⟨246, false, (334013/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (134359/1000000)⟩, ⟨37, true, (179051/1000000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 21, 22, 24, 30, 35, 36, 39, 41, 42, 43, 44, 54, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 70, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 9, [58, 53, 13, 55, 33], ⟨246, true, (174253/1000000)⟩⟩, ⟨.polynomial 10, [13, 45, 63, 59, 15], ⟨247, true, (157813/1000000)⟩⟩, ⟨.polynomial 52, [8, 44, 7, 47, 34], ⟨259, true, (120251/1000000)⟩⟩, ⟨.polynomial 53, [69, 55, 12, 10, 39], ⟨13, true, (33531/200000)⟩⟩, ⟨.polynomial 11, [62, 46, 7, 51, 38], ⟨149, true, (25679/200000)⟩⟩, ⟨.polynomial 54, [60, 7, 58, 26, 27], ⟨169, true, (200803/1000000)⟩⟩, ⟨.polynomial 14, [61, 34, 60, 2, 10, 69, 47], ⟨167, true, (72519/500000)⟩⟩, ⟨.polynomial 16, [33, 67, 59, 72, 65, 70, 26], ⟨123, true, (348361/1000000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (348361/1000000)⟩, ⟨167, true, (72519/500000)⟩, ⟨169, true, (200803/1000000)⟩, ⟨149, true, (25679/200000)⟩, ⟨13, true, (33531/200000)⟩, ⟨259, true, (120251/1000000)⟩, ⟨247, true, (157813/1000000)⟩, ⟨246, true, (174253/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [34, 68, 60, 73, 66, 71, 46], ⟨46, true, (12307/62500)⟩⟩, ⟨.polynomial 17, [35, 24, 61, 19, 1, 71, 45], ⟨37, true, (43409/200000)⟩⟩, ⟨.polynomial 19, [19, 66, 54, 21, 72, 15, 47], ⟨17, true, (36237/250000)⟩⟩, ⟨.polynomial 20, [2, 14, 13, 77, 19, 66, 47], ⟨69, true, (9179/62500)⟩⟩, ⟨.polynomial 22, [70, 75, 21, 12, 78, 30, 52], ⟨136, true, (174277/1000000)⟩⟩, ⟨.polynomial 55, [78, 76, 13], ⟨23, true, (29109/100000)⟩⟩, ⟨.polynomial 24, [79, 5, 13], ⟨24, true, (92833/200000)⟩⟩, ⟨.polynomial 25, [80, 16, 72], ⟨25, true, (352039/1000000)⟩⟩]
def state11 : List Endpoint := [⟨25, true, (352039/1000000)⟩, ⟨24, true, (92833/200000)⟩, ⟨23, true, (29109/100000)⟩, ⟨136, true, (174277/1000000)⟩, ⟨69, true, (9179/62500)⟩, ⟨17, true, (36237/250000)⟩, ⟨37, true, (43409/200000)⟩, ⟨46, true, (12307/62500)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 26, [81, 4, 69], ⟨29, true, (5201/15625)⟩⟩, ⟨.polynomial 56, [8, 37, 34], ⟨14, false, (146513/250000)⟩⟩, ⟨.polynomial 27, [80, 7, 62], ⟨14, true, (82737/250000)⟩⟩, ⟨.polynomial 29, [17, 46, 62], ⟨249, true, (96293/250000)⟩⟩, ⟨.polynomial 31, [75, 74, 13], ⟨127, true, (165519/500000)⟩⟩, ⟨.polynomial 32, [76, 74, 15], ⟨129, true, (386803/1000000)⟩⟩, ⟨.polynomial 33, [3, 61], ⟨15, true, (107727/1000000)⟩⟩, ⟨.polynomial 34, [2, 56], ⟨279, true, (72391/500000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (72391/500000)⟩, ⟨15, true, (107727/1000000)⟩, ⟨129, true, (386803/1000000)⟩, ⟨127, true, (165519/500000)⟩, ⟨249, true, (96293/250000)⟩, ⟨14, true, (82737/250000)⟩, ⟨14, false, (146513/250000)⟩, ⟨29, true, (5201/15625)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 35, [10], ⟨234, true, (29109/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [66, 25, 88, 90, 9, 89], ⟨56, true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [67, 26, 89, 91, 36, 16], ⟨67, true, (54131/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [68, 27, 90, 92, 67, 2], ⟨246, false, (331419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [69, 28, 91, 93, 9, 86, 80], ⟨146, true, (107227/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [70, 29, 92, 94, 91, 27, 45], ⟨467, true, (111213/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [71, 30, 93, 95, 7, 35, 79], ⟨156, true, (240897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [72, 31, 94, 96, 20, 10, 79], ⟨167, true, (78337/500000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (78337/500000)⟩, ⟨156, true, (240897/1000000)⟩, ⟨467, true, (111213/1000000)⟩, ⟨146, true, (107227/250000)⟩, ⟨246, false, (331419/1000000)⟩, ⟨67, true, (54131/500000)⟩, ⟨56, true, (166611/1000000)⟩, ⟨234, true, (29109/100000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨167, true, (78337/500000)⟩, ⟨156, true, (240897/1000000)⟩, ⟨467, true, (111213/1000000)⟩, ⟨146, true, (107227/250000)⟩, ⟨246, false, (331419/1000000)⟩, ⟨67, true, (54131/500000)⟩, ⟨56, true, (166611/1000000)⟩, ⟨234, true, (29109/100000)⟩, ⟨279, true, (72391/500000)⟩, ⟨129, true, (386803/1000000)⟩, ⟨249, true, (96293/250000)⟩, ⟨14, true, (82737/250000)⟩, ⟨14, false, (146513/250000)⟩, ⟨29, true, (5201/15625)⟩, ⟨24, true, (92833/200000)⟩, ⟨23, true, (29109/100000)⟩, ⟨136, true, (174277/1000000)⟩, ⟨17, true, (36237/250000)⟩, ⟨37, true, (43409/200000)⟩, ⟨46, true, (12307/62500)⟩, ⟨149, true, (25679/200000)⟩, ⟨259, true, (120251/1000000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨469, true, (77657/250000)⟩, ⟨49, true, (10391/31250)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23, 27, 29, 31, 34, 40, 52, 55, 56, 57, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [39, 22, 19, 63, 15, 7], ⟨236, true, (22549/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,9, false⟩, [40, 23, 20, 64, 60, 22, 45], ⟨569, true, (12597/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [14, 45, 19, 62, 41, 28], ⟨27, false, (510523/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [15, 46, 20, 63, 17, 59], ⟨247, true, (45947/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [40, 49, 58, 0, 17, 28, 63], ⟨79, true, (157611/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [41, 50, 59, 1, 56, 28, 3], ⟨679, true, (124403/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 9, 59, 28, 27, 50, 47], ⟨569, true, (21267/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, true⟩, [42, 10, 60, 29, 16, 27], ⟨169, true, (202903/1000000)⟩⟩]
def state14 : List Endpoint := [⟨169, true, (202903/1000000)⟩, ⟨569, true, (21267/200000)⟩, ⟨679, true, (124403/1000000)⟩, ⟨79, true, (157611/1000000)⟩, ⟨247, true, (45947/250000)⟩, ⟨27, false, (510523/1000000)⟩, ⟨569, true, (12597/125000)⟩, ⟨236, true, (22549/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [40, 0, 59, 61, 64, 18], ⟨246, true, (174367/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 1, 60, 62, 16, 59, 57], ⟨346, true, (127593/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [42, 2, 61, 63, 45, 30], ⟨146, false, (572509/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [0, 11, 13, 54, 61, 1], ⟨347, true, (61949/500000)⟩⟩, ⟨.polynomial 0, [75, 73, 11], ⟨23, true, (59749/200000)⟩⟩, ⟨.polynomial 42, [76, 32, 4], ⟨24, true, (464279/1000000)⟩⟩, ⟨.polynomial 43, [77, 20, 69], ⟨25, true, (352611/1000000)⟩⟩, ⟨.polynomial 44, [78, 20, 67], ⟨27, true, (147131/500000)⟩⟩]
def state15 : List Endpoint := [⟨27, true, (147131/500000)⟩, ⟨25, true, (352611/1000000)⟩, ⟨24, true, (464279/1000000)⟩, ⟨23, true, (59749/200000)⟩, ⟨347, true, (61949/500000)⟩, ⟨146, false, (572509/1000000)⟩, ⟨346, true, (127593/500000)⟩, ⟨246, true, (174367/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [76, 11, 58], ⟨49, true, (343611/1000000)⟩⟩, ⟨.polynomial 47, [16, 70, 33], ⟨123, true, (190011/500000)⟩⟩, ⟨.polynomial 1, [14, 72, 63], ⟨245, true, (92447/250000)⟩⟩, ⟨.polynomial 57, [10, 72, 22], ⟨124, true, (27851/40000)⟩⟩, ⟨.polynomial 58, [16, 28, 62], ⟨249, true, (42157/100000)⟩⟩, ⟨.polynomial 48, [76, 74, 22], ⟨125, true, (426897/1000000)⟩⟩, ⟨.polynomial 49, [75, 74, 22], ⟨127, true, (171337/500000)⟩⟩, ⟨.polynomial 2, [76, 74, 15], ⟨129, true, (388903/1000000)⟩⟩]
def state16 : List Endpoint := [⟨129, true, (388903/1000000)⟩, ⟨127, true, (171337/500000)⟩, ⟨125, true, (426897/1000000)⟩, ⟨249, true, (42157/100000)⟩, ⟨124, true, (27851/40000)⟩, ⟨245, true, (92447/250000)⟩, ⟨123, true, (190011/500000)⟩, ⟨49, true, (343611/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 50, [26, 66, 18], ⟨469, true, (41077/125000)⟩⟩, ⟨.polynomial 6, [10, 86, 88, 87, 65], ⟨56, true, (83367/500000)⟩⟩, ⟨.polynomial 59, [89, 44, 10, 87, 66], ⟨67, true, (21943/200000)⟩⟩, ⟨.polynomial 51, [14, 18, 90, 34, 66], ⟨236, true, (14341/125000)⟩⟩, ⟨.polynomial 10, [14, 71, 88, 8, 40], ⟨247, true, (184167/1000000)⟩⟩, ⟨.polynomial 60, [10, 49, 9, 73, 63], ⟨145, true, (128047/1000000)⟩⟩, ⟨.polynomial 53, [94, 80, 41, 12, 65], ⟨13, true, (94261/500000)⟩⟩, ⟨.polynomial 11, [11, 72, 7, 1, 64], ⟨149, true, (136479/1000000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (136479/1000000)⟩, ⟨13, true, (94261/500000)⟩, ⟨145, true, (128047/1000000)⟩, ⟨247, true, (184167/1000000)⟩, ⟨236, true, (14341/125000)⟩, ⟨67, true, (21943/200000)⟩, ⟨56, true, (83367/500000)⟩, ⟨469, true, (41077/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [85, 7, 83, 35, 61], ⟨246, true, (90417/500000)⟩⟩, ⟨.polynomial 54, [86, 8, 84, 36, 37], ⟨169, true, (212569/1000000)⟩⟩, ⟨.polynomial 61, [13, 75, 10, 78, 65], ⟨259, true, (16369/125000)⟩⟩, ⟨.polynomial 14, [88, 53, 87, 4, 12, 96, 75], ⟨167, true, (160557/1000000)⟩⟩, ⟨.polynomial 16, [43, 94, 86, 99, 16, 97, 73], ⟨46, true, (24867/125000)⟩⟩, ⟨.polynomial 17, [44, 54, 87, 21, 19, 97, 72], ⟨37, true, (57737/250000)⟩⟩, ⟨.polynomial 19, [49, 92, 81, 23, 98, 16, 74], ⟨17, true, (14967/100000)⟩⟩, ⟨.polynomial 20, [2, 15, 14, 103, 22, 92, 74], ⟨69, true, (79797/500000)⟩⟩]
def state18 : List Endpoint := [⟨69, true, (79797/500000)⟩, ⟨17, true, (14967/100000)⟩, ⟨37, true, (57737/250000)⟩, ⟨46, true, (24867/125000)⟩, ⟨167, true, (160557/1000000)⟩, ⟨259, true, (16369/125000)⟩, ⟨169, true, (212569/1000000)⟩, ⟨246, true, (90417/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨69, true, (79797/500000)⟩, ⟨17, true, (14967/100000)⟩, ⟨37, true, (57737/250000)⟩, ⟨46, true, (24867/125000)⟩, ⟨167, true, (160557/1000000)⟩, ⟨259, true, (16369/125000)⟩, ⟨169, true, (212569/1000000)⟩, ⟨246, true, (90417/500000)⟩, ⟨149, true, (136479/1000000)⟩, ⟨247, true, (184167/1000000)⟩, ⟨236, true, (14341/125000)⟩, ⟨67, true, (21943/200000)⟩, ⟨56, true, (83367/500000)⟩, ⟨469, true, (41077/125000)⟩, ⟨125, true, (426897/1000000)⟩, ⟨124, true, (27851/40000)⟩, ⟨347, true, (61949/500000)⟩, ⟨146, false, (572509/1000000)⟩, ⟨346, true, (127593/500000)⟩, ⟨569, true, (21267/200000)⟩, ⟨27, false, (510523/1000000)⟩, ⟨146, true, (107227/250000)⟩, ⟨279, true, (72391/500000)⟩, ⟨14, true, (82737/250000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 18, 20, 28, 29, 30, 33, 37, 43, 48, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 22, [15, 59, 23, 10, 62, 18, 38], ⟨136, true, (183267/1000000)⟩⟩, ⟨.polynomial 55, [62, 60, 11], ⟨23, true, (37591/125000)⟩⟩, ⟨.polynomial 24, [63, 5, 9], ⟨24, true, (47277/100000)⟩⟩, ⟨.polynomial 25, [64, 15, 57], ⟨25, true, (176367/500000)⟩⟩, ⟨.polynomial 62, [65, 15, 55], ⟨27, true, (59143/200000)⟩⟩, ⟨.polynomial 26, [66, 5, 55], ⟨29, true, (172797/500000)⟩⟩, ⟨.polynomial 56, [9, 30, 23], ⟨14, false, (582341/1000000)⟩⟩, ⟨.polynomial 27, [65, 8, 49], ⟨14, true, (33567/100000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (33567/100000)⟩, ⟨14, false, (582341/1000000)⟩, ⟨29, true, (172797/500000)⟩, ⟨27, true, (59143/200000)⟩, ⟨25, true, (176367/500000)⟩, ⟨24, true, (47277/100000)⟩, ⟨23, true, (37591/125000)⟩, ⟨136, true, (183267/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 63, [15, 60, 29], ⟨124, true, (351371/500000)⟩⟩, ⟨.polynomial 29, [18, 31, 50], ⟨249, true, (421949/1000000)⟩⟩, ⟨.polynomial 31, [62, 61, 14], ⟨127, true, (346557/1000000)⟩⟩, ⟨.polynomial 32, [63, 61, 17], ⟨129, true, (398569/1000000)⟩⟩, ⟨.polynomial 64, [6, 32], ⟨79, true, (173127/1000000)⟩⟩, ⟨.polynomial 33, [5, 50], ⟨15, true, (21853/200000)⟩⟩, ⟨.polynomial 34, [3, 45], ⟨279, true, (151569/1000000)⟩⟩, ⟨.polynomial 35, [13], ⟨234, true, (37591/125000)⟩⟩]
def state20 : List Endpoint := [⟨234, true, (37591/125000)⟩, ⟨279, true, (151569/1000000)⟩, ⟨15, true, (21853/200000)⟩, ⟨79, true, (173127/1000000)⟩, ⟨129, true, (398569/1000000)⟩, ⟨127, true, (346557/1000000)⟩, ⟨249, true, (421949/1000000)⟩, ⟨124, true, (351371/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [55, 26, 75, 77, 12, 76], ⟨56, true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [56, 27, 76, 78, 12, 19], ⟨67, true, (11301/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [57, 28, 77, 79, 56, 2], ⟨246, false, (329351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [58, 29, 78, 80, 11, 10, 68], ⟨146, true, (433479/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [59, 30, 79, 81, 78, 29, 36], ⟨467, true, (14899/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [60, 31, 80, 82, 7, 35, 67], ⟨156, true, (245047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [61, 32, 81, 83, 23, 11, 67], ⟨167, true, (162409/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [61, 30, 26, 84, 21, 7], ⟨236, true, (119347/1000000)⟩⟩]
def state21 : List Endpoint := [⟨236, true, (119347/1000000)⟩, ⟨167, true, (162409/1000000)⟩, ⟨156, true, (245047/1000000)⟩, ⟨467, true, (14899/125000)⟩, ⟨146, true, (433479/1000000)⟩, ⟨246, false, (329351/1000000)⟩, ⟨67, true, (11301/100000)⟩, ⟨56, true, (4169/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 66, 25, 82, 62, 49], ⟨27, false, (25469/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 67, 26, 83, 22, 16], ⟨247, true, (187729/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [19, 68, 27, 84, 88, 60], ⟨127, false, (58169/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [62, 71, 80, 1, 77, 40, 46], ⟨679, true, (25677/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 8, 80, 35, 33, 71, 68], ⟨569, true, (111769/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 71, 18, 3, 34, 72, 69], ⟨579, true, (48513/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 36, 80, 82, 21, 20], ⟨246, true, (90861/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 37, 81, 83, 15, 80, 78], ⟨346, true, (260731/1000000)⟩⟩]
def state22 : List Endpoint := [⟨346, true, (260731/1000000)⟩, ⟨246, true, (90861/500000)⟩, ⟨579, true, (48513/500000)⟩, ⟨569, true, (111769/1000000)⟩, ⟨679, true, (25677/200000)⟩, ⟨127, false, (58169/100000)⟩, ⟨247, true, (187729/1000000)⟩, ⟨27, false, (25469/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [63, 38, 82, 84, 66, 40], ⟨146, false, (571203/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [0, 10, 12, 75, 66, 21, 83], ⟨279, false, (226291/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [1, 11, 13, 76, 83, 2], ⟨347, true, (131013/1000000)⟩⟩, ⟨.polynomial 0, [96, 94, 11], ⟨23, true, (305347/1000000)⟩⟩, ⟨.polynomial 42, [97, 39, 5], ⟨24, true, (236829/500000)⟩⟩, ⟨.polynomial 43, [98, 20, 91], ⟨25, true, (8819/25000)⟩⟩, ⟨.polynomial 44, [99, 20, 89], ⟨27, true, (29901/100000)⟩⟩, ⟨.polynomial 46, [97, 26, 80], ⟨49, true, (359127/1000000)⟩⟩]
def state23 : List Endpoint := [⟨49, true, (359127/1000000)⟩, ⟨27, true, (29901/100000)⟩, ⟨25, true, (8819/25000)⟩, ⟨24, true, (236829/500000)⟩, ⟨23, true, (305347/1000000)⟩, ⟨347, true, (131013/1000000)⟩, ⟨279, false, (226291/500000)⟩, ⟨146, false, (571203/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨49, true, (359127/1000000)⟩, ⟨27, true, (29901/100000)⟩, ⟨25, true, (8819/25000)⟩, ⟨24, true, (236829/500000)⟩, ⟨23, true, (305347/1000000)⟩, ⟨347, true, (131013/1000000)⟩, ⟨279, false, (226291/500000)⟩, ⟨146, false, (571203/1000000)⟩, ⟨346, true, (260731/1000000)⟩, ⟨246, true, (90861/500000)⟩, ⟨579, true, (48513/500000)⟩, ⟨569, true, (111769/1000000)⟩, ⟨679, true, (25677/200000)⟩, ⟨127, false, (58169/100000)⟩, ⟨247, true, (187729/1000000)⟩, ⟨27, false, (25469/50000)⟩, ⟨236, true, (119347/1000000)⟩, ⟨167, true, (162409/1000000)⟩, ⟨156, true, (245047/1000000)⟩, ⟨467, true, (14899/125000)⟩, ⟨146, true, (433479/1000000)⟩, ⟨246, false, (329351/1000000)⟩, ⟨234, true, (37591/125000)⟩, ⟨279, true, (151569/1000000)⟩, ⟨129, true, (398569/1000000)⟩, ⟨14, true, (33567/100000)⟩, ⟨14, false, (582341/1000000)⟩, ⟨29, true, (172797/500000)⟩, ⟨136, true, (183267/1000000)⟩, ⟨17, true, (14967/100000)⟩, ⟨37, true, (57737/250000)⟩, ⟨149, true, (136479/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 28, 32, 33, 34, 39, 41, 42, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 47, [16, 59, 28], ⟨123, true, (197807/500000)⟩⟩, ⟨.polynomial 1, [15, 61, 53], ⟨245, true, (373729/1000000)⟩⟩, ⟨.polynomial 57, [11, 61, 22], ⟨124, true, (708201/1000000)⟩⟩, ⟨.polynomial 58, [17, 26, 52], ⟨249, true, (216149/500000)⟩⟩, ⟨.polynomial 48, [65, 63, 22], ⟨125, true, (431047/1000000)⟩⟩, ⟨.polynomial 49, [64, 63, 22], ⟨127, true, (348409/1000000)⟩⟩, ⟨.polynomial 50, [25, 55, 18], ⟨469, true, (340577/1000000)⟩⟩, ⟨.polynomial 6, [9, 73, 75, 74, 54], ⟨56, true, (83383/500000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (83383/500000)⟩, ⟨469, true, (340577/1000000)⟩, ⟨127, true, (348409/1000000)⟩, ⟨125, true, (431047/1000000)⟩, ⟨249, true, (216149/500000)⟩, ⟨124, true, (708201/1000000)⟩, ⟨245, true, (373729/1000000)⟩, ⟨123, true, (197807/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 59, [76, 38, 9, 74, 55], ⟨67, true, (56859/500000)⟩⟩, ⟨.polynomial 51, [13, 18, 77, 31, 55], ⟨236, true, (2419/20000)⟩⟩, ⟨.polynomial 10, [13, 60, 75, 7, 36], ⟨247, true, (188743/1000000)⟩⟩, ⟨.polynomial 60, [9, 42, 8, 62, 52], ⟨145, true, (16667/125000)⟩⟩, ⟨.polynomial 53, [81, 68, 37, 11, 54], ⟨13, true, (9827/50000)⟩⟩, ⟨.polynomial 11, [10, 61, 37, 1, 53], ⟨149, true, (141787/1000000)⟩⟩, ⟨.polynomial 54, [73, 7, 71, 34, 50], ⟨246, true, (9239/50000)⟩⟩, ⟨.polynomial 54, [74, 8, 72, 35, 36], ⟨169, true, (54643/250000)⟩⟩]
def state25 : List Endpoint := [⟨169, true, (54643/250000)⟩, ⟨246, true, (9239/50000)⟩, ⟨149, true, (141787/1000000)⟩, ⟨13, true, (9827/50000)⟩, ⟨145, true, (16667/125000)⟩, ⟨247, true, (188743/1000000)⟩, ⟨236, true, (2419/20000)⟩, ⟨67, true, (56859/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 61, [12, 64, 40, 67, 54], ⟨259, true, (134247/1000000)⟩⟩, ⟨.polynomial 14, [76, 47, 75, 4, 11, 83, 64], ⟨167, true, (166491/1000000)⟩⟩, ⟨.polynomial 16, [40, 81, 74, 86, 15, 84, 62], ⟨46, true, (100987/500000)⟩⟩, ⟨.polynomial 17, [41, 48, 75, 20, 18, 84, 61], ⟨37, true, (59529/250000)⟩⟩, ⟨.polynomial 19, [45, 80, 70, 22, 85, 15, 63], ⟨17, true, (75443/500000)⟩⟩, ⟨.polynomial 20, [2, 45, 14, 90, 21, 80, 63], ⟨69, true, (33217/200000)⟩⟩, ⟨.polynomial 65, [70, 11, 8, 82, 73, 16, 28], ⟨145, true, (139513/1000000)⟩⟩, ⟨.polynomial 22, [20, 89, 48, 13, 92, 31, 69], ⟨136, true, (94717/500000)⟩⟩]
def state26 : List Endpoint := [⟨136, true, (94717/500000)⟩, ⟨145, true, (139513/1000000)⟩, ⟨69, true, (33217/200000)⟩, ⟨17, true, (75443/500000)⟩, ⟨37, true, (59529/250000)⟩, ⟨46, true, (100987/500000)⟩, ⟨167, true, (166491/1000000)⟩, ⟨259, true, (134247/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 66, [27, 34, 24, 84, 51, 76, 65], ⟨57, true, (127207/1000000)⟩⟩, ⟨.polynomial 67, [22, 35, 11, 85, 49, 77, 66], ⟨157, true, (13573/100000)⟩⟩, ⟨.polynomial 55, [94, 92, 16], ⟨23, true, (6139/20000)⟩⟩, ⟨.polynomial 24, [95, 8, 12], ⟨24, true, (239877/500000)⟩⟩, ⟨.polynomial 25, [96, 20, 89], ⟨25, true, (176383/500000)⟩⟩, ⟨.polynomial 62, [97, 20, 87], ⟨27, true, (149859/500000)⟩⟩, ⟨.polynomial 26, [98, 8, 87], ⟨29, true, (70417/200000)⟩⟩, ⟨.polynomial 68, [96, 6, 83], ⟨45, true, (313207/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (313207/1000000)⟩, ⟨29, true, (70417/200000)⟩, ⟨27, true, (149859/500000)⟩, ⟨25, true, (176383/500000)⟩, ⟨24, true, (239877/500000)⟩, ⟨23, true, (6139/20000)⟩, ⟨157, true, (13573/100000)⟩, ⟨57, true, (127207/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨45, true, (313207/1000000)⟩, ⟨29, true, (70417/200000)⟩, ⟨27, true, (149859/500000)⟩, ⟨25, true, (176383/500000)⟩, ⟨24, true, (239877/500000)⟩, ⟨23, true, (6139/20000)⟩, ⟨157, true, (13573/100000)⟩, ⟨136, true, (94717/500000)⟩, ⟨145, true, (139513/1000000)⟩, ⟨17, true, (75443/500000)⟩, ⟨37, true, (59529/250000)⟩, ⟨46, true, (100987/500000)⟩, ⟨167, true, (166491/1000000)⟩, ⟨259, true, (134247/1000000)⟩, ⟨169, true, (54643/250000)⟩, ⟨246, true, (9239/50000)⟩, ⟨149, true, (141787/1000000)⟩, ⟨247, true, (188743/1000000)⟩, ⟨236, true, (2419/20000)⟩, ⟨469, true, (340577/1000000)⟩, ⟨125, true, (431047/1000000)⟩, ⟨347, true, (131013/1000000)⟩, ⟨146, false, (571203/1000000)⟩, ⟨569, true, (111769/1000000)⟩, ⟨127, false, (58169/100000)⟩, ⟨27, false, (25469/50000)⟩, ⟨146, true, (433479/1000000)⟩, ⟨279, true, (151569/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 27, 37, 39, 43, 45, 47, 52, 55, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 56, [11, 28, 22], ⟨14, false, (577997/1000000)⟩⟩, ⟨.polynomial 27, [62, 10, 47], ⟨14, true, (168443/500000)⟩⟩, ⟨.polynomial 63, [17, 57, 28], ⟨124, true, (711259/1000000)⟩⟩, ⟨.polynomial 29, [20, 30, 48], ⟨249, true, (13541/31250)⟩⟩, ⟨.polynomial 31, [59, 58, 16], ⟨127, true, (352491/1000000)⟩⟩, ⟨.polynomial 32, [60, 58, 19], ⟨129, true, (101143/250000)⟩⟩, ⟨.polynomial 64, [7, 31], ⟨79, true, (44193/250000)⟩⟩, ⟨.polynomial 33, [5, 48], ⟨15, true, (5483/50000)⟩⟩]
def state28 : List Endpoint := [⟨15, true, (5483/50000)⟩, ⟨79, true, (44193/250000)⟩, ⟨129, true, (101143/250000)⟩, ⟨127, true, (352491/1000000)⟩, ⟨249, true, (13541/31250)⟩, ⟨124, true, (711259/1000000)⟩, ⟨14, true, (168443/500000)⟩, ⟨14, false, (577997/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 34, [3, 43], ⟨279, true, (30833/200000)⟩⟩, ⟨.polynomial 69, [3, 33], ⟨179, true, (174527/1000000)⟩⟩, ⟨.polynomial 35, [15], ⟨234, true, (6139/20000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [54, 29, 73, 75, 14, 74], ⟨56, true, (166767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [55, 30, 74, 76, 14, 22], ⟨67, true, (7213/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [56, 31, 75, 77, 55, 2], ⟨246, false, (20501/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [57, 32, 76, 78, 12, 11, 66], ⟨146, true, (436001/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [58, 33, 77, 79, 76, 32, 36], ⟨467, true, (121701/1000000)⟩⟩]
def state29 : List Endpoint := [⟨467, true, (121701/1000000)⟩, ⟨146, true, (436001/1000000)⟩, ⟨246, false, (20501/62500)⟩, ⟨67, true, (7213/62500)⟩, ⟨56, true, (166767/1000000)⟩, ⟨234, true, (6139/20000)⟩, ⟨179, true, (174527/1000000)⟩, ⟨279, true, (30833/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [59, 34, 78, 80, 8, 36, 65], ⟨156, true, (246163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [59, 32, 28, 81, 22, 6], ⟨236, true, (123571/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 64, 27, 79, 60, 47], ⟨27, false, (254011/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 65, 28, 80, 23, 16], ⟨247, true, (95817/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [19, 66, 29, 81, 85, 58], ⟨127, false, (289737/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [60, 69, 77, 1, 74, 40, 44], ⟨679, true, (131581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 7, 77, 37, 35, 69, 66], ⟨569, true, (113517/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 69, 18, 3, 36, 70, 67], ⟨579, true, (3043/31250)⟩⟩]
def state30 : List Endpoint := [⟨579, true, (3043/31250)⟩, ⟨569, true, (113517/1000000)⟩, ⟨679, true, (131581/1000000)⟩, ⟨127, false, (289737/500000)⟩, ⟨247, true, (95817/500000)⟩, ⟨27, false, (254011/500000)⟩, ⟨236, true, (123571/1000000)⟩, ⟨156, true, (246163/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [59, 38, 77, 79, 21, 20], ⟨246, true, (92467/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [60, 39, 78, 80, 14, 77, 75], ⟨346, true, (264427/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [61, 40, 79, 81, 64, 42], ⟨146, false, (114069/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [62, 41, 80, 82, 83, 33, 3], ⟨567, true, (100611/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [1, 40, 12, 74, 65, 22, 81], ⟨279, false, (222527/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 41, 13, 75, 81, 3], ⟨347, true, (1671/12500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [3, 42, 14, 76, 3], ⟨167, false, (88911/250000)⟩⟩, ⟨.polynomial 0, [95, 93, 13], ⟨23, true, (309571/1000000)⟩⟩]
def state31 : List Endpoint := [⟨23, true, (309571/1000000)⟩, ⟨167, false, (88911/250000)⟩, ⟨347, true, (1671/12500)⟩, ⟨279, false, (222527/500000)⟩, ⟨567, true, (100611/1000000)⟩, ⟨146, false, (114069/200000)⟩, ⟨346, true, (264427/1000000)⟩, ⟨246, true, (92467/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 42, [96, 43, 7], ⟨24, true, (119977/250000)⟩⟩, ⟨.polynomial 43, [97, 21, 90], ⟨25, true, (352767/1000000)⟩⟩, ⟨.polynomial 44, [98, 21, 88], ⟨27, true, (9419/31250)⟩⟩, ⟨.polynomial 46, [96, 28, 80], ⟨49, true, (90693/250000)⟩⟩, ⟨.polynomial 47, [18, 91, 43], ⟨123, true, (81201/200000)⟩⟩, ⟨.polynomial 57, [12, 92, 22], ⟨124, true, (142787/200000)⟩⟩, ⟨.polynomial 58, [18, 29, 83], ⟨249, true, (438799/1000000)⟩⟩, ⟨.polynomial 48, [96, 94, 22], ⟨125, true, (432163/1000000)⟩⟩]
def state32 : List Endpoint := [⟨125, true, (432163/1000000)⟩, ⟨249, true, (438799/1000000)⟩, ⟨124, true, (142787/200000)⟩, ⟨123, true, (81201/200000)⟩, ⟨49, true, (90693/250000)⟩, ⟨27, true, (9419/31250)⟩, ⟨25, true, (352767/1000000)⟩, ⟨24, true, (119977/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨125, true, (432163/1000000)⟩, ⟨249, true, (438799/1000000)⟩, ⟨124, true, (142787/200000)⟩, ⟨123, true, (81201/200000)⟩, ⟨49, true, (90693/250000)⟩, ⟨27, true, (9419/31250)⟩, ⟨25, true, (352767/1000000)⟩, ⟨24, true, (119977/250000)⟩, ⟨23, true, (309571/1000000)⟩, ⟨167, false, (88911/250000)⟩, ⟨347, true, (1671/12500)⟩, ⟨279, false, (222527/500000)⟩, ⟨567, true, (100611/1000000)⟩, ⟨146, false, (114069/200000)⟩, ⟨346, true, (264427/1000000)⟩, ⟨246, true, (92467/500000)⟩, ⟨579, true, (3043/31250)⟩, ⟨569, true, (113517/1000000)⟩, ⟨679, true, (131581/1000000)⟩, ⟨127, false, (289737/500000)⟩, ⟨27, false, (254011/500000)⟩, ⟨467, true, (121701/1000000)⟩, ⟨146, true, (436001/1000000)⟩, ⟨246, false, (20501/62500)⟩, ⟨234, true, (6139/20000)⟩, ⟨179, true, (174527/1000000)⟩, ⟨279, true, (30833/200000)⟩, ⟨129, true, (101143/250000)⟩, ⟨127, true, (352491/1000000)⟩, ⟨14, true, (168443/500000)⟩, ⟨14, false, (577997/1000000)⟩, ⟨45, true, (313207/1000000)⟩, ⟨29, true, (70417/200000)⟩, ⟨145, true, (139513/1000000)⟩, ⟨17, true, (75443/500000)⟩, ⟨37, true, (59529/250000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 25, 26, 29, 30, 31, 34, 35, 38, 39, 40, 41, 48, 49, 50, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 70, [56, 21, 12], ⟨456, true, (19707/62500)⟩⟩, ⟨.polynomial 50, [22, 54, 19], ⟨469, true, (173141/500000)⟩⟩, ⟨.polynomial 59, [73, 37, 7, 72, 53], ⟨67, true, (11577/100000)⟩⟩, ⟨.polynomial 51, [11, 18, 74, 27, 53], ⟨236, true, (62171/500000)⟩⟩, ⟨.polynomial 10, [11, 58, 73, 6, 34], ⟨247, true, (192089/1000000)⟩⟩, ⟨.polynomial 53, [77, 65, 34, 8, 51], ⟨13, true, (201083/1000000)⟩⟩, ⟨.polynomial 11, [8, 58, 33, 39, 50], ⟨149, true, (146353/1000000)⟩⟩, ⟨.polynomial 54, [70, 5, 68, 29, 47], ⟨246, true, (23343/125000)⟩⟩]
def state33 : List Endpoint := [⟨246, true, (23343/125000)⟩, ⟨149, true, (146353/1000000)⟩, ⟨13, true, (201083/1000000)⟩, ⟨247, true, (192089/1000000)⟩, ⟨236, true, (62171/500000)⟩, ⟨67, true, (11577/100000)⟩, ⟨469, true, (173141/500000)⟩, ⟨456, true, (19707/62500)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 54, [71, 6, 69, 30, 31], ⟨169, true, (44359/200000)⟩⟩, ⟨.polynomial 71, [63, 27, 30, 34, 18], ⟨479, true, (94131/1000000)⟩⟩, ⟨.polynomial 61, [11, 62, 37, 65, 52], ⟨259, true, (34067/250000)⟩⟩, ⟨.polynomial 14, [74, 46, 73, 5, 39, 81, 62], ⟨167, true, (4247/25000)⟩⟩, ⟨.polynomial 16, [36, 79, 72, 83, 14, 82, 60], ⟨46, true, (203659/1000000)⟩⟩, ⟨.polynomial 17, [37, 47, 73, 18, 16, 82, 59], ⟨37, true, (60467/250000)⟩⟩, ⟨.polynomial 19, [43, 78, 68, 20, 83, 14, 61], ⟨17, true, (151201/1000000)⟩⟩, ⟨.polynomial 72, [46, 78, 14, 87, 2, 15, 61], ⟨56, true, (2611/15625)⟩⟩]
def state34 : List Endpoint := [⟨56, true, (2611/15625)⟩, ⟨17, true, (151201/1000000)⟩, ⟨37, true, (60467/250000)⟩, ⟨46, true, (203659/1000000)⟩, ⟨167, true, (4247/25000)⟩, ⟨259, true, (34067/250000)⟩, ⟨479, true, (94131/1000000)⟩, ⟨169, true, (44359/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 20, [3, 43, 14, 88, 20, 79, 62], ⟨69, true, (84619/500000)⟩⟩, ⟨.polynomial 65, [69, 12, 10, 81, 72, 45, 28], ⟨145, true, (144379/1000000)⟩⟩, ⟨.polynomial 22, [20, 88, 47, 14, 90, 32, 68], ⟨136, true, (96287/500000)⟩⟩, ⟨.polynomial 66, [26, 35, 23, 83, 51, 75, 64], ⟨57, true, (25833/200000)⟩⟩, ⟨.polynomial 67, [22, 36, 13, 84, 47, 76, 65], ⟨157, true, (137771/1000000)⟩⟩, ⟨.polynomial 55, [92, 91, 17], ⟨23, true, (155171/500000)⟩⟩, ⟨.polynomial 24, [93, 9, 14], ⟨24, true, (483403/1000000)⟩⟩, ⟨.polynomial 25, [94, 7, 88], ⟨25, true, (22069/62500)⟩⟩]
def state35 : List Endpoint := [⟨25, true, (22069/62500)⟩, ⟨24, true, (483403/1000000)⟩, ⟨23, true, (155171/500000)⟩, ⟨157, true, (137771/1000000)⟩, ⟨57, true, (25833/200000)⟩, ⟨136, true, (96287/500000)⟩, ⟨145, true, (144379/1000000)⟩, ⟨69, true, (84619/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 62, [95, 21, 86], ⟨27, true, (30177/100000)⟩⟩, ⟨.polynomial 26, [96, 8, 86], ⟨29, true, (177619/500000)⟩⟩, ⟨.polynomial 68, [95, 6, 82], ⟨45, true, (63033/200000)⟩⟩, ⟨.polynomial 56, [14, 63, 40], ⟨14, false, (287727/500000)⟩⟩, ⟨.polynomial 27, [97, 13, 82], ⟨14, true, (337201/1000000)⟩⟩, ⟨.polynomial 63, [21, 92, 51], ⟨124, true, (143149/200000)⟩⟩, ⟨.polynomial 29, [25, 56, 20], ⟨249, true, (88077/200000)⟩⟩, ⟨.polynomial 31, [94, 93, 19], ⟨127, true, (8897/25000)⟩⟩]
def state36 : List Endpoint := [⟨127, true, (8897/25000)⟩, ⟨249, true, (88077/200000)⟩, ⟨124, true, (143149/200000)⟩, ⟨14, true, (337201/1000000)⟩, ⟨14, false, (287727/500000)⟩, ⟨45, true, (63033/200000)⟩, ⟨29, true, (177619/500000)⟩, ⟨27, true, (30177/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨127, true, (8897/25000)⟩, ⟨249, true, (88077/200000)⟩, ⟨124, true, (143149/200000)⟩, ⟨14, true, (337201/1000000)⟩, ⟨14, false, (287727/500000)⟩, ⟨45, true, (63033/200000)⟩, ⟨29, true, (177619/500000)⟩, ⟨27, true, (30177/100000)⟩, ⟨25, true, (22069/62500)⟩, ⟨24, true, (483403/1000000)⟩, ⟨23, true, (155171/500000)⟩, ⟨157, true, (137771/1000000)⟩, ⟨136, true, (96287/500000)⟩, ⟨145, true, (144379/1000000)⟩, ⟨17, true, (151201/1000000)⟩, ⟨37, true, (60467/250000)⟩, ⟨46, true, (203659/1000000)⟩, ⟨167, true, (4247/25000)⟩, ⟨259, true, (34067/250000)⟩, ⟨479, true, (94131/1000000)⟩, ⟨169, true, (44359/200000)⟩, ⟨246, true, (23343/125000)⟩, ⟨149, true, (146353/1000000)⟩, ⟨247, true, (192089/1000000)⟩, ⟨236, true, (62171/500000)⟩, ⟨125, true, (432163/1000000)⟩, ⟨347, true, (1671/12500)⟩, ⟨569, true, (113517/1000000)⟩, ⟨679, true, (131581/1000000)⟩, ⟨127, false, (289737/500000)⟩, ⟨27, false, (254011/500000)⟩, ⟨467, true, (121701/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 32, 42, 49, 50, 51, 52, 53, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 32, [58, 56, 20], ⟨129, true, (81559/200000)⟩⟩, ⟨.polynomial 73, [32, 20, 29], ⟨469, true, (347413/1000000)⟩⟩, ⟨.polynomial 64, [8, 32], ⟨79, true, (89413/500000)⟩⟩, ⟨.polynomial 33, [6, 48], ⟨15, true, (109763/1000000)⟩⟩, ⟨.polynomial 34, [4, 43], ⟨279, true, (155647/1000000)⟩⟩, ⟨.polynomial 69, [4, 34], ⟨179, true, (176801/1000000)⟩⟩, ⟨.polynomial 35, [16], ⟨234, true, (155171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [54, 31, 72, 73, 14, 22], ⟨67, true, (116653/1000000)⟩⟩]
def state37 : List Endpoint := [⟨67, true, (116653/1000000)⟩, ⟨234, true, (155171/500000)⟩, ⟨179, true, (176801/1000000)⟩, ⟨279, true, (155647/1000000)⟩, ⟨15, true, (109763/1000000)⟩, ⟨79, true, (89413/500000)⟩, ⟨469, true, (347413/1000000)⟩, ⟨129, true, (81559/200000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [55, 32, 73, 74, 54, 1], ⟨246, false, (40911/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [56, 33, 74, 75, 12, 11, 64], ⟨146, true, (437143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [57, 34, 75, 76, 74, 33, 36], ⟨467, true, (122991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [58, 35, 76, 77, 7, 36, 63], ⟨156, true, (246461/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [58, 33, 28, 78, 22, 5], ⟨236, true, (6291/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 62, 27, 77, 59, 46], ⟨27, false, (253609/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 63, 28, 78, 23, 16], ⟨247, true, (48449/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [19, 64, 29, 79, 82, 57], ⟨127, false, (289081/500000)⟩⟩]
def state38 : List Endpoint := [⟨127, false, (289081/500000)⟩, ⟨247, true, (48449/250000)⟩, ⟨27, false, (253609/500000)⟩, ⟨236, true, (6291/50000)⟩, ⟨156, true, (246461/1000000)⟩, ⟨467, true, (122991/1000000)⟩, ⟨146, true, (437143/1000000)⟩, ⟨246, false, (40911/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [59, 67, 75, 1, 72, 14, 43], ⟨679, true, (33263/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [59, 7, 75, 38, 35, 67, 65], ⟨569, true, (114579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 67, 18, 3, 36, 68, 66], ⟨579, true, (9759/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 39, 75, 77, 21, 20], ⟨246, true, (93401/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 40, 76, 78, 13, 75, 73], ⟨346, true, (53297/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [60, 41, 77, 79, 63, 43], ⟨146, false, (569607/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [61, 42, 78, 80, 81, 33, 3], ⟨567, true, (4039/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [1, 40, 12, 72, 64, 22, 79], ⟨279, false, (220449/500000)⟩⟩]
def state39 : List Endpoint := [⟨279, false, (220449/500000)⟩, ⟨567, true, (4039/40000)⟩, ⟨146, false, (569607/1000000)⟩, ⟨346, true, (53297/200000)⟩, ⟨246, true, (93401/500000)⟩, ⟨579, true, (9759/100000)⟩, ⟨569, true, (114579/1000000)⟩, ⟨679, true, (33263/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 41, 13, 73, 79, 3], ⟨347, true, (2703/20000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [3, 42, 14, 74, 3], ⟨167, false, (22101/62500)⟩⟩, ⟨.polynomial 0, [92, 91, 13], ⟨23, true, (15591/50000)⟩⟩, ⟨.polynomial 42, [93, 43, 7], ⟨24, true, (483461/1000000)⟩⟩, ⟨.polynomial 44, [94, 20, 85], ⟨27, true, (302653/1000000)⟩⟩, ⟨.polynomial 46, [93, 26, 48], ⟨49, true, (365957/1000000)⟩⟩, ⟨.polynomial 47, [17, 88, 42], ⟨123, true, (205697/500000)⟩⟩, ⟨.polynomial 57, [11, 89, 21], ⟨124, true, (143389/200000)⟩⟩]
def state40 : List Endpoint := [⟨124, true, (143389/200000)⟩, ⟨123, true, (205697/500000)⟩, ⟨49, true, (365957/1000000)⟩, ⟨27, true, (302653/1000000)⟩, ⟨24, true, (483461/1000000)⟩, ⟨23, true, (15591/50000)⟩, ⟨167, false, (22101/62500)⟩, ⟨347, true, (2703/20000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 58, [17, 27, 51], ⟨249, true, (221787/500000)⟩⟩, ⟨.polynomial 48, [93, 91, 21], ⟨125, true, (432461/1000000)⟩⟩, ⟨.polynomial 70, [85, 23, 11], ⟨456, true, (158483/500000)⟩⟩, ⟨.polynomial 50, [24, 54, 18], ⟨469, true, (175087/500000)⟩⟩, ⟨.polynomial 59, [102, 51, 7, 101, 83], ⟨67, true, (58421/500000)⟩⟩, ⟨.polynomial 51, [10, 17, 103, 30, 83], ⟨236, true, (63123/500000)⟩⟩, ⟨.polynomial 10, [10, 87, 102, 6, 42], ⟨247, true, (193999/1000000)⟩⟩, ⟨.polynomial 53, [106, 94, 42, 8, 81], ⟨13, true, (101651/500000)⟩⟩]
def state41 : List Endpoint := [⟨13, true, (101651/500000)⟩, ⟨247, true, (193999/1000000)⟩, ⟨236, true, (63123/500000)⟩, ⟨67, true, (58421/500000)⟩, ⟨469, true, (175087/500000)⟩, ⟨456, true, (158483/500000)⟩, ⟨125, true, (432461/1000000)⟩, ⟨249, true, (221787/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨13, true, (101651/500000)⟩, ⟨247, true, (193999/1000000)⟩, ⟨236, true, (63123/500000)⟩, ⟨67, true, (58421/500000)⟩, ⟨469, true, (175087/500000)⟩, ⟨456, true, (158483/500000)⟩, ⟨125, true, (432461/1000000)⟩, ⟨249, true, (221787/500000)⟩, ⟨124, true, (143389/200000)⟩, ⟨123, true, (205697/500000)⟩, ⟨49, true, (365957/1000000)⟩, ⟨27, true, (302653/1000000)⟩, ⟨24, true, (483461/1000000)⟩, ⟨167, false, (22101/62500)⟩, ⟨347, true, (2703/20000)⟩, ⟨279, false, (220449/500000)⟩, ⟨146, false, (569607/1000000)⟩, ⟨346, true, (53297/200000)⟩, ⟨579, true, (9759/100000)⟩, ⟨569, true, (114579/1000000)⟩, ⟨679, true, (33263/250000)⟩, ⟨127, false, (289081/500000)⟩, ⟨27, false, (253609/500000)⟩, ⟨467, true, (122991/1000000)⟩, ⟨146, true, (437143/1000000)⟩, ⟨246, false, (40911/125000)⟩, ⟨234, true, (155171/500000)⟩, ⟨179, true, (176801/1000000)⟩, ⟨279, true, (155647/1000000)⟩, ⟨129, true, (81559/200000)⟩, ⟨127, true, (8897/25000)⟩, ⟨14, true, (337201/1000000)⟩, ⟨45, true, (63033/200000)⟩, ⟨29, true, (177619/500000)⟩, ⟨25, true, (22069/62500)⟩, ⟨145, true, (144379/1000000)⟩, ⟨17, true, (151201/1000000)⟩, ⟨37, true, (60467/250000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 24, 26, 29, 30, 31, 33, 34, 35, 39, 40, 43, 45, 46, 48, 53, 54, 55, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 11, [8, 54, 29, 35, 46], ⟨149, true, (149587/1000000)⟩⟩, ⟨.polynomial 54, [65, 5, 63, 25, 43], ⟨246, true, (93973/500000)⟩⟩, ⟨.polynomial 54, [66, 6, 64, 26, 27], ⟨169, true, (111859/500000)⟩⟩, ⟨.polynomial 71, [58, 23, 26, 30, 16], ⟨479, true, (19297/200000)⟩⟩, ⟨.polynomial 61, [11, 58, 33, 60, 48], ⟨259, true, (3439/25000)⟩⟩, ⟨.polynomial 14, [69, 42, 68, 5, 35, 76, 58], ⟨167, true, (10743/62500)⟩⟩, ⟨.polynomial 16, [32, 74, 67, 78, 14, 77, 56], ⟨46, true, (204561/1000000)⟩⟩, ⟨.polynomial 17, [33, 43, 68, 18, 16, 77, 55], ⟨37, true, (121869/500000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (121869/500000)⟩, ⟨46, true, (204561/1000000)⟩, ⟨167, true, (10743/62500)⟩, ⟨259, true, (3439/25000)⟩, ⟨479, true, (19297/200000)⟩, ⟨169, true, (111859/500000)⟩, ⟨246, true, (93973/500000)⟩, ⟨149, true, (149587/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 19, [39, 73, 63, 42, 78, 14, 57], ⟨17, true, (151329/1000000)⟩⟩, ⟨.polynomial 72, [41, 73, 14, 82, 2, 15, 57], ⟨56, true, (84001/500000)⟩⟩, ⟨.polynomial 20, [3, 39, 14, 83, 20, 74, 58], ⟨69, true, (85579/500000)⟩⟩, ⟨.polynomial 65, [65, 12, 10, 76, 67, 41, 26], ⟨145, true, (7377/50000)⟩⟩, ⟨.polynomial 22, [20, 83, 43, 14, 85, 29, 64], ⟨136, true, (38849/200000)⟩⟩, ⟨.polynomial 66, [25, 31, 23, 78, 46, 70, 60], ⟨57, true, (130351/1000000)⟩⟩, ⟨.polynomial 67, [22, 32, 13, 79, 43, 71, 61], ⟨157, true, (69483/500000)⟩⟩, ⟨.polynomial 55, [87, 86, 17], ⟨23, true, (156123/500000)⟩⟩]
def state43 : List Endpoint := [⟨23, true, (156123/500000)⟩, ⟨157, true, (69483/500000)⟩, ⟨57, true, (130351/1000000)⟩, ⟨136, true, (38849/200000)⟩, ⟨145, true, (7377/50000)⟩, ⟨69, true, (85579/500000)⟩, ⟨56, true, (84001/500000)⟩, ⟨17, true, (151329/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 24, [88, 9, 14], ⟨24, true, (485507/1000000)⟩⟩, ⟨.polynomial 25, [89, 7, 83], ⟨25, true, (177001/500000)⟩⟩, ⟨.polynomial 62, [90, 21, 81], ⟨27, true, (151421/500000)⟩⟩, ⟨.polynomial 26, [91, 8, 81], ⟨29, true, (178579/500000)⟩⟩, ⟨.polynomial 68, [90, 6, 77], ⟨45, true, (316351/1000000)⟩⟩, ⟨.polynomial 56, [14, 59, 37], ⟨14, false, (286907/500000)⟩⟩, ⟨.polynomial 27, [92, 13, 77], ⟨14, true, (337329/1000000)⟩⟩, ⟨.polynomial 63, [21, 87, 47], ⟨124, true, (718089/1000000)⟩⟩]
def state44 : List Endpoint := [⟨124, true, (718089/1000000)⟩, ⟨14, true, (337329/1000000)⟩, ⟨14, false, (286907/500000)⟩, ⟨45, true, (316351/1000000)⟩, ⟨29, true, (178579/500000)⟩, ⟨27, true, (151421/500000)⟩, ⟨25, true, (177001/500000)⟩, ⟨24, true, (485507/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 29, [25, 52, 20], ⟨249, true, (446131/1000000)⟩⟩, ⟨.polynomial 31, [89, 88, 19], ⟨127, true, (5592/15625)⟩⟩, ⟨.polynomial 32, [90, 88, 23], ⟨129, true, (204859/500000)⟩⟩, ⟨.polynomial 73, [50, 23, 47], ⟨469, true, (22033/62500)⟩⟩, ⟨.polynomial 64, [8, 50], ⟨79, true, (180073/1000000)⟩⟩, ⟨.polynomial 33, [6, 80], ⟨15, true, (21961/200000)⟩⟩, ⟨.polynomial 34, [4, 75], ⟨279, true, (6261/40000)⟩⟩, ⟨.polynomial 69, [4, 52], ⟨179, true, (2227/12500)⟩⟩]
def state45 : List Endpoint := [⟨179, true, (2227/12500)⟩, ⟨279, true, (6261/40000)⟩, ⟨15, true, (21961/200000)⟩, ⟨79, true, (180073/1000000)⟩, ⟨469, true, (22033/62500)⟩, ⟨129, true, (204859/500000)⟩, ⟨127, true, (5592/15625)⟩, ⟨249, true, (446131/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨179, true, (2227/12500)⟩, ⟨279, true, (6261/40000)⟩, ⟨15, true, (21961/200000)⟩, ⟨79, true, (180073/1000000)⟩, ⟨469, true, (22033/62500)⟩, ⟨129, true, (204859/500000)⟩, ⟨127, true, (5592/15625)⟩, ⟨249, true, (446131/1000000)⟩, ⟨124, true, (718089/1000000)⟩, ⟨14, true, (337329/1000000)⟩, ⟨14, false, (286907/500000)⟩, ⟨45, true, (316351/1000000)⟩, ⟨29, true, (178579/500000)⟩, ⟨27, true, (151421/500000)⟩, ⟨25, true, (177001/500000)⟩, ⟨24, true, (485507/1000000)⟩, ⟨23, true, (156123/500000)⟩, ⟨157, true, (69483/500000)⟩, ⟨136, true, (38849/200000)⟩, ⟨145, true, (7377/50000)⟩, ⟨17, true, (151329/1000000)⟩, ⟨37, true, (121869/500000)⟩, ⟨46, true, (204561/1000000)⟩, ⟨167, true, (10743/62500)⟩, ⟨259, true, (3439/25000)⟩, ⟨479, true, (19297/200000)⟩, ⟨169, true, (111859/500000)⟩, ⟨246, true, (93973/500000)⟩, ⟨149, true, (149587/1000000)⟩, ⟨247, true, (193999/1000000)⟩, ⟨236, true, (63123/500000)⟩, ⟨125, true, (432461/1000000)⟩, ⟨347, true, (2703/20000)⟩, ⟨569, true, (114579/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 38, 46, 51, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 35, [16], ⟨234, true, (156123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [50, 31, 68, 69, 14, 22], ⟨67, true, (29321/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [51, 32, 69, 70, 50, 1], ⟨246, false, (2043/6250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [52, 33, 70, 71, 12, 11, 60], ⟨146, true, (437719/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [53, 34, 71, 72, 70, 33, 36], ⟨467, true, (30929/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [54, 35, 72, 73, 7, 36, 59], ⟨156, true, (246549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [54, 33, 28, 74, 22, 5], ⟨236, true, (3973/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [17, 58, 27, 73, 55, 42], ⟨27, false, (101339/200000)⟩⟩]
def state46 : List Endpoint := [⟨27, false, (101339/200000)⟩, ⟨236, true, (3973/31250)⟩, ⟨156, true, (246549/1000000)⟩, ⟨467, true, (30929/250000)⟩, ⟨146, true, (437719/1000000)⟩, ⟨246, false, (2043/6250)⟩, ⟨67, true, (29321/250000)⟩, ⟨234, true, (156123/500000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [18, 59, 28, 74, 23, 16], ⟨247, true, (19507/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [19, 60, 29, 75, 78, 53], ⟨127, false, (577309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [55, 63, 71, 1, 68, 14, 43], ⟨679, true, (419/3125)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 7, 71, 38, 35, 63, 61], ⟨569, true, (115253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 63, 18, 3, 36, 64, 62], ⟨579, true, (1527/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [54, 39, 71, 73, 21, 20], ⟨246, true, (188109/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [55, 40, 72, 74, 13, 71, 69], ⟨346, true, (66921/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [56, 41, 73, 75, 59, 43], ⟨146, false, (113817/200000)⟩⟩]
def state47 : List Endpoint := [⟨146, false, (113817/200000)⟩, ⟨346, true, (66921/250000)⟩, ⟨246, true, (188109/1000000)⟩, ⟨579, true, (1527/15625)⟩, ⟨569, true, (115253/1000000)⟩, ⟨679, true, (419/3125)⟩, ⟨127, false, (577309/1000000)⟩, ⟨247, true, (19507/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [57, 42, 74, 76, 77, 33, 3], ⟨567, true, (10119/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [1, 40, 12, 68, 60, 22, 75], ⟨279, false, (109611/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 41, 13, 69, 75, 3], ⟨347, true, (136011/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [3, 42, 14, 70, 3], ⟨167, false, (352369/1000000)⟩⟩, ⟨.polynomial 0, [88, 87, 13], ⟨23, true, (19571/62500)⟩⟩, ⟨.polynomial 42, [89, 43, 7], ⟨24, true, (48567/100000)⟩⟩, ⟨.polynomial 44, [90, 20, 81], ⟨27, true, (75821/250000)⟩⟩, ⟨.polynomial 46, [89, 26, 48], ⟨49, true, (184779/500000)⟩⟩]
def state48 : List Endpoint := [⟨49, true, (184779/500000)⟩, ⟨27, true, (75821/250000)⟩, ⟨24, true, (48567/100000)⟩, ⟨23, true, (19571/62500)⟩, ⟨167, false, (352369/1000000)⟩, ⟨347, true, (136011/1000000)⟩, ⟨279, false, (109611/250000)⟩, ⟨567, true, (10119/100000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 47, [17, 84, 42], ⟨123, true, (414381/1000000)⟩⟩, ⟨.polynomial 57, [11, 85, 21], ⟨124, true, (179707/250000)⟩⟩, ⟨.polynomial 58, [17, 27, 51], ⟨249, true, (5601/12500)⟩⟩, ⟨.polynomial 48, [89, 87, 21], ⟨125, true, (432549/1000000)⟩⟩, ⟨.polynomial 70, [81, 23, 11], ⟨456, true, (158953/500000)⟩⟩, ⟨.polynomial 50, [24, 54, 18], ⟨469, true, (354281/1000000)⟩⟩, ⟨.polynomial 59, [98, 51, 7, 97, 79], ⟨67, true, (117379/1000000)⟩⟩, ⟨.polynomial 51, [10, 17, 99, 30, 79], ⟨236, true, (127453/1000000)⟩⟩]
def state49 : List Endpoint := [⟨236, true, (127453/1000000)⟩, ⟨67, true, (117379/1000000)⟩, ⟨469, true, (354281/1000000)⟩, ⟨456, true, (158953/500000)⟩, ⟨125, true, (432549/1000000)⟩, ⟨249, true, (5601/12500)⟩, ⟨124, true, (179707/250000)⟩, ⟨123, true, (414381/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 10, [10, 83, 98, 6, 42], ⟨247, true, (195217/1000000)⟩⟩, ⟨.polynomial 53, [102, 90, 42, 8, 77], ⟨13, true, (6391/31250)⟩⟩, ⟨.polynomial 11, [8, 84, 39, 53, 76], ⟨149, true, (151669/1000000)⟩⟩, ⟨.polynomial 54, [95, 5, 93, 31, 73], ⟨246, true, (23633/125000)⟩⟩, ⟨.polynomial 54, [96, 6, 94, 32, 33], ⟨169, true, (22533/100000)⟩⟩, ⟨.polynomial 71, [88, 26, 32, 37, 17], ⟨479, true, (97939/1000000)⟩⟩, ⟨.polynomial 61, [11, 88, 43, 90, 78], ⟨259, true, (138599/1000000)⟩⟩, ⟨.polynomial 14, [99, 60, 98, 5, 45, 106, 88], ⟨167, true, (8649/50000)⟩⟩]
def state50 : List Endpoint := [⟨167, true, (8649/50000)⟩, ⟨259, true, (138599/1000000)⟩, ⟨479, true, (97939/1000000)⟩, ⟨169, true, (22533/100000)⟩, ⟨246, true, (23633/125000)⟩, ⟨149, true, (151669/1000000)⟩, ⟨13, true, (6391/31250)⟩, ⟨247, true, (195217/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨167, true, (8649/50000)⟩, ⟨259, true, (138599/1000000)⟩, ⟨479, true, (97939/1000000)⟩, ⟨169, true, (22533/100000)⟩, ⟨246, true, (23633/125000)⟩, ⟨149, true, (151669/1000000)⟩, ⟨247, true, (195217/1000000)⟩, ⟨236, true, (127453/1000000)⟩, ⟨67, true, (117379/1000000)⟩, ⟨469, true, (354281/1000000)⟩, ⟨456, true, (158953/500000)⟩, ⟨125, true, (432549/1000000)⟩, ⟨124, true, (179707/250000)⟩, ⟨123, true, (414381/1000000)⟩, ⟨49, true, (184779/500000)⟩, ⟨27, true, (75821/250000)⟩, ⟨24, true, (48567/100000)⟩, ⟨347, true, (136011/1000000)⟩, ⟨279, false, (109611/250000)⟩, ⟨146, false, (113817/200000)⟩, ⟨346, true, (66921/250000)⟩, ⟨579, true, (1527/15625)⟩, ⟨569, true, (115253/1000000)⟩, ⟨679, true, (419/3125)⟩, ⟨127, false, (577309/1000000)⟩, ⟨27, false, (101339/200000)⟩, ⟨467, true, (30929/250000)⟩, ⟨146, true, (437719/1000000)⟩, ⟨234, true, (156123/500000)⟩, ⟨129, true, (204859/500000)⟩, ⟨127, true, (5592/15625)⟩, ⟨14, true, (337329/1000000)⟩, ⟨45, true, (316351/1000000)⟩, ⟨29, true, (178579/500000)⟩, ⟨25, true, (177001/500000)⟩, ⟨17, true, (151329/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 21, 22, 24, 25, 27, 28, 29, 30, 32, 35, 36, 39, 45, 46, 49, 51, 52, 54, 60, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 16, [28, 66, 59, 70, 12, 69, 48], ⟨46, true, (41019/200000)⟩⟩, ⟨.polynomial 17, [29, 36, 60, 16, 14, 69, 47], ⟨37, true, (122367/500000)⟩⟩, ⟨.polynomial 19, [33, 65, 55, 36, 70, 13, 49], ⟨17, true, (151479/1000000)⟩⟩, ⟨.polynomial 72, [35, 65, 13, 74, 2, 14, 49], ⟨56, true, (168511/1000000)⟩⟩, ⟨.polynomial 20, [3, 33, 13, 75, 18, 66, 50], ⟨69, true, (86337/500000)⟩⟩, ⟨.polynomial 65, [57, 11, 10, 68, 59, 35, 23], ⟨145, true, (37373/250000)⟩⟩, ⟨.polynomial 22, [18, 75, 37, 13, 77, 26, 56], ⟨136, true, (97637/500000)⟩⟩, ⟨.polynomial 66, [23, 28, 21, 70, 40, 62, 52], ⟨57, true, (131259/1000000)⟩⟩]
def state51 : List Endpoint := [⟨57, true, (131259/1000000)⟩, ⟨136, true, (97637/500000)⟩, ⟨145, true, (37373/250000)⟩, ⟨69, true, (86337/500000)⟩, ⟨56, true, (168511/1000000)⟩, ⟨17, true, (151479/1000000)⟩, ⟨37, true, (122367/500000)⟩, ⟨46, true, (41019/200000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 67, [20, 29, 13, 71, 37, 63, 53], ⟨157, true, (69857/500000)⟩⟩, ⟨.polynomial 55, [79, 78, 16], ⟨23, true, (313453/1000000)⟩⟩, ⟨.polynomial 24, [80, 9, 14], ⟨24, true, (487159/1000000)⟩⟩, ⟨.polynomial 25, [81, 7, 75], ⟨25, true, (354511/1000000)⟩⟩, ⟨.polynomial 62, [82, 20, 73], ⟨27, true, (303379/1000000)⟩⟩, ⟨.polynomial 26, [83, 8, 73], ⟨29, true, (179337/500000)⟩⟩, ⟨.polynomial 68, [82, 6, 69], ⟨45, true, (317259/1000000)⟩⟩, ⟨.polynomial 56, [14, 51, 34], ⟨14, false, (286379/500000)⟩⟩]
def state52 : List Endpoint := [⟨14, false, (286379/500000)⟩, ⟨45, true, (317259/1000000)⟩, ⟨29, true, (179337/500000)⟩, ⟨27, true, (303379/1000000)⟩, ⟨25, true, (354511/1000000)⟩, ⟨24, true, (487159/1000000)⟩, ⟨23, true, (313453/1000000)⟩, ⟨157, true, (69857/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 27, [84, 13, 69], ⟨14, true, (337479/1000000)⟩⟩, ⟨.polynomial 63, [21, 79, 44], ⟨124, true, (719783/1000000)⟩⟩, ⟨.polynomial 31, [80, 79, 18], ⟨127, true, (17949/50000)⟩⟩, ⟨.polynomial 32, [81, 79, 22], ⟨129, true, (41133/100000)⟩⟩, ⟨.polynomial 73, [46, 22, 43], ⟨469, true, (71147/200000)⟩⟩, ⟨.polynomial 64, [7, 46], ⟨79, true, (181021/1000000)⟩⟩, ⟨.polynomial 33, [5, 71], ⟨15, true, (109853/1000000)⟩⟩, ⟨.polynomial 34, [4, 66], ⟨279, true, (157003/1000000)⟩⟩]
def state53 : List Endpoint := [⟨279, true, (157003/1000000)⟩, ⟨15, true, (109853/1000000)⟩, ⟨79, true, (181021/1000000)⟩, ⟨469, true, (71147/200000)⟩, ⟨129, true, (41133/100000)⟩, ⟨127, true, (17949/50000)⟩, ⟨124, true, (719783/1000000)⟩, ⟨14, true, (337479/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 69, [4, 48], ⟨179, true, (44801/250000)⟩⟩, ⟨.polynomial 35, [15], ⟨234, true, (313453/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [77, 33, 95, 96, 13, 24], ⟨67, true, (117613/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [78, 34, 96, 97, 77, 1], ⟨246, false, (326621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [79, 35, 97, 98, 11, 10, 87], ⟨146, true, (54771/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [80, 36, 98, 99, 97, 35, 46], ⟨467, true, (62081/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [81, 37, 99, 100, 7, 41, 86], ⟨156, true, (61649/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [81, 35, 30, 101, 21, 5], ⟨236, true, (25627/200000)⟩⟩]
def state54 : List Endpoint := [⟨236, true, (25627/200000)⟩, ⟨156, true, (61649/250000)⟩, ⟨467, true, (62081/500000)⟩, ⟨146, true, (54771/125000)⟩, ⟨246, false, (326621/1000000)⟩, ⟨67, true, (117613/1000000)⟩, ⟨234, true, (313453/1000000)⟩, ⟨179, true, (44801/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨236, true, (25627/200000)⟩, ⟨156, true, (61649/250000)⟩, ⟨467, true, (62081/500000)⟩, ⟨146, true, (54771/125000)⟩, ⟨246, false, (326621/1000000)⟩, ⟨67, true, (117613/1000000)⟩, ⟨234, true, (313453/1000000)⟩, ⟨179, true, (44801/250000)⟩, ⟨279, true, (157003/1000000)⟩, ⟨79, true, (181021/1000000)⟩, ⟨469, true, (71147/200000)⟩, ⟨129, true, (41133/100000)⟩, ⟨127, true, (17949/50000)⟩, ⟨124, true, (719783/1000000)⟩, ⟨14, true, (337479/1000000)⟩, ⟨14, false, (286379/500000)⟩, ⟨45, true, (317259/1000000)⟩, ⟨29, true, (179337/500000)⟩, ⟨25, true, (354511/1000000)⟩, ⟨24, true, (487159/1000000)⟩, ⟨157, true, (69857/500000)⟩, ⟨136, true, (97637/500000)⟩, ⟨145, true, (37373/250000)⟩, ⟨17, true, (151479/1000000)⟩, ⟨37, true, (122367/500000)⟩, ⟨167, true, (8649/50000)⟩, ⟨259, true, (138599/1000000)⟩, ⟨479, true, (97939/1000000)⟩, ⟨169, true, (22533/100000)⟩, ⟨246, true, (23633/125000)⟩, ⟨149, true, (151669/1000000)⟩, ⟨569, true, (115253/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 25, 26, 29, 30, 32, 33, 34, 35, 36, 37, 54, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [15, 49, 23, 64, 46, 33], ⟨27, false, (506357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 50, 24, 65, 20, 14], ⟨247, true, (195973/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [17, 51, 25, 66, 69, 44], ⟨127, false, (576757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [46, 54, 62, 1, 59, 13, 34], ⟨679, true, (33683/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [46, 7, 62, 33, 30, 54, 52], ⟨569, true, (23159/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 54, 17, 3, 31, 55, 53], ⟨579, true, (48919/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [45, 34, 62, 64, 12, 61, 59], ⟨346, true, (268547/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [46, 35, 63, 65, 49, 37], ⟨146, false, (142187/250000)⟩⟩]
def state55 : List Endpoint := [⟨146, false, (142187/250000)⟩, ⟨346, true, (268547/1000000)⟩, ⟨579, true, (48919/500000)⟩, ⟨569, true, (23159/200000)⟩, ⟨679, true, (33683/250000)⟩, ⟨127, false, (576757/1000000)⟩, ⟨247, true, (195973/1000000)⟩, ⟨27, false, (506357/1000000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [47, 36, 64, 66, 67, 28, 2], ⟨567, true, (101329/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [1, 34, 11, 58, 50, 20, 65], ⟨279, false, (54603/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 35, 12, 59, 65, 3], ⟨347, true, (27313/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [3, 36, 13, 60, 3], ⟨167, false, (175793/500000)⟩⟩, ⟨.polynomial 0, [78, 77, 12], ⟨23, true, (62827/200000)⟩⟩, ⟨.polynomial 44, [79, 18, 70], ⟨27, true, (303613/1000000)⟩⟩, ⟨.polynomial 46, [78, 23, 41], ⟨49, true, (9299/25000)⟩⟩, ⟨.polynomial 47, [15, 73, 36], ⟨123, true, (416409/1000000)⟩⟩]
def state56 : List Endpoint := [⟨123, true, (416409/1000000)⟩, ⟨49, true, (9299/25000)⟩, ⟨27, true, (303613/1000000)⟩, ⟨23, true, (62827/200000)⟩, ⟨167, false, (175793/500000)⟩, ⟨347, true, (27313/200000)⟩, ⟨279, false, (54603/125000)⟩, ⟨567, true, (101329/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 57, [45, 74, 19], ⟨124, true, (90029/125000)⟩⟩, ⟨.polynomial 58, [15, 25, 44], ⟨249, true, (90183/200000)⟩⟩, ⟨.polynomial 48, [78, 76, 19], ⟨125, true, (108149/250000)⟩⟩, ⟨.polynomial 70, [70, 21, 10], ⟨456, true, (318491/1000000)⟩⟩, ⟨.polynomial 50, [22, 47, 16], ⟨469, true, (356833/1000000)⟩⟩, ⟨.polynomial 59, [87, 45, 7, 86, 68], ⟨67, true, (117663/1000000)⟩⟩, ⟨.polynomial 51, [9, 51, 88, 28, 68], ⟨236, true, (64161/500000)⟩⟩, ⟨.polynomial 10, [42, 72, 87, 6, 38], ⟨247, true, (98023/500000)⟩⟩]
def state57 : List Endpoint := [⟨247, true, (98023/500000)⟩, ⟨236, true, (64161/500000)⟩, ⟨67, true, (117663/1000000)⟩, ⟨469, true, (356833/1000000)⟩, ⟨456, true, (318491/1000000)⟩, ⟨125, true, (108149/250000)⟩, ⟨249, true, (90183/200000)⟩, ⟨124, true, (90029/125000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 53, [91, 79, 38, 8, 66], ⟨13, true, (205363/1000000)⟩⟩, ⟨.polynomial 11, [8, 73, 36, 47, 65], ⟨149, true, (30613/200000)⟩⟩, ⟨.polynomial 54, [84, 5, 82, 29, 62], ⟨246, true, (9489/50000)⟩⟩, ⟨.polynomial 54, [85, 6, 83, 30, 31], ⟨169, true, (226363/1000000)⟩⟩, ⟨.polynomial 71, [77, 24, 30, 35, 16], ⟨479, true, (24731/250000)⟩⟩, ⟨.polynomial 61, [11, 77, 40, 79, 67], ⟨259, true, (139317/1000000)⟩⟩, ⟨.polynomial 14, [88, 54, 87, 5, 42, 95, 77], ⟨167, true, (173611/1000000)⟩⟩, ⟨.polynomial 16, [37, 93, 86, 97, 14, 96, 75], ⟨46, true, (205463/1000000)⟩⟩]
def state58 : List Endpoint := [⟨46, true, (205463/1000000)⟩, ⟨167, true, (173611/1000000)⟩, ⟨259, true, (139317/1000000)⟩, ⟨479, true, (24731/250000)⟩, ⟨169, true, (226363/1000000)⟩, ⟨246, true, (9489/50000)⟩, ⟨149, true, (30613/200000)⟩, ⟨13, true, (205363/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 17, [38, 55, 87, 18, 16, 96, 74], ⟨37, true, (245371/1000000)⟩⟩, ⟨.polynomial 19, [47, 92, 82, 51, 97, 14, 76], ⟨17, true, (75787/500000)⟩⟩, ⟨.polynomial 72, [50, 92, 14, 101, 2, 15, 76], ⟨56, true, (84431/500000)⟩⟩, ⟨.polynomial 20, [3, 46, 14, 102, 20, 93, 77], ⟨69, true, (139/800)⟩⟩, ⟨.polynomial 65, [84, 12, 10, 95, 86, 48, 26], ⟨145, true, (4711/31250)⟩⟩, ⟨.polynomial 22, [20, 102, 51, 14, 104, 30, 83], ⟨136, true, (3063/15625)⟩⟩, ⟨.polynomial 66, [57, 32, 23, 97, 55, 89, 79], ⟨57, true, (65951/500000)⟩⟩, ⟨.polynomial 67, [22, 33, 13, 98, 50, 90, 80], ⟨157, true, (3507/25000)⟩⟩]
def state59 : List Endpoint := [⟨157, true, (3507/25000)⟩, ⟨57, true, (65951/500000)⟩, ⟨136, true, (3063/15625)⟩, ⟨145, true, (4711/31250)⟩, ⟨69, true, (139/800)⟩, ⟨56, true, (84431/500000)⟩, ⟨17, true, (75787/500000)⟩, ⟨37, true, (245371/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨157, true, (3507/25000)⟩, ⟨57, true, (65951/500000)⟩, ⟨136, true, (3063/15625)⟩, ⟨145, true, (4711/31250)⟩, ⟨69, true, (139/800)⟩, ⟨56, true, (84431/500000)⟩, ⟨17, true, (75787/500000)⟩, ⟨37, true, (245371/1000000)⟩, ⟨46, true, (205463/1000000)⟩, ⟨167, true, (173611/1000000)⟩, ⟨259, true, (139317/1000000)⟩, ⟨479, true, (24731/250000)⟩, ⟨169, true, (226363/1000000)⟩, ⟨246, true, (9489/50000)⟩, ⟨149, true, (30613/200000)⟩, ⟨247, true, (98023/500000)⟩, ⟨236, true, (64161/500000)⟩, ⟨67, true, (117663/1000000)⟩, ⟨125, true, (108149/250000)⟩, ⟨347, true, (27313/200000)⟩, ⟨146, false, (142187/250000)⟩, ⟨569, true, (23159/200000)⟩, ⟨679, true, (33683/250000)⟩, ⟨127, false, (576757/1000000)⟩, ⟨27, false, (506357/1000000)⟩, ⟨467, true, (62081/500000)⟩, ⟨146, true, (54771/125000)⟩, ⟨16, false, (3262/15625)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 29, 32, 35, 36, 37, 39, 42, 43, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 55, [61, 60, 16], ⟨23, true, (157161/500000)⟩⟩, ⟨.polynomial 24, [62, 9, 14], ⟨24, true, (488243/1000000)⟩⟩, ⟨.polynomial 25, [63, 7, 57], ⟨25, true, (177431/500000)⟩⟩, ⟨.polynomial 62, [64, 20, 55], ⟨27, true, (303663/1000000)⟩⟩, ⟨.polynomial 26, [65, 8, 55], ⟨29, true, (1439/4000)⟩⟩, ⟨.polynomial 68, [64, 6, 51], ⟨45, true, (158951/500000)⟩⟩, ⟨.polynomial 56, [14, 33, 26], ⟨14, false, (572053/1000000)⟩⟩, ⟨.polynomial 27, [66, 13, 51], ⟨14, true, (168787/500000)⟩⟩]
def state60 : List Endpoint := [⟨14, true, (168787/500000)⟩, ⟨14, false, (572053/1000000)⟩, ⟨45, true, (158951/500000)⟩, ⟨29, true, (1439/4000)⟩, ⟨27, true, (303663/1000000)⟩, ⟨25, true, (177431/500000)⟩, ⟨24, true, (488243/1000000)⟩, ⟨23, true, (157161/500000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 63, [21, 61, 34], ⟨124, true, (180237/250000)⟩⟩, ⟨.polynomial 31, [62, 61, 18], ⟨127, true, (359611/1000000)⟩⟩, ⟨.polynomial 32, [63, 61, 22], ⟨129, true, (412363/1000000)⟩⟩, ⟨.polynomial 73, [36, 22, 33], ⟨469, true, (178909/500000)⟩⟩, ⟨.polynomial 64, [7, 36], ⟨79, true, (181683/1000000)⟩⟩, ⟨.polynomial 33, [5, 53], ⟨15, true, (27471/250000)⟩⟩, ⟨.polynomial 34, [4, 48], ⟨279, true, (157279/1000000)⟩⟩, ⟨.polynomial 69, [4, 38], ⟨179, true, (44969/250000)⟩⟩]
def state61 : List Endpoint := [⟨179, true, (44969/250000)⟩, ⟨279, true, (157279/1000000)⟩, ⟨15, true, (27471/250000)⟩, ⟨79, true, (181683/1000000)⟩, ⟨469, true, (178909/500000)⟩, ⟨129, true, (412363/1000000)⟩, ⟨127, true, (359611/1000000)⟩, ⟨124, true, (180237/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 35, [15], ⟨234, true, (157161/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [59, 33, 77, 78, 13, 24], ⟨67, true, (117811/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [60, 34, 78, 79, 59, 1], ⟨246, false, (163217/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [61, 35, 79, 80, 11, 10, 69], ⟨146, true, (438473/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [62, 36, 80, 81, 79, 35, 39], ⟨467, true, (124459/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [63, 37, 81, 82, 7, 39, 68], ⟨156, true, (246623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [63, 35, 30, 83, 21, 5], ⟨236, true, (128817/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [16, 67, 29, 82, 64, 51], ⟨27, false, (506131/1000000)⟩⟩]
def state62 : List Endpoint := [⟨27, false, (506131/1000000)⟩, ⟨236, true, (128817/1000000)⟩, ⟨156, true, (246623/1000000)⟩, ⟨467, true, (124459/1000000)⟩, ⟨146, true, (438473/1000000)⟩, ⟨246, false, (163217/500000)⟩, ⟨67, true, (117811/1000000)⟩, ⟨234, true, (157161/500000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 68, 30, 83, 22, 15], ⟨247, true, (196581/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [18, 69, 31, 84, 87, 62], ⟨127, false, (144097/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [64, 72, 80, 1, 77, 14, 47], ⟨679, true, (135187/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [64, 7, 80, 40, 37, 72, 70], ⟨569, true, (11617/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 72, 18, 3, 38, 73, 71], ⟨579, true, (48957/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [63, 41, 80, 82, 12, 79, 77], ⟨346, true, (269141/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 42, 81, 83, 67, 44], ⟨146, false, (568523/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [65, 43, 82, 84, 85, 31, 2], ⟨567, true, (101433/1000000)⟩⟩]
def state63 : List Endpoint := [⟨567, true, (101433/1000000)⟩, ⟨146, false, (568523/1000000)⟩, ⟨346, true, (269141/1000000)⟩, ⟨579, true, (48957/500000)⟩, ⟨569, true, (11617/100000)⟩, ⟨679, true, (135187/1000000)⟩, ⟨127, false, (144097/250000)⟩, ⟨247, true, (196581/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,9, false⟩, [1, 41, 11, 76, 68, 21, 83], ⟨279, false, (435751/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 42, 12, 77, 83, 3], ⟨347, true, (68469/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [3, 43, 13, 78, 3], ⟨167, false, (43883/125000)⟩⟩, ⟨.polynomial 0, [96, 95, 12], ⟨23, true, (314817/1000000)⟩⟩, ⟨.polynomial 44, [97, 18, 88], ⟨27, true, (303811/1000000)⟩⟩, ⟨.polynomial 46, [96, 24, 48], ⟨49, true, (373607/1000000)⟩⟩, ⟨.polynomial 47, [15, 91, 40], ⟨123, true, (417849/1000000)⟩⟩, ⟨.polynomial 57, [52, 92, 19], ⟨124, true, (721253/1000000)⟩⟩]
def state64 : List Endpoint := [⟨124, true, (721253/1000000)⟩, ⟨123, true, (417849/1000000)⟩, ⟨49, true, (373607/1000000)⟩, ⟨27, true, (303811/1000000)⟩, ⟨23, true, (314817/1000000)⟩, ⟨167, false, (43883/125000)⟩, ⟨347, true, (68469/500000)⟩, ⟨279, false, (435751/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨124, true, (721253/1000000)⟩, ⟨123, true, (417849/1000000)⟩, ⟨49, true, (373607/1000000)⟩, ⟨27, true, (303811/1000000)⟩, ⟨23, true, (314817/1000000)⟩, ⟨167, false, (43883/125000)⟩, ⟨347, true, (68469/500000)⟩, ⟨279, false, (435751/1000000)⟩, ⟨567, true, (101433/1000000)⟩, ⟨146, false, (568523/1000000)⟩, ⟨346, true, (269141/1000000)⟩, ⟨579, true, (48957/500000)⟩, ⟨569, true, (11617/100000)⟩, ⟨679, true, (135187/1000000)⟩, ⟨127, false, (144097/250000)⟩, ⟨247, true, (196581/1000000)⟩, ⟨27, false, (506131/1000000)⟩, ⟨156, true, (246623/1000000)⟩, ⟨467, true, (124459/1000000)⟩, ⟨146, true, (438473/1000000)⟩, ⟨246, false, (163217/500000)⟩, ⟨234, true, (157161/500000)⟩, ⟨179, true, (44969/250000)⟩, ⟨279, true, (157279/1000000)⟩, ⟨129, true, (412363/1000000)⟩, ⟨127, true, (359611/1000000)⟩, ⟨14, true, (168787/500000)⟩, ⟨14, false, (572053/1000000)⟩, ⟨45, true, (158951/500000)⟩, ⟨25, true, (177431/500000)⟩, ⟨24, true, (488243/1000000)⟩, ⟨145, true, (4711/31250)⟩, ⟨17, true, (75787/500000)⟩, ⟨37, true, (245371/1000000)⟩, ⟨479, true, (24731/250000)⟩, ⟨246, true, (9489/50000)⟩, ⟨16, false, (3262/15625)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 25, 29, 30, 32, 33, 34, 37, 38, 43, 46, 47, 51, 53, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 58, [15, 23, 34], ⟨249, true, (28299/62500)⟩⟩, ⟨.polynomial 48, [64, 62, 18], ⟨125, true, (432623/1000000)⟩⟩, ⟨.polynomial 70, [56, 20, 10], ⟨456, true, (79723/250000)⟩⟩, ⟨.polynomial 50, [21, 37, 16], ⟨469, true, (35857/100000)⟩⟩, ⟨.polynomial 59, [73, 37, 7, 72, 54], ⟨67, true, (117843/1000000)⟩⟩, ⟨.polynomial 51, [9, 40, 74, 26, 54], ⟨236, true, (128953/1000000)⟩⟩, ⟨.polynomial 10, [36, 58, 73, 6, 33], ⟨247, true, (19663/100000)⟩⟩, ⟨.polynomial 53, [77, 65, 33, 8, 52], ⟨13, true, (205963/1000000)⟩⟩]
def state65 : List Endpoint := [⟨13, true, (205963/1000000)⟩, ⟨247, true, (19663/100000)⟩, ⟨236, true, (128953/1000000)⟩, ⟨67, true, (117843/1000000)⟩, ⟨469, true, (35857/100000)⟩, ⟨456, true, (79723/250000)⟩, ⟨125, true, (432623/1000000)⟩, ⟨249, true, (28299/62500)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 11, [8, 59, 32, 39, 51], ⟨149, true, (153981/1000000)⟩⟩, ⟨.polynomial 54, [70, 5, 68, 28, 48], ⟨246, true, (47567/250000)⟩⟩, ⟨.polynomial 54, [71, 6, 69, 29, 30], ⟨169, true, (113537/500000)⟩⟩, ⟨.polynomial 71, [63, 24, 29, 33, 16], ⟨479, true, (99581/1000000)⟩⟩, ⟨.polynomial 61, [11, 63, 36, 65, 53], ⟨259, true, (69893/500000)⟩⟩, ⟨.polynomial 14, [74, 46, 73, 5, 38, 81, 63], ⟨167, true, (43503/250000)⟩⟩, ⟨.polynomial 16, [35, 79, 72, 83, 14, 82, 61], ⟨46, true, (205729/1000000)⟩⟩, ⟨.polynomial 17, [36, 47, 73, 18, 16, 82, 60], ⟨37, true, (61451/250000)⟩⟩]
def state66 : List Endpoint := [⟨37, true, (61451/250000)⟩, ⟨46, true, (205729/1000000)⟩, ⟨167, true, (43503/250000)⟩, ⟨259, true, (69893/500000)⟩, ⟨479, true, (99581/1000000)⟩, ⟨169, true, (113537/500000)⟩, ⟨246, true, (47567/250000)⟩, ⟨149, true, (153981/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 19, [42, 78, 68, 45, 83, 14, 62], ⟨17, true, (75819/500000)⟩⟩, ⟨.polynomial 72, [45, 78, 14, 87, 2, 15, 62], ⟨56, true, (169111/1000000)⟩⟩, ⟨.polynomial 20, [3, 42, 14, 88, 20, 79, 63], ⟨69, true, (43619/250000)⟩⟩, ⟨.polynomial 65, [70, 12, 10, 81, 72, 44, 26], ⟨145, true, (75789/500000)⟩⟩, ⟨.polynomial 22, [20, 88, 46, 14, 90, 30, 69], ⟨136, true, (6143/31250)⟩⟩, ⟨.polynomial 67, [21, 32, 12, 83, 45, 75, 65], ⟨157, true, (140663/1000000)⟩⟩, ⟨.polynomial 55, [91, 90, 16], ⟨23, true, (314953/1000000)⟩⟩, ⟨.polynomial 24, [92, 8, 13], ⟨24, true, (488997/1000000)⟩⟩]
def state67 : List Endpoint := [⟨24, true, (488997/1000000)⟩, ⟨23, true, (314953/1000000)⟩, ⟨157, true, (140663/1000000)⟩, ⟨136, true, (6143/31250)⟩, ⟨145, true, (75789/500000)⟩, ⟨69, true, (43619/250000)⟩, ⟨56, true, (169111/1000000)⟩, ⟨17, true, (75819/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨24, true, (488997/1000000)⟩, ⟨23, true, (314953/1000000)⟩, ⟨157, true, (140663/1000000)⟩, ⟨136, true, (6143/31250)⟩, ⟨145, true, (75789/500000)⟩, ⟨69, true, (43619/250000)⟩, ⟨56, true, (169111/1000000)⟩, ⟨17, true, (75819/500000)⟩, ⟨37, true, (61451/250000)⟩, ⟨46, true, (205729/1000000)⟩, ⟨167, true, (43503/250000)⟩, ⟨259, true, (69893/500000)⟩, ⟨479, true, (99581/1000000)⟩, ⟨169, true, (113537/500000)⟩, ⟨246, true, (47567/250000)⟩, ⟨149, true, (153981/1000000)⟩, ⟨247, true, (19663/100000)⟩, ⟨236, true, (128953/1000000)⟩, ⟨67, true, (117843/1000000)⟩, ⟨125, true, (432623/1000000)⟩, ⟨347, true, (68469/500000)⟩, ⟨146, false, (568523/1000000)⟩, ⟨569, true, (11617/100000)⟩, ⟨679, true, (135187/1000000)⟩, ⟨127, false, (144097/250000)⟩, ⟨27, false, (506131/1000000)⟩, ⟨467, true, (124459/1000000)⟩, ⟨146, true, (438473/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 22, 30, 33, 36, 37, 38, 40, 42, 43, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.polynomial 25, [61, 6, 55], ⟨25, true, (355111/1000000)⟩⟩, ⟨.polynomial 62, [62, 19, 53], ⟨27, true, (303843/1000000)⟩⟩, ⟨.polynomial 26, [63, 7, 53], ⟨29, true, (90119/250000)⟩⟩, ⟨.polynomial 56, [12, 31, 24], ⟨14, false, (285781/500000)⟩⟩, ⟨.polynomial 27, [63, 11, 48], ⟨14, true, (168819/500000)⟩⟩, ⟨.polynomial 63, [19, 58, 32], ⟨124, true, (721741/1000000)⟩⟩, ⟨.polynomial 31, [59, 58, 16], ⟨127, true, (90003/250000)⟩⟩, ⟨.polynomial 32, [60, 58, 20], ⟨129, true, (206537/500000)⟩⟩]
def state68 : List Endpoint := [⟨129, true, (206537/500000)⟩, ⟨127, true, (90003/250000)⟩, ⟨124, true, (721741/1000000)⟩, ⟨14, true, (168819/500000)⟩, ⟨14, false, (285781/500000)⟩, ⟨29, true, (90119/250000)⟩, ⟨27, true, (303843/1000000)⟩, ⟨25, true, (355111/1000000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 73, [34, 20, 31], ⟨469, true, (359227/1000000)⟩⟩, ⟨.polynomial 64, [6, 34], ⟨79, true, (182129/1000000)⟩⟩, ⟨.polynomial 33, [5, 50], ⟨15, true, (21981/200000)⟩⟩, ⟨.polynomial 34, [4, 45], ⟨279, true, (78727/500000)⟩⟩, ⟨.polynomial 69, [4, 36], ⟨179, true, (11271/62500)⟩⟩, ⟨.polynomial 35, [14], ⟨234, true, (314953/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [56, 31, 74, 75, 12, 22], ⟨67, true, (58971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 2,4, true⟩, [57, 32, 75, 76, 56, 1], ⟨246, false, (326299/1000000)⟩⟩]
def state69 : List Endpoint := [⟨246, false, (326299/1000000)⟩, ⟨67, true, (58971/500000)⟩, ⟨234, true, (314953/1000000)⟩, ⟨179, true, (11271/62500)⟩, ⟨279, true, (78727/500000)⟩, ⟨15, true, (21981/200000)⟩, ⟨79, true, (182129/1000000)⟩, ⟨469, true, (359227/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [58, 33, 76, 77, 11, 10, 66], ⟨146, true, (438679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [59, 34, 77, 78, 76, 33, 37], ⟨467, true, (24933/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [60, 35, 78, 79, 7, 37, 65], ⟨156, true, (246641/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [60, 33, 28, 80, 20, 5], ⟨236, true, (64649/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 64, 27, 79, 20, 14], ⟨247, true, (197001/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [59, 67, 75, 0, 72, 12, 43], ⟨679, true, (67749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [59, 66, 15, 1, 33, 67, 65], ⟨579, true, (24491/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [57, 36, 74, 76, 9, 73, 71], ⟨346, true, (53913/200000)⟩⟩]
def state70 : List Endpoint := [⟨346, true, (53913/200000)⟩, ⟨579, true, (24491/250000)⟩, ⟨679, true, (67749/500000)⟩, ⟨247, true, (197001/1000000)⟩, ⟨236, true, (64649/500000)⟩, ⟨156, true, (246641/1000000)⟩, ⟨467, true, (24933/200000)⟩, ⟨146, true, (438679/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [58, 37, 75, 77, 61, 39], ⟨146, false, (4547/8000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [59, 38, 76, 78, 79, 27, 2], ⟨567, true, (101503/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,6, true⟩, [1, 36, 8, 70, 1], ⟨167, false, (35071/100000)⟩⟩, ⟨.polynomial 0, [88, 87, 7], ⟨23, true, (157649/500000)⟩⟩, ⟨.polynomial 44, [89, 13, 80], ⟨27, true, (151971/500000)⟩⟩, ⟨.polynomial 46, [88, 19, 41], ⟨49, true, (37471/100000)⟩⟩, ⟨.polynomial 47, [10, 83, 33], ⟨123, true, (209437/500000)⟩⟩, ⟨.polynomial 57, [45, 84, 14], ⟨124, true, (721947/1000000)⟩⟩]
def state71 : List Endpoint := [⟨124, true, (721947/1000000)⟩, ⟨123, true, (209437/500000)⟩, ⟨49, true, (37471/100000)⟩, ⟨27, true, (151971/500000)⟩, ⟨23, true, (157649/500000)⟩, ⟨167, false, (35071/100000)⟩, ⟨567, true, (101503/1000000)⟩, ⟨146, false, (4547/8000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨124, true, (721947/1000000)⟩, ⟨123, true, (209437/500000)⟩, ⟨49, true, (37471/100000)⟩, ⟨27, true, (151971/500000)⟩, ⟨23, true, (157649/500000)⟩, ⟨167, false, (35071/100000)⟩, ⟨567, true, (101503/1000000)⟩, ⟨146, false, (4547/8000)⟩, ⟨346, true, (53913/200000)⟩, ⟨579, true, (24491/250000)⟩, ⟨679, true, (67749/500000)⟩, ⟨247, true, (197001/1000000)⟩, ⟨156, true, (246641/1000000)⟩, ⟨467, true, (24933/200000)⟩, ⟨146, true, (438679/1000000)⟩, ⟨246, false, (326299/1000000)⟩, ⟨234, true, (314953/1000000)⟩, ⟨179, true, (11271/62500)⟩, ⟨279, true, (78727/500000)⟩, ⟨79, true, (182129/1000000)⟩, ⟨129, true, (206537/500000)⟩, ⟨127, true, (90003/250000)⟩, ⟨14, true, (168819/500000)⟩, ⟨14, false, (285781/500000)⟩, ⟨25, true, (355111/1000000)⟩, ⟨24, true, (488997/1000000)⟩, ⟨145, true, (75789/500000)⟩, ⟨37, true, (61451/250000)⟩, ⟨479, true, (99581/1000000)⟩, ⟨246, true, (47567/250000)⟩, ⟨16, false, (3262/15625)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨169, false, (194791/500000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 22, 24, 25, 27, 28, 31, 32, 36, 40, 44, 46, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 58, [11, 18, 28], ⟨249, true, (113509/250000)⟩⟩, ⟨.polynomial 48, [55, 53, 13], ⟨125, true, (432641/1000000)⟩⟩, ⟨.polynomial 70, [49, 15, 8], ⟨456, true, (4987/15625)⟩⟩, ⟨.polynomial 50, [16, 31, 13], ⟨469, true, (5621/15625)⟩⟩, ⟨.polynomial 59, [64, 31, 7, 63, 47], ⟨67, true, (29491/250000)⟩⟩, ⟨.polynomial 51, [9, 34, 65, 21, 47], ⟨236, true, (129393/1000000)⟩⟩, ⟨.polynomial 10, [31, 51, 64, 6, 29], ⟨247, true, (39407/200000)⟩⟩, ⟨.polynomial 53, [68, 56, 29, 8, 46], ⟨13, true, (51597/250000)⟩⟩]
def state72 : List Endpoint := [⟨13, true, (51597/250000)⟩, ⟨247, true, (39407/200000)⟩, ⟨236, true, (129393/1000000)⟩, ⟨67, true, (29491/250000)⟩, ⟨469, true, (5621/15625)⟩, ⟨456, true, (4987/15625)⟩, ⟨125, true, (432641/1000000)⟩, ⟨249, true, (113509/250000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 11, [8, 52, 28, 34, 45], ⟨149, true, (4831/31250)⟩⟩, ⟨.polynomial 54, [61, 5, 59, 23, 42], ⟨246, true, (190597/1000000)⟩⟩, ⟨.polynomial 54, [62, 6, 60, 24, 25], ⟨169, true, (113781/500000)⟩⟩, ⟨.polynomial 71, [56, 21, 24, 28, 16], ⟨479, true, (100033/1000000)⟩⟩, ⟨.polynomial 61, [11, 56, 32, 58, 47], ⟨259, true, (140103/1000000)⟩⟩, ⟨.polynomial 14, [65, 40, 64, 5, 34, 72, 56], ⟨167, true, (87141/500000)⟩⟩, ⟨.polynomial 16, [30, 70, 63, 74, 14, 73, 55], ⟨46, true, (51479/250000)⟩⟩, ⟨.polynomial 19, [37, 68, 60, 39, 73, 13, 55], ⟨17, true, (151683/1000000)⟩⟩]
def state73 : List Endpoint := [⟨17, true, (151683/1000000)⟩, ⟨46, true, (51479/250000)⟩, ⟨167, true, (87141/500000)⟩, ⟨259, true, (140103/1000000)⟩, ⟨479, true, (100033/1000000)⟩, ⟨169, true, (113781/500000)⟩, ⟨246, true, (190597/1000000)⟩, ⟨149, true, (4831/31250)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 20, [1, 36, 12, 77, 18, 68, 55], ⟨69, true, (43743/250000)⟩⟩, ⟨.polynomial 22, [17, 76, 39, 11, 78, 25, 59], ⟨136, true, (98477/500000)⟩⟩, ⟨.polynomial 67, [18, 27, 9, 71, 38, 65, 56], ⟨157, true, (70461/500000)⟩⟩, ⟨.polynomial 55, [79, 78, 13], ⟨23, true, (315393/1000000)⟩⟩, ⟨.polynomial 55, [63, 79, 14], ⟨26, false, (105507/500000)⟩⟩, ⟨.polynomial 24, [81, 6, 11], ⟨24, true, (489513/1000000)⟩⟩, ⟨.polynomial 62, [82, 17, 73], ⟨27, true, (75991/250000)⟩⟩, ⟨.polynomial 26, [83, 6, 73], ⟨29, true, (90243/250000)⟩⟩]
def state74 : List Endpoint := [⟨29, true, (90243/250000)⟩, ⟨27, true, (75991/250000)⟩, ⟨24, true, (489513/1000000)⟩, ⟨26, false, (105507/500000)⟩, ⟨23, true, (315393/1000000)⟩, ⟨157, true, (70461/500000)⟩, ⟨136, true, (98477/500000)⟩, ⟨69, true, (43743/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨29, true, (90243/250000)⟩, ⟨27, true, (75991/250000)⟩, ⟨24, true, (489513/1000000)⟩, ⟨26, false, (105507/500000)⟩, ⟨23, true, (315393/1000000)⟩, ⟨157, true, (70461/500000)⟩, ⟨136, true, (98477/500000)⟩, ⟨17, true, (151683/1000000)⟩, ⟨46, true, (51479/250000)⟩, ⟨167, true, (87141/500000)⟩, ⟨259, true, (140103/1000000)⟩, ⟨479, true, (100033/1000000)⟩, ⟨169, true, (113781/500000)⟩, ⟨246, true, (190597/1000000)⟩, ⟨247, true, (39407/200000)⟩, ⟨236, true, (129393/1000000)⟩, ⟨456, true, (4987/15625)⟩, ⟨146, false, (4547/8000)⟩, ⟨146, true, (438679/1000000)⟩, ⟨234, true, (314953/1000000)⟩, ⟨79, true, (182129/1000000)⟩, ⟨16, false, (3262/15625)⟩, ⟨458, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 18, 21, 31, 38, 40, 43, 54, 55, 56, 58, 60, 63, 66, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 56, [8, 21, 17], ⟨14, false, (571227/1000000)⟩⟩, ⟨.polynomial 27, [41, 8, 30], ⟨14, true, (337683/1000000)⟩⟩, ⟨.polynomial 28, [42, 22, 13], ⟨49, true, (187581/500000)⟩⟩, ⟨.polynomial 74, [22, 26, 35], ⟨248, true, (158953/1000000)⟩⟩, ⟨.polynomial 75, [19, 39, 10], ⟨123, true, (419347/1000000)⟩⟩, ⟨.polynomial 76, [19, 41, 36], ⟨245, true, (76607/200000)⟩⟩, ⟨.polynomial 77, [0, 2, 28], ⟨258, true, (73247/250000)⟩⟩, ⟨.polynomial 63, [20, 42, 25], ⟨124, true, (180569/250000)⟩⟩]
def state75 : List Endpoint := [⟨124, true, (180569/250000)⟩, ⟨258, true, (73247/250000)⟩, ⟨245, true, (76607/200000)⟩, ⟨123, true, (419347/1000000)⟩, ⟨248, true, (158953/1000000)⟩, ⟨49, true, (187581/500000)⟩, ⟨14, true, (337683/1000000)⟩, ⟨14, false, (571227/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 31, [43, 42, 17], ⟨127, true, (180141/500000)⟩⟩, ⟨.polynomial 32, [44, 42, 21], ⟨129, true, (206781/500000)⟩⟩, ⟨.polynomial 35, [14], ⟨234, true, (315393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 2,3, false⟩, [38, 24, 19, 53, 15, 0], ⟨236, true, (129629/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [11, 41, 19, 52, 16, 1, 7], ⟨237, true, (332317/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [12, 42, 20, 53, 15, 5], ⟨247, true, (24661/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [40, 43, 5, 0, 24, 44, 42], ⟨579, true, (97997/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [40, 27, 48, 50, 51, 20, 0], ⟨567, true, (2031/20000)⟩⟩]
def state76 : List Endpoint := [⟨567, true, (2031/20000)⟩, ⟨579, true, (97997/1000000)⟩, ⟨247, true, (24661/125000)⟩, ⟨237, true, (332317/1000000)⟩, ⟨236, true, (129629/1000000)⟩, ⟨234, true, (315393/1000000)⟩, ⟨129, true, (206781/500000)⟩, ⟨127, true, (180141/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-315393/1000000),[])]
def factor1 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-90243/250000),[])]
def factor2 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-187581/500000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-337683/1000000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-315393/1000000),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-419347/1000000),[])]
def factor9 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-73247/250000),[])]
def factor10 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-206781/500000),[])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((105507/500000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-129629/1000000),[])]
def factor15 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((247407/1000000),[])]
def factor16 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((10638/15625),[]), (1,[3, 6])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-113781/500000),[])]
def factor18 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-98477/500000),[])]
def factor20 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-75991/250000),[])]
def factor21 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-332317/1000000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]
def factor23 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-97997/1000000),[])]
def factor24 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-151683/1000000),[])]
def factor25 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-2031/20000),[])]
def factor27 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[2]),(-1,[4])]
def factor34 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[6]), (-1,[1])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (315393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((315393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (90243/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((90243/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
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
  · have he := hb (⟨49, true, (187581/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((187581/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (337683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((337683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨234, true, (315393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((315393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (419347/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((419347/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (73247/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((73247/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (206781/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((206781/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨26, false, (105507/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((105507/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (129629/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((129629/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨456, true, (4987/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((4987/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (113781/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((113781/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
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
  · have he := hb (⟨136, true, (98477/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((98477/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (75991/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((75991/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (332317/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((332317/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (97997/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((97997/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (151683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((151683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (2031/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((2031/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t5
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((83771/200000),(492821/1000000)), ((56519/200000),(328539/1000000)), ((807531/1000000),(21013/25000)), ((320217/500000),(740383/1000000)), ((807531/1000000),(21013/25000)), ((378269/500000),(193973/250000)), ((248823/1000000),(140963/500000)), ((48309/250000),(55899/200000)), ((329071/500000),(412371/500000)), ((538251/1000000),(683009/1000000)), ((418963/500000),1), ((3931/25000),(257189/1000000)), ((212771/500000),(458531/1000000)), ((245211/250000),1)]

def box0 : Box := [((83771/200000),(31657/55000)), ((12701/62500),(328539/1000000)), ((671461/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((350963/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((384887/1000000),(31657/55000)), ((398079/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(83771/200000)⟩, ⟨0,1,false,(328539/1000000)⟩, ⟨0,2,true,(671461/1000000)⟩, ⟨1,12,true,(384887/1000000)⟩, ⟨1,13,true,(665913/1000000)⟩, ⟨2,1,true,(12701/62500)⟩, ⟨2,5,true,(350963/500000)⟩, ⟨3,13,true,(398079/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((83771/200000),(134703/250000)), ((12701/62500),(328539/1000000)), ((170413/250000),(220/251)), ((468443/1000000),(220/251)), ((108983/200000),(220/251)), ((378269/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((271701/500000),1), ((13813/100000),(31657/55000)), ((212771/500000),(31657/55000)), ((398079/500000),1)]
def cutGroup1 : List Cut := [⟨4,0,false,(134703/250000)⟩, ⟨4,5,true,(378269/500000)⟩, ⟨5,4,true,(108983/200000)⟩, ⟨6,11,true,(13813/100000)⟩, ⟨7,3,true,(468443/1000000)⟩, ⟨8,2,true,(170413/250000)⟩, ⟨9,10,true,(271701/500000)⟩, ⟨10,12,true,(212771/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((83771/200000),(134703/250000)), ((12701/62500),(328539/1000000)), ((170413/250000),(437023/500000)), ((468443/1000000),(220/251)), ((807531/1000000),(220/251)), ((378269/500000),(79377/100000)), ((31/251),(183863/250000)), ((48309/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((418963/500000),1), ((13813/100000),(31657/55000)), ((212771/500000),(98901/200000)), ((245211/250000),1)]
def cutGroup2 : List Cut := [⟨11,2,false,(437023/500000)⟩, ⟨11,10,true,(418963/500000)⟩, ⟨12,4,true,(807531/1000000)⟩, ⟨12,5,false,(79377/100000)⟩, ⟨12,12,false,(98901/200000)⟩, ⟨12,13,true,(245211/250000)⟩, ⟨13,6,false,(183863/250000)⟩, ⟨14,7,true,(48309/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((83771/200000),(134703/250000)), ((12701/62500),(328539/1000000)), ((170413/250000),(437023/500000)), ((468443/1000000),(760403/1000000)), ((807531/1000000),(220/251)), ((378269/500000),(79377/100000)), ((31007/125000),(413143/1000000)), ((48309/250000),(343161/1000000)), ((89559/250000),(220/251)), ((31/251),(220/251)), ((418963/500000),1), ((13813/100000),(31657/55000)), ((212771/500000),(98901/200000)), ((245211/250000),1)]
def cutGroup3 : List Cut := [⟨15,7,false,(350323/500000)⟩, ⟨16,3,false,(760403/1000000)⟩, ⟨16,6,false,(499209/1000000)⟩, ⟨17,7,false,(108427/200000)⟩, ⟨18,6,true,(31007/125000)⟩, ⟨19,6,false,(413143/1000000)⟩, ⟨19,7,false,(343161/1000000)⟩, ⟨20,8,true,(89559/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((83771/200000),(134703/250000)), ((12701/62500),(328539/1000000)), ((170413/250000),(437023/500000)), ((468443/1000000),(760403/1000000)), ((807531/1000000),(220/251)), ((378269/500000),(79377/100000)), ((31007/125000),(193991/500000)), ((48309/250000),(343161/1000000)), ((133079/250000),(412371/500000)), ((495381/1000000),(683009/1000000)), ((418963/500000),1), ((13813/100000),(31657/55000)), ((212771/500000),(98901/200000)), ((245211/250000),1)]
def cutGroup4 : List Cut := [⟨21,9,true,(495381/1000000)⟩, ⟨22,8,false,(412371/500000)⟩, ⟨23,9,false,(782689/1000000)⟩, ⟨24,8,true,(404579/1000000)⟩, ⟨25,8,true,(415981/1000000)⟩, ⟨26,8,true,(133079/250000)⟩, ⟨27,9,false,(683009/1000000)⟩, ⟨28,6,false,(193991/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((83771/200000),(134703/250000)), ((56519/200000),(328539/1000000)), ((807531/1000000),(437023/500000)), ((468443/1000000),(740383/1000000)), ((807531/1000000),(220/251)), ((378269/500000),(79377/100000)), ((248823/1000000),(140963/500000)), ((48309/250000),(55899/200000)), ((329071/500000),(412371/500000)), ((538251/1000000),(683009/1000000)), ((418963/500000),1), ((13813/100000),(31657/55000)), ((212771/500000),(98901/200000)), ((245211/250000),1)]
def cutGroup5 : List Cut := [⟨28,7,false,(55899/200000)⟩, ⟨29,6,true,(248823/1000000)⟩, ⟨30,1,true,(56519/200000)⟩, ⟨30,6,false,(140963/500000)⟩, ⟨31,3,false,(740383/1000000)⟩, ⟨31,9,true,(538251/1000000)⟩, ⟨32,8,true,(329071/500000)⟩, ⟨33,2,true,(807531/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((83771/200000),(134703/250000)), ((56519/200000),(328539/1000000)), ((807531/1000000),(21013/25000)), ((320217/500000),(740383/1000000)), ((807531/1000000),(21013/25000)), ((378269/500000),(193973/250000)), ((248823/1000000),(140963/500000)), ((48309/250000),(55899/200000)), ((329071/500000),(412371/500000)), ((538251/1000000),(683009/1000000)), ((418963/500000),1), ((3931/25000),(257189/1000000)), ((212771/500000),(458531/1000000)), ((245211/250000),1)]
def cutGroup6 : List Cut := [⟨33,4,false,(437023/500000)⟩, ⟨34,11,true,(3931/25000)⟩, ⟨35,2,false,(21013/25000)⟩, ⟨35,3,true,(320217/500000)⟩, ⟨35,11,false,(257189/1000000)⟩, ⟨36,4,false,(21013/25000)⟩, ⟨37,5,false,(193973/250000)⟩, ⟨37,12,false,(458531/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨38,0,false,(492821/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor39.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor39 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hEHQ hACP hBFP hBHP hBPS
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
  exact coordinate_false p hs hstate76

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rpmpmm
