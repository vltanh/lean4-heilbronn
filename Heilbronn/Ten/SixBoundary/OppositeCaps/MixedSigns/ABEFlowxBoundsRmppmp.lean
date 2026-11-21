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

/-! The scalar contradiction of the AB/EF route BoundsRmppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRmppmp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (4,6,9) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (6,9,3) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨459, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨27, false, (514555822101/759275000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,9) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((27134527/55220000))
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
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (514555822101/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((514555822101/759275000000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C8

namespace C9
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C9

namespace C10
def terms : SignedPoly := earSupportTerms (1,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (-1,[256, 34]), (1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C9.terms (by
      have h := p.upper_area.1
      norm_num [C9.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 1 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 8 4 5 0 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,4,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,4,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,0) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,0) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [54, 36, 52, 38, 3], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 1, [52, 27, 51, 30, 2], ⟨247, true, (22731/200000)⟩⟩, ⟨.polynomial 2, [40, 30, 38, 32, 7], ⟨148, true, (22731/200000)⟩⟩, ⟨.polynomial 3, [68, 33, 63, 41, 7], ⟨14, true, (66921/500000)⟩⟩, ⟨.polynomial 4, [69, 26, 61, 39, 6], ⟨15, true, (11851/125000)⟩⟩, ⟨.polynomial 4, [70, 27, 62, 40, 17], ⟨139, true, (99119/1000000)⟩⟩, ⟨.polynomial 5, [54, 0, 47, 41, 52, 39, 17], ⟨569, true, (56543/500000)⟩⟩, ⟨.polynomial 6, [5, 54, 36], ⟨245, true, (59931/200000)⟩⟩]
def state0 : List Endpoint := [⟨245, true, (59931/200000)⟩, ⟨569, true, (56543/500000)⟩, ⟨139, true, (99119/1000000)⟩, ⟨15, true, (11851/125000)⟩, ⟨14, true, (66921/500000)⟩, ⟨148, true, (22731/200000)⟩, ⟨247, true, (22731/200000)⟩, ⟨234, true, (11851/125000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [56, 49, 1], ⟨259, true, (149543/500000)⟩⟩, ⟨.polynomial 8, [75, 23], ⟨58, true, (185623/1000000)⟩⟩, ⟨.polynomial 9, [40], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [28, 54, 67, 78, 74, 63, 42], ⟨368, true, (29631/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [28, 54, 67, 79, 73, 10, 36], ⟨467, true, (96337/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [29, 55, 68, 80, 71, 57, 33], ⟨167, true, (123053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [28, 2, 69, 78, 80, 4], ⟨56, true, (98567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [29, 3, 70, 79, 11, 53, 12], ⟨146, true, (168023/1000000)⟩⟩]
def state1 : List Endpoint := [⟨146, true, (168023/1000000)⟩, ⟨56, true, (98567/1000000)⟩, ⟨167, true, (123053/1000000)⟩, ⟨467, true, (96337/1000000)⟩, ⟨368, true, (29631/250000)⟩, ⟨134, false, (721/1000)⟩, ⟨58, true, (185623/1000000)⟩, ⟨259, true, (149543/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [29, 45, 75, 77, 35, 34], ⟨27, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,1, false⟩, [30, 46, 76, 78, 85, 25, 24], ⟨127, false, (370407/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [31, 47, 77, 79, 81, 54, 52], ⟨378, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [29, 51, 60, 72, 87, 84, 76], ⟨16, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [28, 4, 65, 69, 11, 47, 42], ⟨569, true, (66253/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,5, true⟩, [27, 0, 62, 69, 30, 21], ⟨456, false, (2321/4000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [4, 8, 65, 67, 21, 60, 59], ⟨346, true, (26981/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [24, 46, 49, 52, 85, 8, 3], ⟨67, true, (97611/1000000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (97611/1000000)⟩, ⟨346, true, (26981/200000)⟩, ⟨456, false, (2321/4000)⟩, ⟨569, true, (66253/500000)⟩, ⟨16, true, (28993/250000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨127, false, (370407/500000)⟩, ⟨27, false, (597/1000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [25, 47, 50, 53, 16, 74], ⟨247, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [26, 48, 51, 54, 33, 32], ⟨127, false, (72887/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [4, 47, 13, 55, 22, 21, 6], ⟨17, true, (13057/125000)⟩⟩, ⟨.polynomial 10, [62, 30], ⟨158, true, (197491/1000000)⟩⟩, ⟨.polynomial 11, [92, 90, 5], ⟨34, true, (64181/200000)⟩⟩, ⟨.polynomial 12, [93, 9, 62], ⟨13, true, (75493/250000)⟩⟩, ⟨.polynomial 13, [94, 85, 18], ⟨38, true, (76131/250000)⟩⟩, ⟨.polynomial 14, [6, 78, 60], ⟨245, true, (18937/62500)⟩⟩]
def state3 : List Endpoint := [⟨245, true, (18937/62500)⟩, ⟨38, true, (76131/250000)⟩, ⟨13, true, (75493/250000)⟩, ⟨34, true, (64181/200000)⟩, ⟨158, true, (197491/1000000)⟩, ⟨17, true, (13057/125000)⟩, ⟨127, false, (72887/100000)⟩, ⟨247, true, (1828/15625)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨245, true, (18937/62500)⟩, ⟨38, true, (76131/250000)⟩, ⟨13, true, (75493/250000)⟩, ⟨34, true, (64181/200000)⟩, ⟨158, true, (197491/1000000)⟩, ⟨17, true, (13057/125000)⟩, ⟨127, false, (72887/100000)⟩, ⟨67, true, (97611/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨569, true, (66253/500000)⟩, ⟨16, true, (28993/250000)⟩, ⟨378, true, (118069/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨167, true, (123053/1000000)⟩, ⟨467, true, (96337/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨148, true, (22731/200000)⟩, ⟨234, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 15, 18, 19, 21, 27, 29, 31, 33, 34, 36, 40, 42, 45, 46, 47, 48, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 82, 84, 85, 86, 87, 89, 91, 93, 94, 96, 99, 100, 101] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 15, [52, 47, 9], ⟨259, true, (159253/500000)⟩⟩, ⟨.polynomial 16, [51, 50, 14], ⟨127, true, (309053/1000000)⟩⟩, ⟨.polynomial 17, [38, 16, 31], ⟨456, true, (282337/1000000)⟩⟩, ⟨.polynomial 1, [3, 37, 56, 39, 22], ⟨247, true, (117531/1000000)⟩⟩, ⟨.polynomial 3, [6, 41, 20, 48, 25], ⟨14, true, (142029/1000000)⟩⟩, ⟨.polynomial 4, [7, 35, 63, 46, 25], ⟨15, true, (6119/62500)⟩⟩, ⟨.polynomial 18, [6, 68, 3, 71, 58, 9, 32], ⟨246, true, (19231/200000)⟩⟩, ⟨.polynomial 19, [52, 17, 44, 69, 48, 68, 22], ⟨56, true, (110597/1000000)⟩⟩]
def state4 : List Endpoint := [⟨56, true, (110597/1000000)⟩, ⟨246, true, (19231/200000)⟩, ⟨15, true, (6119/62500)⟩, ⟨14, true, (142029/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨456, true, (282337/1000000)⟩, ⟨127, true, (309053/1000000)⟩, ⟨259, true, (159253/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 6, [4, 59, 44], ⟨245, true, (303531/1000000)⟩⟩, ⟨.polynomial 20, [55, 21], ⟨79, true, (116181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [22, 59, 17, 73, 11, 64, 21], ⟨368, true, (2029/15625)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [38, 59, 68, 74, 71, 7, 43], ⟨467, true, (96963/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [39, 60, 69, 75, 17, 10, 40], ⟨167, true, (129759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [38, 2, 70, 75, 8, 57, 30], ⟨146, true, (42567/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [38, 50, 73, 74, 15, 56, 54], ⟨378, true, (121509/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [38, 53, 62, 70, 79, 17, 73], ⟨16, true, (118809/1000000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (118809/1000000)⟩, ⟨378, true, (121509/1000000)⟩, ⟨146, true, (42567/250000)⟩, ⟨167, true, (129759/1000000)⟩, ⟨467, true, (96963/1000000)⟩, ⟨368, true, (2029/15625)⟩, ⟨79, true, (116181/1000000)⟩, ⟨245, true, (303531/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [38, 2, 66, 9, 15, 51, 46], ⟨569, true, (68403/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [23, 4, 66, 67, 35, 61, 60], ⟨346, true, (135609/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 49, 52, 54, 79, 10, 2], ⟨67, true, (100013/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [38, 50, 53, 55, 10, 72], ⟨247, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [28, 49, 8, 56, 15, 14, 4], ⟨17, true, (54163/500000)⟩⟩, ⟨.polynomial 21, [22, 47], ⟨358, true, (97693/1000000)⟩⟩, ⟨.polynomial 11, [84, 83, 4], ⟨34, true, (321609/1000000)⟩⟩, ⟨.polynomial 12, [85, 7, 62], ⟨13, true, (304809/1000000)⟩⟩]
def state6 : List Endpoint := [⟨13, true, (304809/1000000)⟩, ⟨34, true, (321609/1000000)⟩, ⟨358, true, (97693/1000000)⟩, ⟨17, true, (54163/500000)⟩, ⟨247, true, (58809/500000)⟩, ⟨67, true, (100013/1000000)⟩, ⟨346, true, (135609/1000000)⟩, ⟨569, true, (68403/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 13, [86, 81, 13], ⟨38, true, (19741/62500)⟩⟩, ⟨.polynomial 14, [5, 76, 61], ⟨245, true, (151809/500000)⟩⟩, ⟨.polynomial 15, [78, 73, 9], ⟨259, true, (161403/500000)⟩⟩, ⟨.polynomial 16, [77, 76, 14], ⟨127, true, (315759/1000000)⟩⟩, ⟨.polynomial 17, [64, 16, 57], ⟨456, true, (282963/1000000)⟩⟩, ⟨.polynomial 1, [3, 63, 82, 65, 48], ⟨247, true, (1838/15625)⟩⟩, ⟨.polynomial 3, [6, 67, 24, 74, 51], ⟨14, true, (9027/62500)⟩⟩, ⟨.polynomial 4, [7, 61, 89, 72, 51], ⟨15, true, (98287/1000000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (98287/1000000)⟩, ⟨14, true, (9027/62500)⟩, ⟨247, true, (1838/15625)⟩, ⟨456, true, (282963/1000000)⟩, ⟨127, true, (315759/1000000)⟩, ⟨259, true, (161403/500000)⟩, ⟨245, true, (151809/500000)⟩, ⟨38, true, (19741/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 18, [6, 94, 3, 97, 84, 9, 58], ⟨246, true, (96363/1000000)⟩⟩, ⟨.polynomial 19, [78, 17, 70, 95, 74, 94, 48], ⟨56, true, (111083/1000000)⟩⟩, ⟨.polynomial 6, [4, 85, 70], ⟨245, true, (18977/62500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [47, 84, 16, 98, 10, 89, 20], ⟨368, true, (132157/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 84, 93, 99, 96, 6, 68], ⟨467, true, (96979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [64, 85, 94, 100, 16, 9, 65], ⟨167, true, (32867/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [63, 2, 95, 100, 7, 82, 55], ⟨146, true, (170933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [64, 3, 96, 101, 7, 80, 43], ⟨156, true, (16701/100000)⟩⟩]
def state8 : List Endpoint := [⟨156, true, (16701/100000)⟩, ⟨146, true, (170933/1000000)⟩, ⟨167, true, (32867/250000)⟩, ⟨467, true, (96979/1000000)⟩, ⟨368, true, (132157/1000000)⟩, ⟨245, true, (18977/62500)⟩, ⟨56, true, (111083/1000000)⟩, ⟨246, true, (96363/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨156, true, (16701/100000)⟩, ⟨146, true, (170933/1000000)⟩, ⟨167, true, (32867/250000)⟩, ⟨467, true, (96979/1000000)⟩, ⟨368, true, (132157/1000000)⟩, ⟨245, true, (18977/62500)⟩, ⟨56, true, (111083/1000000)⟩, ⟨246, true, (96363/1000000)⟩, ⟨15, true, (98287/1000000)⟩, ⟨14, true, (9027/62500)⟩, ⟨259, true, (161403/500000)⟩, ⟨38, true, (19741/62500)⟩, ⟨13, true, (304809/1000000)⟩, ⟨358, true, (97693/1000000)⟩, ⟨79, true, (116181/1000000)⟩, ⟨127, false, (72887/100000)⟩, ⟨456, false, (2321/4000)⟩, ⟨27, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨234, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 18, 30, 46, 48, 52, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [26, 38, 60, 61, 11, 43, 13], ⟨378, true, (123669/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [26, 41, 49, 57, 66, 13, 60], ⟨16, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [26, 3, 53, 9, 12, 39, 34], ⟨569, true, (17227/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [18, 5, 53, 54, 23, 48, 47], ⟨346, true, (135613/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [25, 37, 40, 42, 66, 10, 2], ⟨67, true, (25037/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [26, 38, 41, 43, 10, 59], ⟨247, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [22, 37, 9, 44, 15, 14, 4], ⟨17, true, (27257/250000)⟩⟩, ⟨.polynomial 21, [18, 35], ⟨358, true, (101329/1000000)⟩⟩]
def state9 : List Endpoint := [⟨358, true, (101329/1000000)⟩, ⟨17, true, (27257/250000)⟩, ⟨247, true, (23527/200000)⟩, ⟨67, true, (25037/250000)⟩, ⟨346, true, (135613/1000000)⟩, ⟨569, true, (17227/125000)⟩, ⟨16, true, (2979/25000)⟩, ⟨378, true, (123669/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 11, [71, 70, 4], ⟨34, true, (321613/1000000)⟩⟩, ⟨.polynomial 12, [72, 7, 50], ⟨13, true, (7629/25000)⟩⟩, ⟨.polynomial 13, [73, 68, 14], ⟨38, true, (318157/1000000)⟩⟩, ⟨.polynomial 14, [5, 63, 49], ⟨245, true, (60727/200000)⟩⟩, ⟨.polynomial 22, [65, 63, 12], ⟨125, true, (35301/100000)⟩⟩, ⟨.polynomial 15, [66, 61, 10], ⟨259, true, (40477/125000)⟩⟩, ⟨.polynomial 16, [65, 64, 16], ⟨127, true, (79367/250000)⟩⟩, ⟨.polynomial 17, [53, 18, 46], ⟨456, true, (282979/1000000)⟩⟩]
def state10 : List Endpoint := [⟨456, true, (282979/1000000)⟩, ⟨127, true, (79367/250000)⟩, ⟨259, true, (40477/125000)⟩, ⟨125, true, (35301/100000)⟩, ⟨245, true, (60727/200000)⟩, ⟨38, true, (318157/1000000)⟩, ⟨13, true, (7629/25000)⟩, ⟨34, true, (321613/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 23, [36, 3, 73, 4, 40], ⟨235, true, (26967/200000)⟩⟩, ⟨.polynomial 3, [7, 56, 25, 62, 40], ⟨14, true, (144729/1000000)⟩⟩, ⟨.polynomial 4, [8, 50, 77, 60, 40], ⟨15, true, (49167/500000)⟩⟩, ⟨.polynomial 18, [7, 82, 3, 85, 72, 10, 47], ⟨246, true, (96367/1000000)⟩⟩, ⟨.polynomial 19, [66, 18, 59, 83, 62, 82, 38], ⟨56, true, (13893/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [38, 71, 16, 85, 10, 76, 20], ⟨368, true, (33213/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 71, 80, 86, 83, 16, 56], ⟨467, true, (4849/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [52, 72, 81, 87, 16, 8, 53], ⟨167, true, (65929/500000)⟩⟩]
def state11 : List Endpoint := [⟨167, true, (65929/500000)⟩, ⟨467, true, (4849/50000)⟩, ⟨368, true, (33213/250000)⟩, ⟨56, true, (13893/125000)⟩, ⟨246, true, (96367/1000000)⟩, ⟨15, true, (49167/500000)⟩, ⟨14, true, (144729/1000000)⟩, ⟨235, true, (26967/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [51, 2, 82, 87, 6, 69, 43], ⟨146, true, (171039/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [51, 63, 85, 86, 14, 68, 17], ⟨378, true, (124469/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [51, 66, 74, 82, 91, 16, 85], ⟨16, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [51, 2, 78, 7, 13, 64, 59], ⟨569, true, (138041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [49, 61, 64, 66, 90, 7, 1], ⟨67, true, (20033/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [50, 62, 65, 67, 49, 12, 86], ⟨237, true, (32759/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [46, 61, 7, 68, 12, 11, 3], ⟨17, true, (54557/500000)⟩⟩, ⟨.polynomial 21, [20, 59], ⟨358, true, (102067/1000000)⟩⟩]
def state12 : List Endpoint := [⟨358, true, (102067/1000000)⟩, ⟨17, true, (54557/500000)⟩, ⟨237, true, (32759/250000)⟩, ⟨67, true, (20033/200000)⟩, ⟨569, true, (138041/1000000)⟩, ⟨16, true, (119203/1000000)⟩, ⟨378, true, (124469/1000000)⟩, ⟨146, true, (171039/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨358, true, (102067/1000000)⟩, ⟨17, true, (54557/500000)⟩, ⟨237, true, (32759/250000)⟩, ⟨67, true, (20033/200000)⟩, ⟨569, true, (138041/1000000)⟩, ⟨16, true, (119203/1000000)⟩, ⟨378, true, (124469/1000000)⟩, ⟨167, true, (65929/500000)⟩, ⟨467, true, (4849/50000)⟩, ⟨368, true, (33213/250000)⟩, ⟨246, true, (96367/1000000)⟩, ⟨15, true, (49167/500000)⟩, ⟨79, true, (116181/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨27, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 46, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 12, [56, 5, 36], ⟨13, true, (305203/1000000)⟩⟩, ⟨.polynomial 13, [57, 52, 10], ⟨38, true, (79713/250000)⟩⟩, ⟨.polynomial 15, [49, 44, 6], ⟨259, true, (324041/1000000)⟩⟩, ⟨.polynomial 16, [48, 47, 10], ⟨127, true, (158929/500000)⟩⟩, ⟨.polynomial 3, [3, 38, 15, 43, 23], ⟨14, true, (28953/200000)⟩⟩, ⟨.polynomial 4, [4, 33, 57, 42, 23], ⟨15, true, (4917/50000)⟩⟩, ⟨.polynomial 19, [46, 11, 40, 62, 43, 61, 21], ⟨56, true, (111151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [21, 51, 10, 64, 5, 55, 13], ⟨368, true, (26617/200000)⟩⟩]
def state13 : List Endpoint := [⟨368, true, (26617/200000)⟩, ⟨56, true, (111151/1000000)⟩, ⟨15, true, (4917/50000)⟩, ⟨14, true, (28953/200000)⟩, ⟨127, true, (158929/500000)⟩, ⟨259, true, (324041/1000000)⟩, ⟨38, true, (79713/250000)⟩, ⟨13, true, (305203/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [33, 51, 59, 65, 9, 4, 34], ⟨167, true, (26387/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [32, 1, 60, 65, 4, 48, 25], ⟨146, true, (171059/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [32, 43, 63, 64, 8, 48, 10], ⟨378, true, (62331/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [32, 46, 53, 60, 69, 10, 63], ⟨16, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [32, 2, 57, 22, 9, 44, 40], ⟨569, true, (13809/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 42, 44, 46, 68, 6, 1], ⟨67, true, (100167/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [27, 41, 22, 47, 9, 8, 2], ⟨17, true, (873/8000)⟩⟩, ⟨.polynomial 21, [13, 39], ⟨358, true, (10229/100000)⟩⟩]
def state14 : List Endpoint := [⟨358, true, (10229/100000)⟩, ⟨17, true, (873/8000)⟩, ⟨67, true, (100167/1000000)⟩, ⟨569, true, (13809/100000)⟩, ⟨16, true, (14901/125000)⟩, ⟨378, true, (62331/500000)⟩, ⟨146, true, (171059/1000000)⟩, ⟨167, true, (26387/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 12, [72, 4, 52], ⟨13, true, (38151/125000)⟩⟩, ⟨.polynomial 13, [73, 68, 9], ⟨38, true, (63817/200000)⟩⟩, ⟨.polynomial 15, [65, 60, 5], ⟨259, true, (32409/100000)⟩⟩, ⟨.polynomial 16, [64, 63, 10], ⟨127, true, (63587/200000)⟩⟩, ⟨.polynomial 3, [3, 54, 14, 59, 39], ⟨14, true, (14477/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [35, 65, 7, 78, 3, 69, 10], ⟨368, true, (133151/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [47, 65, 73, 79, 7, 2, 48], ⟨167, true, (131949/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [46, 1, 74, 79, 2, 62, 39], ⟨146, true, (21383/125000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (21383/125000)⟩, ⟨167, true, (131949/1000000)⟩, ⟨368, true, (133151/1000000)⟩, ⟨14, true, (14477/100000)⟩, ⟨127, true, (63587/200000)⟩, ⟨259, true, (32409/100000)⟩, ⟨38, true, (63817/200000)⟩, ⟨13, true, (38151/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [46, 57, 77, 78, 6, 62, 8], ⟨378, true, (31181/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [46, 60, 67, 74, 83, 8, 77], ⟨16, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [46, 2, 71, 36, 7, 58, 54], ⟨569, true, (138101/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [40, 54, 35, 60, 6, 21, 1], ⟨17, true, (54563/500000)⟩⟩, ⟨.polynomial 21, [10, 52], ⟨358, true, (20473/200000)⟩⟩, ⟨.polynomial 12, [85, 3, 65], ⟨13, true, (305209/1000000)⟩⟩, ⟨.polynomial 13, [86, 81, 8], ⟨38, true, (319151/1000000)⟩⟩, ⟨.polynomial 15, [78, 73, 4], ⟨259, true, (324101/1000000)⟩⟩]
def state16 : List Endpoint := [⟨259, true, (324101/1000000)⟩, ⟨38, true, (319151/1000000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨358, true, (20473/200000)⟩, ⟨17, true, (54563/500000)⟩, ⟨569, true, (138101/1000000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨378, true, (31181/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨259, true, (324101/1000000)⟩, ⟨38, true, (319151/1000000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨358, true, (20473/200000)⟩, ⟨17, true, (54563/500000)⟩, ⟨16, true, (119209/1000000)⟩, ⟨378, true, (31181/250000)⟩, ⟨167, true, (131949/1000000)⟩, ⟨14, true, (14477/100000)⟩, ⟨67, true, (100167/1000000)⟩, ⟨237, true, (32759/250000)⟩, ⟨467, true, (4849/50000)⟩, ⟨246, true, (96367/1000000)⟩, ⟨79, true, (116181/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨27, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨148, true, (22731/200000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨178, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 6, 7, 9, 11, 18, 34, 40, 42, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 16, [41, 40, 7], ⟨127, true, (317949/1000000)⟩⟩, ⟨.polynomial 4, [3, 28, 49, 35, 19], ⟨15, true, (98341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [17, 42, 11, 54, 3, 46, 8], ⟨368, true, (133171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [27, 42, 50, 55, 7, 2, 28], ⟨167, true, (131951/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [26, 1, 51, 55, 12, 40, 21], ⟨146, true, (34213/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [26, 36, 54, 55, 6, 40, 8], ⟨378, true, (124743/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [26, 1, 47, 18, 6, 36, 33], ⟨569, true, (138103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [21, 33, 18, 38, 15, 5, 12], ⟨17, true, (109127/1000000)⟩⟩]
def state17 : List Endpoint := [⟨17, true, (109127/1000000)⟩, ⟨569, true, (138103/1000000)⟩, ⟨378, true, (124743/1000000)⟩, ⟨146, true, (34213/200000)⟩, ⟨167, true, (131951/1000000)⟩, ⟨368, true, (133171/1000000)⟩, ⟨15, true, (98341/1000000)⟩, ⟨127, true, (317949/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 21, [9, 31], ⟨358, true, (51193/500000)⟩⟩, ⟨.polynomial 13, [60, 56, 6], ⟨38, true, (319171/1000000)⟩⟩, ⟨.polynomial 15, [53, 48, 3], ⟨259, true, (324103/1000000)⟩⟩, ⟨.polynomial 16, [52, 51, 7], ⟨127, true, (317951/1000000)⟩⟩, ⟨.polynomial 3, [14, 44, 10, 48, 31], ⟨14, true, (144771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [28, 53, 22, 65, 3, 57, 7], ⟨368, true, (133177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,7, true⟩, [38, 53, 61, 66, 6, 2, 39], ⟨167, true, (8247/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,1, false⟩, [37, 1, 62, 66, 2, 51, 32], ⟨146, true, (85533/500000)⟩⟩]
def state18 : List Endpoint := [⟨146, true, (85533/500000)⟩, ⟨167, true, (8247/62500)⟩, ⟨368, true, (133177/1000000)⟩, ⟨14, true, (144771/1000000)⟩, ⟨127, true, (317951/1000000)⟩, ⟨259, true, (324103/1000000)⟩, ⟨38, true, (319171/1000000)⟩, ⟨358, true, (51193/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [37, 47, 65, 66, 6, 51, 7], ⟨378, true, (31187/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [37, 1, 58, 29, 6, 47, 44], ⟨569, true, (17263/125000)⟩⟩, ⟨.polynomial 13, [69, 65, 4], ⟨38, true, (319177/1000000)⟩⟩, ⟨.polynomial 15, [62, 57, 1], ⟨259, true, (40513/125000)⟩⟩, ⟨.polynomial 16, [61, 60, 5], ⟨127, true, (4968/15625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [36, 61, 30, 73, 2, 65, 4], ⟨368, true, (133179/1000000)⟩⟩, ⟨.polynomial 13, [73, 69, 0], ⟨38, true, (319179/1000000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (319179/1000000)⟩, ⟨368, true, (133179/1000000)⟩, ⟨127, true, (4968/15625)⟩, ⟨259, true, (40513/125000)⟩, ⟨38, true, (319177/1000000)⟩, ⟨569, true, (17263/125000)⟩, ⟨378, true, (31187/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-305209/1000000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-40513/125000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-119209/1000000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-32759/250000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-109127/1000000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-116181/1000000),[])]
def factor15 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-4968/15625),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-279/1000),[])]
def factor19 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor20 : Polynomial := [(-1,[6]), (1,[1])]
def factor21 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor23 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-319179/1000000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor27 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
def factor36 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (2,4,5,9) [6, 7] false
end CoordinateRelation39
def factor39 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 13]), (-1,[1, 13]), (-1,[12])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state19, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (40513/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((40513/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (32759/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((32759/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (109127/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((109127/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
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
  · have he := hb (⟨79, true, (116181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((116181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (4968/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((4968/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (319179/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((319179/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,9) [6, 7] false (by decide +kernel)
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

def terminalBox : Box := [((154377/1000000),(16419/31250)), ((296917/1000000),(276763/500000)), ((293331/500000),(172699/200000)), ((264549/500000),(83567/100000)), ((508139/1000000),(172699/200000)), ((573063/1000000),(436699/500000)), ((296917/1000000),(276763/500000)), ((81023/500000),(92083/200000)), ((499973/1000000),(220/251)), ((607327/1000000),(220/251)), ((383217/500000),1), ((154377/1000000),(31657/55000)), ((64671/500000),(522803/1000000)), ((14603/20000),1)]

def box0 : Box := [((31/251),(528279/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((471721/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(552391/1000000)), ((81533/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(528279/1000000)⟩, ⟨0,5,true,(471721/1000000)⟩, ⟨1,1,false,(558181/1000000)⟩, ⟨1,2,true,(441819/1000000)⟩, ⟨2,12,false,(552391/1000000)⟩, ⟨3,10,true,(39161/62500)⟩, ⟨4,13,true,(538591/1000000)⟩, ⟨5,13,true,(81533/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(528279/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((471721/1000000),(220/251)), ((163963/1000000),(161721/250000)), ((31/251),(465879/1000000)), ((5797/40000),(220/251)), ((26163/50000),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(552391/1000000)), ((81533/125000),1)]
def cutGroup1 : List Cut := [⟨6,6,true,(79157/500000)⟩, ⟨7,6,false,(161721/250000)⟩, ⟨7,7,false,(153019/250000)⟩, ⟨8,9,true,(174021/1000000)⟩, ⟨9,8,true,(5797/40000)⟩, ⟨10,9,true,(26163/50000)⟩, ⟨11,7,false,(465879/1000000)⟩, ⟨12,6,true,(163963/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(528279/1000000)), ((43301/200000),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((471721/1000000),(220/251)), ((43301/200000),(613477/1000000)), ((31/251),(465879/1000000)), ((419561/1000000),(220/251)), ((26163/50000),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(552391/1000000)), ((81533/125000),1)]
def cutGroup2 : List Cut := [⟨13,6,true,(43301/200000)⟩, ⟨14,8,true,(2361/12500)⟩, ⟨15,8,true,(195063/1000000)⟩, ⟨16,8,true,(373961/1000000)⟩, ⟨17,6,false,(613477/1000000)⟩, ⟨18,8,true,(401817/1000000)⟩, ⟨19,8,true,(419561/1000000)⟩, ⟨20,1,true,(43301/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((140911/1000000),(528279/1000000)), ((43301/200000),(558181/1000000)), ((21711/40000),(218301/250000)), ((94959/200000),(220/251)), ((23343/55000),(220/251)), ((21711/40000),(220/251)), ((43301/200000),(558181/1000000)), ((31/251),(465879/1000000)), ((419561/1000000),(220/251)), ((26163/50000),(220/251)), ((39161/62500),1), ((35759/250000),(31657/55000)), ((12643/100000),(552391/1000000)), ((81533/125000),1)]
def cutGroup3 : List Cut := [⟨20,6,false,(558181/1000000)⟩, ⟨21,3,true,(94959/200000)⟩, ⟨22,2,true,(21711/40000)⟩, ⟨22,5,true,(21711/40000)⟩, ⟨23,0,true,(140911/1000000)⟩, ⟨24,11,true,(35759/250000)⟩, ⟨25,12,true,(12643/100000)⟩, ⟨3,2,false,(218301/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((140911/1000000),(528279/1000000)), ((43301/200000),(558181/1000000)), ((21711/40000),(218301/250000)), ((94959/200000),(435567/500000)), ((23343/55000),(220/251)), ((21711/40000),(876011/1000000)), ((43301/200000),(558181/1000000)), ((156347/1000000),(461683/1000000)), ((419561/1000000),(220/251)), ((57619/100000),(220/251)), ((361747/500000),1), ((35759/250000),(31657/55000)), ((12643/100000),(552391/1000000)), ((44677/62500),1)]
def cutGroup4 : List Cut := [⟨3,10,true,(361747/500000)⟩, ⟨26,3,false,(435567/500000)⟩, ⟨5,5,false,(876011/1000000)⟩, ⟨5,13,true,(44677/62500)⟩, ⟨27,7,true,(141617/1000000)⟩, ⟨10,9,true,(57619/100000)⟩, ⟨28,7,true,(156347/1000000)⟩, ⟨11,7,false,(461683/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((141617/1000000),(528279/1000000)), ((43301/200000),(558181/1000000)), ((21711/40000),(87227/100000)), ((94959/200000),(435567/500000)), ((23343/55000),(87227/100000)), ((21711/40000),(875309/1000000)), ((133959/500000),(558181/1000000)), ((156347/1000000),(461683/1000000)), ((214651/500000),(220/251)), ((57619/100000),(220/251)), ((361747/500000),1), ((35759/250000),(31657/55000)), ((31689/250000),(552391/1000000)), ((44677/62500),1)]
def cutGroup5 : List Cut := [⟨13,6,true,(133959/500000)⟩, ⟨16,8,true,(214651/500000)⟩, ⟨29,4,false,(218301/250000)⟩, ⟨30,0,true,(141617/1000000)⟩, ⟨31,2,false,(87227/100000)⟩, ⟨32,4,false,(87227/100000)⟩, ⟨33,5,false,(875309/1000000)⟩, ⟨34,12,true,(31689/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((153883/1000000),(528279/1000000)), ((133959/500000),(558181/1000000)), ((139077/250000),(87227/100000)), ((508139/1000000),(435567/500000)), ((94959/200000),(87227/100000)), ((279123/500000),(875309/1000000)), ((133959/500000),(558181/1000000)), ((156347/1000000),(461683/1000000)), ((235487/500000),(220/251)), ((57619/100000),(220/251)), ((361747/500000),1), ((19051/125000),(31657/55000)), ((31689/250000),(552391/1000000)), ((44677/62500),1)]
def cutGroup6 : List Cut := [⟨19,8,true,(235487/500000)⟩, ⟨20,1,true,(133959/500000)⟩, ⟨35,4,true,(94959/200000)⟩, ⟨21,3,true,(508139/1000000)⟩, ⟨22,2,true,(139077/250000)⟩, ⟨22,5,true,(279123/500000)⟩, ⟨23,0,true,(153883/1000000)⟩, ⟨24,11,true,(19051/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((153883/1000000),(16419/31250)), ((133959/500000),(276763/500000)), ((293331/500000),(870339/1000000)), ((508139/1000000),(435567/500000)), ((94959/200000),(87227/100000)), ((279123/500000),(875309/1000000)), ((133959/500000),(558181/1000000)), ((156347/1000000),(461683/1000000)), ((235487/500000),(220/251)), ((57619/100000),(220/251)), ((383217/500000),1), ((153883/1000000),(31657/55000)), ((128911/1000000),(274083/500000)), ((44677/62500),1)]
def cutGroup7 : List Cut := [⟨0,0,false,(16419/31250)⟩, ⟨25,12,true,(128911/1000000)⟩, ⟨36,11,true,(153883/1000000)⟩, ⟨1,1,false,(276763/500000)⟩, ⟨1,2,true,(293331/500000)⟩, ⟨2,12,false,(274083/500000)⟩, ⟨3,2,false,(870339/1000000)⟩, ⟨3,10,true,(383217/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((153883/1000000),(16419/31250)), ((133959/500000),(276763/500000)), ((293331/500000),(870339/1000000)), ((508139/1000000),(83567/100000)), ((94959/200000),(87227/100000)), ((279123/500000),(874893/1000000)), ((296917/1000000),(558181/1000000)), ((81023/500000),(92083/200000)), ((96221/200000),(220/251)), ((607327/1000000),(220/251)), ((383217/500000),1), ((153883/1000000),(31657/55000)), ((128911/1000000),(274083/500000)), ((14603/20000),1)]
def cutGroup8 : List Cut := [⟨26,3,false,(83567/100000)⟩, ⟨5,5,false,(874893/1000000)⟩, ⟨5,13,true,(14603/20000)⟩, ⟨37,8,true,(96221/200000)⟩, ⟨10,9,true,(607327/1000000)⟩, ⟨28,7,true,(81023/500000)⟩, ⟨11,7,false,(92083/200000)⟩, ⟨13,6,true,(296917/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((154377/1000000),(16419/31250)), ((133959/500000),(276763/500000)), ((293331/500000),(172699/200000)), ((508139/1000000),(83567/100000)), ((94959/200000),(172699/200000)), ((279123/500000),(436699/500000)), ((296917/1000000),(558181/1000000)), ((81023/500000),(92083/200000)), ((486559/1000000),(220/251)), ((607327/1000000),(220/251)), ((383217/500000),1), ((154377/1000000),(31657/55000)), ((64671/500000),(274083/500000)), ((14603/20000),1)]
def cutGroup9 : List Cut := [⟨16,8,true,(486559/1000000)⟩, ⟨29,4,false,(870339/1000000)⟩, ⟨30,0,true,(154377/1000000)⟩, ⟨38,11,true,(154377/1000000)⟩, ⟨31,2,false,(172699/200000)⟩, ⟨32,4,false,(172699/200000)⟩, ⟨33,5,false,(436699/500000)⟩, ⟨34,12,true,(64671/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨19,8,true,(499973/1000000)⟩, ⟨20,1,true,(296917/1000000)⟩, ⟨20,6,false,(276763/500000)⟩, ⟨35,4,true,(508139/1000000)⟩, ⟨21,3,true,(264549/500000)⟩, ⟨22,5,true,(573063/1000000)⟩, ⟨39,12,false,(522803/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state19, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hkept9 := retain_endpoints hstate8 retainChecked9
  have hstate9 := replayWithCorners_sound hs hx hr hkept9 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  exact coordinate_bounds p hs hstate19


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (4,6,0) false, Bracket.fact (7,0,4) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-155374289181/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-10959207327/1000000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((55288336447/2510000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((1125157603607/12550000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-72349550477/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((393888676499/5500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((39061071829631/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((15601655077/313750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((603433409/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-8831222941/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-4195249683/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-25111913103/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((18096920903/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (1,6,8) true) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht13 (by rfl)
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
          [(1,[2, 13]), (-1,[1, 13])] ((283289/500000))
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

def seeds : List Endpoint := [⟨145, false, (18596022307/40000000000)⟩, ⟨139, false, (167064255101/250000000000)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (172699/200000)⟩, ⟨345, false, (47895731541/100000000000)⟩, ⟨245, false, (147831465561/250000000000)⟩, ⟨239, false, (283289/500000)⟩, ⟨123, false, (123712023011/250000000000)⟩, ⟨235, false, (283289/500000)⟩, ⟨15, false, (124174207679/200000000000)⟩, ⟨45, false, (655212645781/1000000000000)⟩, ⟨38, false, (156401531311/275000000000)⟩, ⟨34, false, (79331768569/100000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (259040084423/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21403977693/40000000000)⟩, ⟨345, true, (27301/200000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (208980256493/500000000000)⟩, ⟨124, true, (54872722941/100000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (3128465602967/11000000000000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (17043918363/31250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (164762409347/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (18596022307/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((18596022307/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (167064255101/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((167064255101/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (172699/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((172699/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (47895731541/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((47895731541/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (147831465561/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((147831465561/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (283289/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((283289/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (123712023011/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((123712023011/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (283289/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((283289/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (124174207679/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((124174207679/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (655212645781/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((655212645781/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (156401531311/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((156401531311/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (79331768569/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((79331768569/100000000000))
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
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (259040084423/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-259040084423/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (21403977693/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-21403977693/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (27301/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-27301/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (208980256493/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-208980256493/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (54872722941/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-54872722941/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (3128465602967/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-3128465602967/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (17043918363/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-17043918363/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (164762409347/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-164762409347/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,3,5,1,8⟩
def clause : Clause := [[(1,[345, 148]), (-1,[134, 458]), (-1,[348, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨5,0,2,4,7⟩
def clause : Clause := [[(-1,[25, 457]), (-1,[45, 257]), (1,[57, 245])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(1,[245, 157]), (-1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 6 3 4 1 8
def clause : Clause := [[(-1,[134, 68]), (-1,[148, 36]), (1,[138, 46]), (-1,[348, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C15.terms (by
      have h := p.upper_area.1
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [47, 39, 45, 42, 11], ⟨56, true, (135691/1000000)⟩⟩, ⟨.polynomial 1, [48, 26, 45, 28, 13], ⟨358, true, (13993/125000)⟩⟩, ⟨.polynomial 2, [37, 20, 36, 22, 2], ⟨247, true, (8279/50000)⟩⟩, ⟨.polynomial 3, [30, 21, 29, 23, 3], ⟨347, true, (134349/1000000)⟩⟩, ⟨.polynomial 4, [30, 23, 29, 25, 8], ⟨148, true, (6323/40000)⟩⟩, ⟨.polynomial 5, [55, 25, 48, 36, 10], ⟨57, true, (11963/125000)⟩⟩, ⟨.polynomial 6, [39, 26, 37, 27, 11], ⟨157, true, (109613/1000000)⟩⟩, ⟨.polynomial 7, [53, 23, 47, 31, 8], ⟨15, true, (6933/62500)⟩⟩]
def state0 : List Endpoint := [⟨15, true, (6933/62500)⟩, ⟨157, true, (109613/1000000)⟩, ⟨57, true, (11963/125000)⟩, ⟨148, true, (6323/40000)⟩, ⟨347, true, (134349/1000000)⟩, ⟨247, true, (8279/50000)⟩, ⟨358, true, (13993/125000)⟩, ⟨56, true, (135691/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [54, 24, 48, 32, 17], ⟨139, true, (59697/500000)⟩⟩, ⟨.polynomial 8, [35, 48, 4, 54, 34, 50, 11], ⟨46, true, (52981/500000)⟩⟩, ⟨.polynomial 9, [42, 1, 38, 34, 40, 33, 17], ⟨569, true, (86119/500000)⟩⟩, ⟨.polynomial 10, [58, 29, 3, 7, 57, 31, 14], ⟨47, true, (1657/15625)⟩⟩, ⟨.polynomial 11, [9, 43, 32], ⟨245, true, (17579/50000)⟩⟩, ⟨.polynomial 12, [45, 41, 2], ⟨259, true, (179119/500000)⟩⟩, ⟨.polynomial 13, [34, 32, 7], ⟨145, true, (295613/1000000)⟩⟩, ⟨.polynomial 14, [2, 23], ⟨345, true, (156861/1000000)⟩⟩]
def state1 : List Endpoint := [⟨345, true, (156861/1000000)⟩, ⟨145, true, (295613/1000000)⟩, ⟨259, true, (179119/500000)⟩, ⟨245, true, (17579/50000)⟩, ⟨47, true, (1657/15625)⟩, ⟨569, true, (86119/500000)⟩, ⟨46, true, (52981/500000)⟩, ⟨139, true, (59697/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [1], ⟨134, false, (704387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,8, false⟩, [30, 49, 16, 65, 61, 53, 15], ⟨368, true, (60311/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [28, 38, 12, 6, 62, 43, 16], ⟨378, true, (61233/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [25, 41, 47, 56, 68, 65, 59], ⟨16, true, (12353/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,2, true⟩, [25, 40, 51, 17, 34, 33], ⟨27, false, (290741/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [26, 41, 52, 18, 54, 6], ⟨157, true, (56113/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 0, 40, 42, 12, 21, 2], ⟨67, true, (115423/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [23, 1, 41, 43, 10, 57], ⟨247, true, (180099/1000000)⟩⟩]
def state2 : List Endpoint := [⟨247, true, (180099/1000000)⟩, ⟨67, true, (115423/1000000)⟩, ⟨157, true, (56113/500000)⟩, ⟨27, false, (290741/500000)⟩, ⟨16, true, (12353/100000)⟩, ⟨378, true, (61233/500000)⟩, ⟨368, true, (60311/500000)⟩, ⟨134, false, (704387/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 16, [69, 4, 47], ⟨13, true, (30953/100000)⟩⟩, ⟨.polynomial 17, [70, 64, 7], ⟨38, true, (153311/500000)⟩⟩, ⟨.polynomial 18, [2, 57, 46], ⟨245, true, (366099/1000000)⟩⟩, ⟨.polynomial 19, [47, 45, 5], ⟨145, true, (149113/500000)⟩⟩, ⟨.polynomial 1, [75, 53, 2, 12, 40], ⟨358, true, (24913/200000)⟩⟩, ⟨.polynomial 20, [4, 54, 3, 55, 41], ⟨138, true, (48621/200000)⟩⟩, ⟨.polynomial 2, [3, 48, 64, 50, 30], ⟨247, true, (45751/250000)⟩⟩, ⟨.polynomial 4, [57, 50, 56, 3, 35], ⟨148, true, (10113/62500)⟩⟩]
def state3 : List Endpoint := [⟨148, true, (10113/62500)⟩, ⟨247, true, (45751/250000)⟩, ⟨138, true, (48621/200000)⟩, ⟨358, true, (24913/200000)⟩, ⟨145, true, (149113/500000)⟩, ⟨245, true, (366099/1000000)⟩, ⟨38, true, (153311/500000)⟩, ⟨13, true, (30953/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨148, true, (10113/62500)⟩, ⟨247, true, (45751/250000)⟩, ⟨138, true, (48621/200000)⟩, ⟨358, true, (24913/200000)⟩, ⟨145, true, (149113/500000)⟩, ⟨38, true, (153311/500000)⟩, ⟨13, true, (30953/100000)⟩, ⟨67, true, (115423/1000000)⟩, ⟨27, false, (290741/500000)⟩, ⟨16, true, (12353/100000)⟩, ⟨378, true, (61233/500000)⟩, ⟨134, false, (704387/1000000)⟩, ⟨345, true, (156861/1000000)⟩, ⟨259, true, (179119/500000)⟩, ⟨46, true, (52981/500000)⟩, ⟨145, false, (18596022307/40000000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (47895731541/100000000000)⟩, ⟨245, false, (147831465561/250000000000)⟩, ⟨239, false, (283289/500000)⟩, ⟨123, false, (123712023011/250000000000)⟩, ⟨235, false, (283289/500000)⟩, ⟨15, false, (124174207679/200000000000)⟩, ⟨34, false, (79331768569/100000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (259040084423/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21403977693/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (208980256493/500000000000)⟩, ⟨124, true, (54872722941/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (17043918363/31250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 9, 11, 12, 13, 15, 16, 18, 22, 32, 34, 36, 37, 38, 39, 40, 41, 44, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 77, 79, 80, 81, 83] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 6, [39, 29, 37, 4, 18], ⟨157, true, (112637/1000000)⟩⟩, ⟨.polynomial 7, [7, 26, 46, 33, 23], ⟨139, true, (123967/1000000)⟩⟩, ⟨.polynomial 21, [14, 11, 6, 48, 34, 16, 13], ⟨56, true, (144819/1000000)⟩⟩, ⟨.polynomial 8, [37, 47, 3, 49, 36, 12, 19], ⟨46, true, (5529/50000)⟩⟩, ⟨.polynomial 9, [42, 2, 39, 36, 17, 35, 24], ⟨569, true, (18799/100000)⟩⟩, ⟨.polynomial 11, [6, 42, 34], ⟨245, true, (92251/250000)⟩⟩, ⟨.polynomial 12, [44, 41, 1], ⟨259, true, (37399/100000)⟩⟩, ⟨.polynomial 13, [36, 34, 6], ⟨145, true, (298637/1000000)⟩⟩]
def state4 : List Endpoint := [⟨145, true, (298637/1000000)⟩, ⟨259, true, (37399/100000)⟩, ⟨245, true, (92251/250000)⟩, ⟨569, true, (18799/100000)⟩, ⟨46, true, (5529/50000)⟩, ⟨56, true, (144819/1000000)⟩, ⟨139, true, (123967/1000000)⟩, ⟨157, true, (112637/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 14, [2, 29], ⟨345, true, (82317/500000)⟩⟩, ⟨.polynomial 15, [1], ⟨134, false, (701363/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [18, 46, 17, 58, 15, 51, 20], ⟨368, true, (65939/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [30, 41, 46, 53, 60, 17, 56], ⟨16, true, (128541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [30, 41, 49, 13, 51, 4], ⟨157, true, (112701/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [28, 0, 40, 42, 9, 10, 1], ⟨67, true, (60511/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [29, 1, 41, 43, 8, 54], ⟨247, true, (36717/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [30, 2, 42, 44, 48, 18, 17], ⟨378, true, (129341/1000000)⟩⟩]
def state5 : List Endpoint := [⟨378, true, (129341/1000000)⟩, ⟨247, true, (36717/200000)⟩, ⟨67, true, (60511/500000)⟩, ⟨157, true, (112701/1000000)⟩, ⟨16, true, (128541/1000000)⟩, ⟨368, true, (65939/500000)⟩, ⟨134, false, (701363/1000000)⟩, ⟨345, true, (82317/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 16, [62, 4, 47], ⟨13, true, (314541/1000000)⟩⟩, ⟨.polynomial 17, [63, 61, 6], ⟨38, true, (158939/500000)⟩⟩, ⟨.polynomial 18, [3, 55, 47], ⟨245, true, (73917/200000)⟩⟩, ⟨.polynomial 19, [48, 46, 6], ⟨145, true, (298701/1000000)⟩⟩, ⟨.polynomial 1, [67, 53, 2, 11, 43], ⟨358, true, (25981/200000)⟩⟩, ⟨.polynomial 20, [4, 54, 3, 55, 44], ⟨138, true, (62821/250000)⟩⟩, ⟨.polynomial 2, [3, 49, 62, 51, 37], ⟨247, true, (183701/1000000)⟩⟩, ⟨.polynomial 4, [57, 51, 56, 3, 40], ⟨148, true, (1619/10000)⟩⟩]
def state6 : List Endpoint := [⟨148, true, (1619/10000)⟩, ⟨247, true, (183701/1000000)⟩, ⟨138, true, (62821/250000)⟩, ⟨358, true, (25981/200000)⟩, ⟨145, true, (298701/1000000)⟩, ⟨245, true, (73917/200000)⟩, ⟨38, true, (158939/500000)⟩, ⟨13, true, (314541/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 6, [63, 53, 61, 4, 42], ⟨157, true, (14089/125000)⟩⟩, ⟨.polynomial 7, [8, 50, 70, 57, 47], ⟨139, true, (124717/1000000)⟩⟩, ⟨.polynomial 21, [17, 14, 6, 72, 58, 22, 16], ⟨56, true, (151463/1000000)⟩⟩, ⟨.polynomial 8, [61, 71, 3, 73, 60, 15, 43], ⟨46, true, (27817/250000)⟩⟩, ⟨.polynomial 9, [66, 2, 63, 60, 21, 59, 48], ⟨569, true, (191091/1000000)⟩⟩, ⟨.polynomial 11, [6, 66, 58], ⟨245, true, (369701/1000000)⟩⟩, ⟨.polynomial 12, [68, 65, 1], ⟨259, true, (377091/1000000)⟩⟩, ⟨.polynomial 13, [60, 58, 6], ⟨145, true, (37339/125000)⟩⟩]
def state7 : List Endpoint := [⟨145, true, (37339/125000)⟩, ⟨259, true, (377091/1000000)⟩, ⟨245, true, (369701/1000000)⟩, ⟨569, true, (191091/1000000)⟩, ⟨46, true, (27817/250000)⟩, ⟨56, true, (151463/1000000)⟩, ⟨139, true, (124717/1000000)⟩, ⟨157, true, (14089/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨145, true, (37339/125000)⟩, ⟨259, true, (377091/1000000)⟩, ⟨245, true, (369701/1000000)⟩, ⟨46, true, (27817/250000)⟩, ⟨56, true, (151463/1000000)⟩, ⟨247, true, (183701/1000000)⟩, ⟨138, true, (62821/250000)⟩, ⟨358, true, (25981/200000)⟩, ⟨38, true, (158939/500000)⟩, ⟨13, true, (314541/1000000)⟩, ⟨378, true, (129341/1000000)⟩, ⟨67, true, (60511/500000)⟩, ⟨27, false, (290741/500000)⟩, ⟨145, false, (18596022307/40000000000)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (47895731541/100000000000)⟩, ⟨245, false, (147831465561/250000000000)⟩, ⟨239, false, (283289/500000)⟩, ⟨123, false, (123712023011/250000000000)⟩, ⟨235, false, (283289/500000)⟩, ⟨15, false, (124174207679/200000000000)⟩, ⟨34, false, (79331768569/100000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (259040084423/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21403977693/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (208980256493/500000000000)⟩, ⟨124, true, (54872722941/100000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (17043918363/31250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 9, 10, 11, 14, 15, 16, 18, 40, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [2, 19], ⟨345, true, (32989/200000)⟩⟩, ⟨.polynomial 15, [1], ⟨134, false, (87661/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [14, 36, 13, 48, 10, 41, 12], ⟨368, true, (67389/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [20, 31, 36, 43, 50, 12, 46], ⟨16, true, (32341/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [20, 31, 39, 9, 41, 4], ⟨157, true, (112713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [18, 0, 30, 32, 8, 9, 1], ⟨67, true, (7683/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [19, 1, 31, 33, 8, 44], ⟨247, true, (45931/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [20, 2, 32, 34, 38, 14, 13], ⟨378, true, (66023/500000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (66023/500000)⟩, ⟨247, true, (45931/250000)⟩, ⟨67, true, (7683/62500)⟩, ⟨157, true, (112713/1000000)⟩, ⟨16, true, (32341/250000)⟩, ⟨368, true, (67389/500000)⟩, ⟨134, false, (87661/125000)⟩, ⟨345, true, (32989/200000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 16, [52, 4, 37], ⟨13, true, (78841/250000)⟩⟩, ⟨.polynomial 17, [53, 51, 6], ⟨38, true, (160389/500000)⟩⟩, ⟨.polynomial 18, [3, 45, 37], ⟨245, true, (92431/250000)⟩⟩, ⟨.polynomial 19, [38, 36, 6], ⟨145, true, (298713/1000000)⟩⟩, ⟨.polynomial 1, [57, 43, 2, 11, 33], ⟨358, true, (16329/125000)⟩⟩, ⟨.polynomial 20, [4, 44, 3, 45, 34], ⟨138, true, (253337/1000000)⟩⟩, ⟨.polynomial 2, [3, 39, 52, 41, 27], ⟨247, true, (183729/1000000)⟩⟩, ⟨.polynomial 4, [47, 41, 46, 3, 30], ⟨148, true, (80951/500000)⟩⟩]
def state9 : List Endpoint := [⟨148, true, (80951/500000)⟩, ⟨247, true, (183729/1000000)⟩, ⟨138, true, (253337/1000000)⟩, ⟨358, true, (16329/125000)⟩, ⟨145, true, (298713/1000000)⟩, ⟨245, true, (92431/250000)⟩, ⟨38, true, (160389/500000)⟩, ⟨13, true, (78841/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 7, [7, 39, 59, 46, 36], ⟨139, true, (124841/1000000)⟩⟩, ⟨.polynomial 21, [16, 13, 5, 61, 47, 20, 15], ⟨56, true, (152239/1000000)⟩⟩, ⟨.polynomial 8, [50, 60, 2, 62, 49, 14, 32], ⟨46, true, (111379/1000000)⟩⟩, ⟨.polynomial 9, [55, 2, 52, 49, 20, 48, 37], ⟨569, true, (191697/1000000)⟩⟩, ⟨.polynomial 11, [5, 55, 47], ⟨245, true, (369729/1000000)⟩⟩, ⟨.polynomial 12, [57, 54, 1], ⟨259, true, (377697/1000000)⟩⟩, ⟨.polynomial 14, [1, 41], ⟨345, true, (82479/500000)⟩⟩, ⟨.polynomial 15, [11], ⟨134, false, (701287/1000000)⟩⟩]
def state10 : List Endpoint := [⟨134, false, (701287/1000000)⟩, ⟨345, true, (82479/500000)⟩, ⟨259, true, (377697/1000000)⟩, ⟨245, true, (369729/1000000)⟩, ⟨569, true, (191697/1000000)⟩, ⟨46, true, (111379/1000000)⟩, ⟨56, true, (152239/1000000)⟩, ⟨139, true, (124841/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [36, 58, 18, 70, 14, 63, 16], ⟨368, true, (67837/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [42, 53, 58, 65, 72, 16, 68], ⟨16, true, (129499/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 21, 51, 53, 7, 8, 0], ⟨67, true, (123177/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [40, 22, 52, 54, 58, 14, 13], ⟨378, true, (66301/500000)⟩⟩, ⟨.polynomial 16, [72, 2, 57], ⟨13, true, (315499/1000000)⟩⟩, ⟨.polynomial 17, [73, 71, 4], ⟨38, true, (160837/500000)⟩⟩, ⟨.polynomial 1, [75, 61, 0, 7, 51], ⟨358, true, (16353/125000)⟩⟩, ⟨.polynomial 20, [2, 62, 1, 63, 52], ⟨138, true, (253957/1000000)⟩⟩]
def state11 : List Endpoint := [⟨138, true, (253957/1000000)⟩, ⟨358, true, (16353/125000)⟩, ⟨38, true, (160837/500000)⟩, ⟨13, true, (315499/1000000)⟩, ⟨378, true, (66301/500000)⟩, ⟨67, true, (123177/1000000)⟩, ⟨16, true, (129499/1000000)⟩, ⟨368, true, (67837/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨138, true, (253957/1000000)⟩, ⟨358, true, (16353/125000)⟩, ⟨38, true, (160837/500000)⟩, ⟨13, true, (315499/1000000)⟩, ⟨378, true, (66301/500000)⟩, ⟨67, true, (123177/1000000)⟩, ⟨16, true, (129499/1000000)⟩, ⟨134, false, (701287/1000000)⟩, ⟨345, true, (82479/500000)⟩, ⟨259, true, (377697/1000000)⟩, ⟨46, true, (111379/1000000)⟩, ⟨148, true, (80951/500000)⟩, ⟨145, true, (298713/1000000)⟩, ⟨157, true, (112713/1000000)⟩, ⟨27, false, (290741/500000)⟩, ⟨145, false, (18596022307/40000000000)⟩, ⟨138, false, (69/100)⟩, ⟨239, false, (283289/500000)⟩, ⟨123, false, (123712023011/250000000000)⟩, ⟨15, false, (124174207679/200000000000)⟩, ⟨34, false, (79331768569/100000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (259040084423/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21403977693/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (17043918363/31250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 16, 20, 27, 44, 45, 46, 49, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 7, [3, 22, 39, 28, 19], ⟨139, true, (124861/1000000)⟩⟩, ⟨.polynomial 21, [9, 7, 13, 41, 29, 11, 8], ⟨56, true, (38089/250000)⟩⟩, ⟨.polynomial 8, [32, 40, 13, 42, 31, 8, 18], ⟨46, true, (111397/1000000)⟩⟩, ⟨.polynomial 9, [37, 2, 34, 31, 12, 30, 21], ⟨569, true, (38363/200000)⟩⟩, ⟨.polynomial 12, [38, 35, 0], ⟨259, true, (75563/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [19, 37, 10, 47, 7, 40, 9], ⟨368, true, (135907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [23, 32, 37, 42, 49, 9, 45], ⟨16, true, (129521/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [22, 20, 31, 32, 4, 5, 0], ⟨67, true, (7701/62500)⟩⟩]
def state12 : List Endpoint := [⟨67, true, (7701/62500)⟩, ⟨16, true, (129521/1000000)⟩, ⟨368, true, (135907/1000000)⟩, ⟨259, true, (75563/200000)⟩, ⟨569, true, (38363/200000)⟩, ⟨46, true, (111397/1000000)⟩, ⟨56, true, (38089/250000)⟩, ⟨139, true, (124861/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [23, 21, 32, 33, 37, 9, 8], ⟨378, true, (33191/250000)⟩⟩, ⟨.polynomial 16, [49, 2, 36], ⟨13, true, (315521/1000000)⟩⟩, ⟨.polynomial 17, [50, 48, 4], ⟨38, true, (321907/1000000)⟩⟩, ⟨.polynomial 1, [52, 40, 0, 19, 31], ⟨358, true, (16359/125000)⟩⟩, ⟨.polynomial 20, [2, 41, 1, 42, 32], ⟨138, true, (254117/1000000)⟩⟩, ⟨.polynomial 7, [3, 35, 52, 41, 32], ⟨139, true, (1951/15625)⟩⟩, ⟨.polynomial 21, [22, 7, 26, 54, 42, 11, 21], ⟨56, true, (76187/500000)⟩⟩, ⟨.polynomial 8, [45, 53, 26, 55, 44, 8, 31], ⟨46, true, (557/5000)⟩⟩]
def state13 : List Endpoint := [⟨46, true, (557/5000)⟩, ⟨56, true, (76187/500000)⟩, ⟨139, true, (1951/15625)⟩, ⟨138, true, (254117/1000000)⟩, ⟨358, true, (16359/125000)⟩, ⟨38, true, (321907/1000000)⟩, ⟨13, true, (315521/1000000)⟩, ⟨378, true, (33191/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 9, [50, 2, 47, 44, 11, 43, 34], ⟨569, true, (191837/1000000)⟩⟩, ⟨.polynomial 12, [51, 48, 0], ⟨259, true, (377837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [32, 50, 10, 60, 7, 53, 9], ⟨368, true, (13597/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [36, 45, 50, 55, 62, 9, 58], ⟨16, true, (5181/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [35, 33, 44, 45, 4, 5, 0], ⟨67, true, (61611/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [36, 34, 45, 46, 50, 9, 8], ⟨378, true, (66403/500000)⟩⟩, ⟨.polynomial 16, [62, 2, 49], ⟨13, true, (12621/40000)⟩⟩, ⟨.polynomial 17, [63, 61, 4], ⟨38, true, (32197/100000)⟩⟩]
def state14 : List Endpoint := [⟨38, true, (32197/100000)⟩, ⟨13, true, (12621/40000)⟩, ⟨378, true, (66403/500000)⟩, ⟨67, true, (61611/500000)⟩, ⟨16, true, (5181/40000)⟩, ⟨368, true, (13597/100000)⟩, ⟨259, true, (377837/1000000)⟩, ⟨569, true, (191837/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 1, [65, 53, 0, 32, 44], ⟨358, true, (65443/500000)⟩⟩, ⟨.polynomial 20, [2, 54, 1, 55, 45], ⟨138, true, (3177/12500)⟩⟩, ⟨.polynomial 7, [3, 48, 65, 54, 45], ⟨139, true, (24973/200000)⟩⟩, ⟨.polynomial 21, [35, 7, 39, 67, 55, 11, 34], ⟨56, true, (152377/1000000)⟩⟩, ⟨.polynomial 8, [58, 66, 39, 68, 57, 8, 44], ⟨46, true, (111401/1000000)⟩⟩, ⟨.polynomial 9, [63, 2, 60, 57, 11, 56, 47], ⟨569, true, (95921/500000)⟩⟩, ⟨.polynomial 12, [64, 61, 0], ⟨259, true, (188921/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [45, 63, 10, 73, 7, 66, 9], ⟨368, true, (135987/1000000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (135987/1000000)⟩, ⟨259, true, (188921/500000)⟩, ⟨569, true, (95921/500000)⟩, ⟨46, true, (111401/1000000)⟩, ⟨56, true, (152377/1000000)⟩, ⟨139, true, (24973/200000)⟩, ⟨138, true, (3177/12500)⟩, ⟨358, true, (65443/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨368, true, (135987/1000000)⟩, ⟨259, true, (188921/500000)⟩, ⟨46, true, (111401/1000000)⟩, ⟨56, true, (152377/1000000)⟩, ⟨139, true, (24973/200000)⟩, ⟨138, true, (3177/12500)⟩, ⟨358, true, (65443/500000)⟩, ⟨13, true, (12621/40000)⟩, ⟨16, true, (5181/40000)⟩, ⟨134, false, (701287/1000000)⟩, ⟨345, true, (82479/500000)⟩, ⟨157, true, (112713/1000000)⟩, ⟨27, false, (290741/500000)⟩, ⟨145, false, (18596022307/40000000000)⟩, ⟨123, false, (123712023011/250000000000)⟩, ⟨34, false, (79331768569/100000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (259040084423/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (21403977693/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (17043918363/31250000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 3, 4, 5, 6, 7, 9, 12, 39, 40, 45, 46, 47, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [13, 11, 19, 20, 2, 3, 8], ⟨67, true, (123223/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [14, 12, 20, 21, 24, 7, 6], ⟨378, true, (132817/1000000)⟩⟩, ⟨.polynomial 17, [36, 34, 2], ⟨38, true, (321987/1000000)⟩⟩, ⟨.polynomial 1, [38, 26, 0, 13, 18], ⟨358, true, (130889/1000000)⟩⟩, ⟨.polynomial 20, [11, 27, 1, 28, 19], ⟨138, true, (254171/1000000)⟩⟩, ⟨.polynomial 9, [33, 9, 30, 27, 6, 26, 19], ⟨569, true, (191843/1000000)⟩⟩, ⟨.polynomial 12, [34, 31, 0], ⟨259, true, (377843/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [19, 33, 6, 43, 4, 36, 5], ⟨368, true, (135991/1000000)⟩⟩]
def state16 : List Endpoint := [⟨368, true, (135991/1000000)⟩, ⟨259, true, (377843/1000000)⟩, ⟨569, true, (191843/1000000)⟩, ⟨138, true, (254171/1000000)⟩, ⟨358, true, (130889/1000000)⟩, ⟨38, true, (321987/1000000)⟩, ⟨378, true, (132817/1000000)⟩, ⟨67, true, (123223/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [21, 19, 27, 28, 31, 4, 3], ⟨378, true, (6641/50000)⟩⟩, ⟨.polynomial 17, [43, 41, 1], ⟨38, true, (321991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [22, 36, 9, 46, 0, 39, 1], ⟨368, true, (16999/125000)⟩⟩, ⟨.polynomial 17, [45, 43, 0], ⟨38, true, (40249/125000)⟩⟩]
def state17 : List Endpoint := [⟨38, true, (40249/125000)⟩, ⟨368, true, (16999/125000)⟩, ⟨38, true, (321991/1000000)⟩, ⟨378, true, (6641/50000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-40249/125000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-12621/40000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-377843/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((701287/1000000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6]), (1,[1])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
def factor24 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor26 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (40249/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((40249/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (12621/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((12621/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (377843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((377843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (701287/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((701287/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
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
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((93681/500000),(488281/1000000)), ((86751/250000),(125963/250000)), ((653759/1000000),(5149/6250)), ((569681/1000000),(29991/40000)), ((139213/250000),(5149/6250)), ((311963/500000),(864701/1000000)), ((86751/250000),(255669/500000)), ((93681/500000),(19939/50000)), ((141141/250000),(82449/100000)), ((659133/1000000),(220/251)), ((438077/500000),1), ((110923/500000),(60147/125000)), ((68651/500000),(227647/500000)), ((78529/100000),1)]

def box0 : Box := [((164143/1000000),(253997/500000)), ((296917/1000000),(272027/500000)), ((308179/500000),(858447/1000000)), ((264549/500000),(83567/100000)), ((508139/1000000),(172699/200000)), ((573063/1000000),(436699/500000)), ((296917/1000000),(276763/500000)), ((81023/500000),(92083/200000)), ((499973/1000000),(220/251)), ((607327/1000000),(220/251)), ((383217/500000),1), ((178673/1000000),(31657/55000)), ((131123/1000000),(121413/250000)), ((14603/20000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(164143/1000000)⟩, ⟨1,11,true,(178673/1000000)⟩, ⟨2,0,false,(253997/500000)⟩, ⟨3,12,true,(131123/1000000)⟩, ⟨4,1,false,(272027/500000)⟩, ⟨4,2,true,(308179/500000)⟩, ⟨5,12,false,(121413/250000)⟩, ⟨6,2,false,(858447/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((164143/1000000),(253997/500000)), ((296917/1000000),(272027/500000)), ((308179/500000),(858447/1000000)), ((264549/500000),(390549/500000)), ((508139/1000000),(172699/200000)), ((573063/1000000),(109127/125000)), ((296917/1000000),(276763/500000)), ((83319/500000),(92083/200000)), ((260097/500000),(220/251)), ((627527/1000000),(220/251)), ((809671/1000000),1), ((178673/1000000),(31657/55000)), ((131123/1000000),(121413/250000)), ((149119/200000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(809671/1000000)⟩, ⟨7,3,false,(390549/500000)⟩, ⟨8,5,false,(109127/125000)⟩, ⟨8,13,true,(149119/200000)⟩, ⟨9,7,true,(82809/500000)⟩, ⟨10,8,true,(260097/500000)⟩, ⟨11,9,true,(627527/1000000)⟩, ⟨12,7,true,(83319/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((82809/500000),(253997/500000)), ((296917/1000000),(272027/500000)), ((308179/500000),(105703/125000)), ((264549/500000),(390549/500000)), ((508139/1000000),(105703/125000)), ((573063/1000000),(109127/125000)), ((31491/100000),(276763/500000)), ((83319/500000),(226203/500000)), ((16327/31250),(220/251)), ((627527/1000000),(220/251)), ((809671/1000000),1), ((178673/1000000),(107737/200000)), ((131123/1000000),(121413/250000)), ((149119/200000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(226203/500000)⟩, ⟨14,6,true,(31491/100000)⟩, ⟨15,8,true,(16327/31250)⟩, ⟨16,4,false,(858447/1000000)⟩, ⟨17,0,true,(82809/500000)⟩, ⟨18,2,false,(105703/125000)⟩, ⟨18,11,false,(107737/200000)⟩, ⟨19,4,false,(105703/125000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((82809/500000),(253997/500000)), ((31491/100000),(130937/250000)), ((308179/500000),(105703/125000)), ((271497/500000),(390549/500000)), ((264549/500000),(105703/125000)), ((148161/250000),(10873/12500)), ((31491/100000),(272027/500000)), ((83319/500000),(226203/500000)), ((16327/31250),(220/251)), ((627527/1000000),(220/251)), ((809671/1000000),1), ((178673/1000000),(107737/200000)), ((6603/50000),(121413/250000)), ((149119/200000),1)]
def cutGroup3 : List Cut := [⟨20,5,false,(10873/12500)⟩, ⟨21,12,true,(6603/50000)⟩, ⟨22,1,true,(31491/100000)⟩, ⟨22,6,false,(272027/500000)⟩, ⟨23,4,true,(264549/500000)⟩, ⟨24,1,false,(130937/250000)⟩, ⟨24,3,true,(271497/500000)⟩, ⟨25,5,true,(148161/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((35047/200000),(248357/500000)), ((31491/100000),(130937/250000)), ((317829/500000),(209557/250000)), ((271497/500000),(390549/500000)), ((264549/500000),(105703/125000)), ((148161/250000),(10873/12500)), ((31491/100000),(272027/500000)), ((83319/500000),(226203/500000)), ((16327/31250),(220/251)), ((627527/1000000),(220/251)), ((850911/1000000),1), ((103109/500000),(107737/200000)), ((133889/1000000),(467781/1000000)), ((149119/200000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(35047/200000)⟩, ⟨1,11,true,(103109/500000)⟩, ⟨2,0,false,(248357/500000)⟩, ⟨3,12,true,(133889/1000000)⟩, ⟨4,2,true,(317829/500000)⟩, ⟨5,12,false,(467781/1000000)⟩, ⟨6,2,false,(209557/250000)⟩, ⟨6,10,true,(850911/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((35047/200000),(248357/500000)), ((31491/100000),(130937/250000)), ((317829/500000),(209557/250000)), ((271497/500000),(763559/1000000)), ((264549/500000),(105703/125000)), ((148161/250000),(434667/500000)), ((31491/100000),(272027/500000)), ((11107/62500),(43179/100000)), ((68147/125000),(871491/1000000)), ((627527/1000000),(220/251)), ((850911/1000000),1), ((103109/500000),(131461/250000)), ((133889/1000000),(467781/1000000)), ((767119/1000000),1)]
def cutGroup5 : List Cut := [⟨6,11,false,(131461/250000)⟩, ⟨7,3,false,(763559/1000000)⟩, ⟨8,5,false,(434667/500000)⟩, ⟨8,13,true,(767119/1000000)⟩, ⟨9,7,true,(11107/62500)⟩, ⟨26,7,false,(43179/100000)⟩, ⟨27,8,false,(871491/1000000)⟩, ⟨10,8,true,(68147/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((11107/62500),(248357/500000)), ((31491/100000),(130937/250000)), ((317829/500000),(833137/1000000)), ((271497/500000),(763559/1000000)), ((264549/500000),(209557/250000)), ((148161/250000),(434667/500000)), ((8299/25000),(272027/500000)), ((11107/62500),(419563/1000000)), ((272749/500000),(871491/1000000)), ((321187/500000),(220/251)), ((850911/1000000),1), ((103109/500000),(101661/200000)), ((133889/1000000),(467781/1000000)), ((767119/1000000),1)]
def cutGroup6 : List Cut := [⟨11,9,true,(321187/500000)⟩, ⟨13,7,false,(419563/1000000)⟩, ⟨14,6,true,(8299/25000)⟩, ⟨15,8,true,(272749/500000)⟩, ⟨16,4,false,(209557/250000)⟩, ⟨17,0,true,(11107/62500)⟩, ⟨18,2,false,(833137/1000000)⟩, ⟨18,11,false,(101661/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((11107/62500),(248357/500000)), ((8299/25000),(64101/125000)), ((317829/500000),(833137/1000000)), ((139213/250000),(763559/1000000)), ((271497/500000),(833137/1000000)), ((148161/250000),(867/1000)), ((8299/25000),(130937/250000)), ((11107/62500),(419563/1000000)), ((272749/500000),(871491/1000000)), ((321187/500000),(220/251)), ((850911/1000000),1), ((103109/500000),(101661/200000)), ((134921/1000000),(467781/1000000)), ((767119/1000000),1)]
def cutGroup7 : List Cut := [⟨19,4,false,(833137/1000000)⟩, ⟨20,5,false,(867/1000)⟩, ⟨21,12,true,(134921/1000000)⟩, ⟨22,1,true,(8299/25000)⟩, ⟨22,6,false,(130937/250000)⟩, ⟨23,4,true,(271497/500000)⟩, ⟨24,1,false,(64101/125000)⟩, ⟨24,3,true,(139213/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((185563/1000000),(488281/1000000)), ((8299/25000),(255669/500000)), ((653759/1000000),(833137/1000000)), ((139213/250000),(763559/1000000)), ((271497/500000),(833137/1000000)), ((121947/200000),(867/1000)), ((8299/25000),(130937/250000)), ((11107/62500),(419563/1000000)), ((272749/500000),(871491/1000000)), ((321187/500000),(220/251)), ((850911/1000000),1), ((110923/500000),(101661/200000)), ((34119/250000),(227647/500000)), ((767119/1000000),1)]
def cutGroup8 : List Cut := [⟨25,5,true,(121947/200000)⟩, ⟨0,0,true,(185563/1000000)⟩, ⟨1,11,true,(110923/500000)⟩, ⟨2,0,false,(488281/1000000)⟩, ⟨3,12,true,(34119/250000)⟩, ⟨4,1,false,(255669/500000)⟩, ⟨4,2,true,(653759/1000000)⟩, ⟨5,12,false,(227647/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((185563/1000000),(488281/1000000)), ((8299/25000),(255669/500000)), ((653759/1000000),(828323/1000000)), ((139213/250000),(29991/40000)), ((271497/500000),(833137/1000000)), ((121947/200000),(866507/1000000)), ((8299/25000),(130937/250000)), ((93681/500000),(40697/100000)), ((272749/500000),(871491/1000000)), ((321187/500000),(220/251)), ((438077/500000),1), ((110923/500000),(6187/12500)), ((34119/250000),(227647/500000)), ((78529/100000),1)]
def cutGroup9 : List Cut := [⟨6,2,false,(828323/1000000)⟩, ⟨6,10,true,(438077/500000)⟩, ⟨6,11,false,(6187/12500)⟩, ⟨7,3,false,(29991/40000)⟩, ⟨8,5,false,(866507/1000000)⟩, ⟨8,13,true,(78529/100000)⟩, ⟨9,7,true,(93681/500000)⟩, ⟨26,7,false,(40697/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((93681/500000),(488281/1000000)), ((8299/25000),(255669/500000)), ((653759/1000000),(828323/1000000)), ((139213/250000),(29991/40000)), ((271497/500000),(828323/1000000)), ((121947/200000),(866507/1000000)), ((86751/250000),(130937/250000)), ((93681/500000),(19939/50000)), ((141141/250000),(82449/100000)), ((659133/1000000),(220/251)), ((438077/500000),1), ((110923/500000),(6187/12500)), ((34119/250000),(227647/500000)), ((78529/100000),1)]
def cutGroup10 : List Cut := [⟨27,8,false,(853567/1000000)⟩, ⟨28,8,false,(82449/100000)⟩, ⟨10,8,true,(141141/250000)⟩, ⟨11,9,true,(659133/1000000)⟩, ⟨13,7,false,(19939/50000)⟩, ⟨14,6,true,(86751/250000)⟩, ⟨16,4,false,(828323/1000000)⟩, ⟨17,0,true,(93681/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((93681/500000),(488281/1000000)), ((86751/250000),(255669/500000)), ((653759/1000000),(5149/6250)), ((139213/250000),(29991/40000)), ((139213/250000),(5149/6250)), ((121947/200000),(864701/1000000)), ((86751/250000),(255669/500000)), ((93681/500000),(19939/50000)), ((141141/250000),(82449/100000)), ((659133/1000000),(220/251)), ((438077/500000),1), ((110923/500000),(60147/125000)), ((68651/500000),(227647/500000)), ((78529/100000),1)]
def cutGroup11 : List Cut := [⟨18,2,false,(5149/6250)⟩, ⟨18,11,false,(60147/125000)⟩, ⟨19,4,false,(5149/6250)⟩, ⟨20,5,false,(864701/1000000)⟩, ⟨21,12,true,(68651/500000)⟩, ⟨22,1,true,(86751/250000)⟩, ⟨22,6,false,(255669/500000)⟩, ⟨23,4,true,(139213/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨24,1,false,(125963/250000)⟩, ⟨24,3,true,(569681/1000000)⟩, ⟨25,5,true,(311963/500000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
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
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  exact coordinate_bounds p hbox hs hstate17


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRmppmp
