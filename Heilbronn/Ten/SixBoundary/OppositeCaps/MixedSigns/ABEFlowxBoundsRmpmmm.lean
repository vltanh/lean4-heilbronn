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

/-! The scalar contradiction of the AB/EF route BoundsRmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRmpmmm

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,9,0) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((27134527/55220000))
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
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
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(-1,[134, 269]), (-1,[149, 236]), (1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 4 2 1 6 9
def clause : Clause := [[(-1,[126, 349]), (-1,[169, 234]), (-1,[269, 134]), (1,[129, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C13

namespace C14
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 9 2 4 5 1
def clause : Clause := [[(-1,[245, 19]), (-1,[145, 29]), (1,[125, 49]), (-1,[124, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    signed_clause hs C12.terms (by
      have h := p.upper_area.1
      norm_num [C12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [52, 46, 51, 48, 8], ⟨235, true, (29603/250000)⟩⟩, ⟨.polynomial 1, [52, 36, 50, 38, 4], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 1, [53, 37, 51, 39, 13], ⟨138, true, (99119/1000000)⟩⟩, ⟨.polynomial 2, [51, 30, 50, 32, 4], ⟨247, true, (22731/200000)⟩⟩, ⟨.polynomial 3, [71, 34, 66, 41, 8], ⟨14, true, (66921/500000)⟩⟩, ⟨.polynomial 4, [72, 30, 61, 38, 7], ⟨15, true, (11851/125000)⟩⟩, ⟨.polynomial 5, [53, 31, 47, 36, 12], ⟨149, true, (17471/125000)⟩⟩, ⟨.polynomial 6, [44, 46, 0, 57, 41, 50, 9], ⟨246, true, (99341/1000000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (99341/1000000)⟩, ⟨149, true, (17471/125000)⟩, ⟨15, true, (11851/125000)⟩, ⟨14, true, (66921/500000)⟩, ⟨247, true, (22731/200000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨234, true, (11851/125000)⟩, ⟨235, true, (29603/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [51, 42, 29, 6, 47, 45, 13], ⟨346, true, (4473/40000)⟩⟩, ⟨.polynomial 8, [74, 6, 63, 46, 72, 40, 24], ⟨468, true, (56543/500000)⟩⟩, ⟨.polynomial 9, [76, 75, 1], ⟨34, true, (11913/40000)⟩⟩, ⟨.polynomial 10, [76, 65, 1], ⟨48, true, (149543/500000)⟩⟩, ⟨.polynomial 11, [8, 56, 41], ⟨245, true, (59931/200000)⟩⟩, ⟨.polynomial 12, [43], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [34, 6, 79, 84, 71, 56, 41], ⟨167, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [35, 7, 80, 85, 71, 56, 8], ⟨169, true, (124373/1000000)⟩⟩]
def state1 : List Endpoint := [⟨169, true, (124373/1000000)⟩, ⟨167, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨245, true, (59931/200000)⟩, ⟨48, true, (149543/500000)⟩, ⟨34, true, (11913/40000)⟩, ⟨468, true, (56543/500000)⟩, ⟨346, true, (4473/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [34, 55, 69, 86, 5, 14, 50], ⟨346, true, (70111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [35, 56, 70, 87, 85, 16, 49], ⟨356, true, (30131/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [35, 1, 83, 84, 12, 51, 48], ⟨156, true, (75869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [35, 1, 80, 85, 7, 54, 47], ⟨468, true, (64211/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [34, 49, 80, 84, 40, 39], ⟨27, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [34, 1, 75, 86, 35, 21], ⟨456, false, (2321/4000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [34, 44, 76, 80, 94, 73, 71], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [33, 54, 66, 0, 19, 59, 50], ⟨467, true, (9591/100000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (9591/100000)⟩, ⟨236, true, (28993/250000)⟩, ⟨456, false, (2321/4000)⟩, ⟨27, false, (597/1000)⟩, ⟨468, true, (64211/500000)⟩, ⟨156, true, (75869/500000)⟩, ⟨356, true, (30131/200000)⟩, ⟨346, true, (70111/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨467, true, (9591/100000)⟩, ⟨236, true, (28993/250000)⟩, ⟨456, false, (2321/4000)⟩, ⟨27, false, (597/1000)⟩, ⟨468, true, (64211/500000)⟩, ⟨156, true, (75869/500000)⟩, ⟨169, true, (124373/1000000)⟩, ⟨167, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨245, true, (59931/200000)⟩, ⟨149, true, (17471/125000)⟩, ⟨15, true, (11851/125000)⟩, ⟨14, true, (66921/500000)⟩, ⟨247, true, (22731/200000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 17, 18, 19, 20, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 40, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 73, 78, 79, 80, 82, 83, 89, 90, 91, 93, 94, 95, 96] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [22, 34, 47, 13, 45, 10, 30], ⟨179, true, (124373/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [15, 32, 33, 35, 10, 50], ⟨247, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [4, 31, 2, 36, 14, 13, 56], ⟨17, true, (24961/250000)⟩⟩, ⟨.polynomial 13, [52, 21], ⟨249, true, (2939/12500)⟩⟩, ⟨.polynomial 14, [60, 55, 8], ⟨48, true, (157211/500000)⟩⟩, ⟨.polynomial 15, [6, 51, 41], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 16, [4, 53, 40], ⟨245, true, (18937/62500)⟩⟩, ⟨.polynomial 17, [55, 53, 12], ⟨125, true, (168869/500000)⟩⟩]
def state3 : List Endpoint := [⟨125, true, (168869/500000)⟩, ⟨245, true, (18937/62500)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (157211/500000)⟩, ⟨249, true, (2939/12500)⟩, ⟨17, true, (24961/250000)⟩, ⟨247, true, (1828/15625)⟩, ⟨179, true, (124373/1000000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 18, [54, 52, 15], ⟨127, true, (304069/1000000)⟩⟩, ⟨.polynomial 19, [55, 52, 15], ⟨129, true, (310373/1000000)⟩⟩, ⟨.polynomial 20, [44, 10, 39], ⟨456, true, (28191/100000)⟩⟩, ⟨.polynomial 21, [60, 54, 7, 57, 29], ⟨246, true, (21313/200000)⟩⟩, ⟨.polynomial 1, [6, 51, 62, 53, 28], ⟨234, true, (6119/62500)⟩⟩, ⟨.polynomial 2, [6, 45, 62, 47, 27], ⟨247, true, (117531/1000000)⟩⟩, ⟨.polynomial 3, [72, 49, 25, 55, 31], ⟨14, true, (134717/1000000)⟩⟩, ⟨.polynomial 5, [64, 45, 5, 50, 34], ⟨149, true, (150197/1000000)⟩⟩]
def state4 : List Endpoint := [⟨149, true, (150197/1000000)⟩, ⟨14, true, (134717/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨234, true, (6119/62500)⟩, ⟨246, true, (21313/200000)⟩, ⟨456, true, (28191/100000)⟩, ⟨129, true, (310373/1000000)⟩, ⟨127, true, (304069/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 22, [58, 70, 51, 73, 53, 72, 24], ⟨56, true, (53331/500000)⟩⟩, ⟨.polynomial 23, [4, 22, 58, 65, 11, 6, 38], ⟨356, true, (79553/500000)⟩⟩, ⟨.polynomial 24, [67, 46, 2, 65, 8, 52, 38], ⟨157, true, (93901/1000000)⟩⟩, ⟨.polynomial 11, [5, 66, 53], ⟨245, true, (303531/1000000)⟩⟩, ⟨.polynomial 25, [54, 52, 1], ⟨145, true, (279901/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (720099/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [48, 10, 78, 82, 33, 14, 1], ⟨156, true, (76249/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [49, 11, 79, 83, 20, 14, 55], ⟨167, true, (24501/200000)⟩⟩]
def state5 : List Endpoint := [⟨167, true, (24501/200000)⟩, ⟨156, true, (76249/500000)⟩, ⟨134, false, (720099/1000000)⟩, ⟨145, true, (279901/1000000)⟩, ⟨245, true, (303531/1000000)⟩, ⟨157, true, (93901/1000000)⟩, ⟨356, true, (79553/500000)⟩, ⟨56, true, (53331/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [27, 68, 76, 84, 77, 14, 23], ⟨169, true, (131749/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 7, 8, 82, 20, 64, 58], ⟨468, true, (133193/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [50, 53, 77, 80, 88, 20, 76], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [50, 63, 73, 0, 13, 67, 59], ⟨467, true, (12057/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [50, 62, 75, 14, 18, 12, 58], ⟨179, true, (130007/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [47, 4, 72, 75, 76, 10, 57], ⟨567, true, (18629/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 11, 62, 64, 86, 13, 84], ⟨67, true, (95207/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [45, 12, 63, 65, 11, 80], ⟨247, true, (58809/500000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (58809/500000)⟩, ⟨67, true, (95207/1000000)⟩, ⟨567, true, (18629/200000)⟩, ⟨179, true, (130007/1000000)⟩, ⟨467, true, (12057/125000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨468, true, (133193/1000000)⟩, ⟨169, true, (131749/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨247, true, (58809/500000)⟩, ⟨67, true, (95207/1000000)⟩, ⟨567, true, (18629/200000)⟩, ⟨179, true, (130007/1000000)⟩, ⟨467, true, (12057/125000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨468, true, (133193/1000000)⟩, ⟨169, true, (131749/1000000)⟩, ⟨167, true, (24501/200000)⟩, ⟨156, true, (76249/500000)⟩, ⟨134, false, (720099/1000000)⟩, ⟨145, true, (279901/1000000)⟩, ⟨14, true, (134717/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 34, 35, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [13, 2, 4, 34, 12, 15, 51], ⟨17, true, (99997/1000000)⟩⟩, ⟨.polynomial 14, [54, 50, 7], ⟨48, true, (319193/1000000)⟩⟩, ⟨.polynomial 15, [7, 46, 37], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 16, [3, 48, 37], ⟨245, true, (151809/500000)⟩⟩, ⟨.polynomial 17, [50, 48, 13], ⟨125, true, (169249/500000)⟩⟩, ⟨.polynomial 18, [49, 48, 13], ⟨127, true, (61701/200000)⟩⟩, ⟨.polynomial 19, [50, 48, 13], ⟨129, true, (317749/1000000)⟩⟩, ⟨.polynomial 20, [41, 11, 9], ⟨456, true, (282601/1000000)⟩⟩]
def state7 : List Endpoint := [⟨456, true, (282601/1000000)⟩, ⟨129, true, (317749/1000000)⟩, ⟨127, true, (61701/200000)⟩, ⟨125, true, (169249/500000)⟩, ⟨245, true, (151809/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (319193/1000000)⟩, ⟨17, true, (99997/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 1, [5, 46, 56, 48, 26], ⟨234, true, (98287/1000000)⟩⟩, ⟨.polynomial 2, [5, 41, 56, 43, 25], ⟨247, true, (1838/15625)⟩⟩, ⟨.polynomial 3, [65, 21, 25, 50, 29], ⟨14, true, (33751/250000)⟩⟩, ⟨.polynomial 5, [58, 42, 4, 22, 32], ⟨149, true, (15299/100000)⟩⟩, ⟨.polynomial 22, [53, 63, 23, 66, 48, 65, 22], ⟨56, true, (3341/31250)⟩⟩, ⟨.polynomial 6, [53, 55, 1, 18, 50, 57, 30], ⟨246, true, (53423/500000)⟩⟩, ⟨.polynomial 23, [5, 23, 54, 60, 11, 6, 37], ⟨356, true, (16041/100000)⟩⟩, ⟨.polynomial 24, [62, 45, 3, 60, 8, 49, 37], ⟨157, true, (4749/50000)⟩⟩]
def state8 : List Endpoint := [⟨157, true, (4749/50000)⟩, ⟨356, true, (16041/100000)⟩, ⟨246, true, (53423/500000)⟩, ⟨56, true, (3341/31250)⟩, ⟨149, true, (15299/100000)⟩, ⟨14, true, (33751/250000)⟩, ⟨247, true, (1838/15625)⟩, ⟨234, true, (98287/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 11, [6, 61, 50], ⟨245, true, (18977/62500)⟩⟩, ⟨.polynomial 25, [51, 49, 1], ⟨145, true, (14049/50000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (35951/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [47, 5, 72, 76, 34, 14, 1], ⟨156, true, (30549/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [48, 6, 73, 77, 19, 14, 52], ⟨167, true, (123129/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [35, 64, 22, 78, 71, 14, 24], ⟨169, true, (67303/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 7, 9, 76, 20, 60, 55], ⟨468, true, (33599/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [49, 52, 72, 74, 82, 20, 71], ⟨236, true, (2979/25000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (2979/25000)⟩, ⟨468, true, (33599/250000)⟩, ⟨169, true, (67303/500000)⟩, ⟨167, true, (123129/1000000)⟩, ⟨156, true, (30549/200000)⟩, ⟨134, false, (35951/50000)⟩, ⟨145, true, (14049/50000)⟩, ⟨245, true, (18977/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [49, 59, 68, 0, 14, 63, 56], ⟨467, true, (9647/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [49, 59, 70, 15, 18, 13, 56], ⟨179, true, (131377/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [46, 4, 68, 70, 71, 10, 56], ⟨567, true, (93319/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 11, 59, 61, 80, 14, 78], ⟨67, true, (95247/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [44, 12, 60, 62, 11, 75], ⟨247, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [42, 2, 4, 63, 18, 44, 80], ⟨17, true, (20011/200000)⟩⟩, ⟨.polynomial 14, [83, 79, 7], ⟨48, true, (80099/250000)⟩⟩, ⟨.polynomial 15, [7, 75, 66], ⟨123, true, (7629/25000)⟩⟩]
def state10 : List Endpoint := [⟨123, true, (7629/25000)⟩, ⟨48, true, (80099/250000)⟩, ⟨17, true, (20011/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨67, true, (95247/1000000)⟩, ⟨567, true, (93319/1000000)⟩, ⟨179, true, (131377/1000000)⟩, ⟨467, true, (9647/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [3, 77, 66], ⟨245, true, (60727/200000)⟩⟩, ⟨.polynomial 17, [79, 77, 13], ⟨125, true, (67749/200000)⟩⟩, ⟨.polynomial 18, [78, 77, 13], ⟨127, true, (309129/1000000)⟩⟩, ⟨.polynomial 19, [79, 77, 13], ⟨129, true, (160303/500000)⟩⟩, ⟨.polynomial 20, [70, 11, 9], ⟨456, true, (282789/1000000)⟩⟩, ⟨.polynomial 1, [5, 75, 85, 77, 55], ⟨234, true, (49167/500000)⟩⟩, ⟨.polynomial 3, [93, 20, 53, 78, 57], ⟨14, true, (135347/1000000)⟩⟩, ⟨.polynomial 5, [86, 70, 3, 21, 60], ⟨149, true, (30871/200000)⟩⟩]
def state11 : List Endpoint := [⟨149, true, (30871/200000)⟩, ⟨14, true, (135347/1000000)⟩, ⟨234, true, (49167/500000)⟩, ⟨456, true, (282789/1000000)⟩, ⟨129, true, (160303/500000)⟩, ⟨127, true, (309129/1000000)⟩, ⟨125, true, (67749/200000)⟩, ⟨245, true, (60727/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨149, true, (30871/200000)⟩, ⟨14, true, (135347/1000000)⟩, ⟨234, true, (49167/500000)⟩, ⟨456, true, (282789/1000000)⟩, ⟨129, true, (160303/500000)⟩, ⟨127, true, (309129/1000000)⟩, ⟨125, true, (67749/200000)⟩, ⟨245, true, (60727/200000)⟩, ⟨123, true, (7629/25000)⟩, ⟨48, true, (80099/250000)⟩, ⟨17, true, (20011/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨67, true, (95247/1000000)⟩, ⟨179, true, (131377/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨156, true, (30549/200000)⟩, ⟨134, false, (35951/50000)⟩, ⟨145, true, (14049/50000)⟩, ⟨456, false, (2321/4000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 20, 21, 22, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [46, 56, 17, 59, 41, 58, 16], ⟨56, true, (26803/250000)⟩⟩, ⟨.polynomial 6, [46, 48, 1, 15, 43, 50, 23], ⟨246, true, (107159/1000000)⟩⟩, ⟨.polynomial 23, [4, 17, 47, 53, 10, 5, 30], ⟨356, true, (10039/62500)⟩⟩, ⟨.polynomial 24, [55, 38, 3, 53, 7, 42, 30], ⟨157, true, (23857/250000)⟩⟩, ⟨.polynomial 25, [43, 41, 0], ⟨145, true, (70357/250000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (179643/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [39, 4, 64, 68, 26, 12, 1], ⟨156, true, (152839/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [40, 5, 65, 69, 17, 12, 44], ⟨167, true, (61613/500000)⟩⟩]
def state12 : List Endpoint := [⟨167, true, (61613/500000)⟩, ⟨156, true, (152839/1000000)⟩, ⟨134, false, (179643/250000)⟩, ⟨145, true, (70357/250000)⟩, ⟨157, true, (23857/250000)⟩, ⟨356, true, (10039/62500)⟩, ⟨246, true, (107159/1000000)⟩, ⟨56, true, (26803/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [27, 56, 20, 70, 63, 12, 21], ⟨169, true, (135291/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [41, 6, 8, 68, 18, 52, 47], ⟨468, true, (134671/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [41, 44, 64, 66, 74, 18, 63], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [41, 51, 60, 0, 22, 55, 48], ⟨467, true, (96471/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [41, 51, 62, 23, 16, 12, 48], ⟨179, true, (65973/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [38, 4, 60, 62, 63, 9, 48], ⟨567, true, (5837/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [35, 10, 51, 53, 72, 13, 70], ⟨67, true, (1489/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [33, 1, 3, 54, 16, 35, 71], ⟨17, true, (25029/250000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (25029/250000)⟩, ⟨67, true, (1489/15625)⟩, ⟨567, true, (5837/62500)⟩, ⟨179, true, (65973/500000)⟩, ⟨467, true, (96471/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨468, true, (134671/1000000)⟩, ⟨169, true, (135291/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [74, 70, 6], ⟨48, true, (320671/1000000)⟩⟩, ⟨.polynomial 15, [6, 66, 57], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 17, [69, 67, 11], ⟨125, true, (338839/1000000)⟩⟩, ⟨.polynomial 18, [68, 67, 11], ⟨127, true, (154613/500000)⟩⟩, ⟨.polynomial 19, [69, 67, 11], ⟨129, true, (321291/1000000)⟩⟩, ⟨.polynomial 20, [60, 9, 7], ⟨456, true, (282863/1000000)⟩⟩, ⟨.polynomial 1, [4, 65, 75, 67, 45], ⟨234, true, (4917/50000)⟩⟩, ⟨.polynomial 3, [83, 18, 43, 68, 47], ⟨14, true, (13549/100000)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (13549/100000)⟩, ⟨234, true, (4917/50000)⟩, ⟨456, true, (282863/1000000)⟩, ⟨129, true, (321291/1000000)⟩, ⟨127, true, (154613/500000)⟩, ⟨125, true, (338839/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨48, true, (320671/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 5, [76, 60, 3, 19, 50], ⟨149, true, (30951/200000)⟩⟩, ⟨.polynomial 22, [71, 81, 20, 84, 66, 83, 19], ⟨56, true, (107337/1000000)⟩⟩, ⟨.polynomial 6, [71, 73, 1, 15, 68, 75, 48], ⟨246, true, (53619/500000)⟩⟩, ⟨.polynomial 23, [4, 20, 72, 78, 9, 5, 55], ⟨356, true, (40169/250000)⟩⟩, ⟨.polynomial 24, [80, 63, 3, 78, 7, 67, 55], ⟨157, true, (95543/1000000)⟩⟩, ⟨.polynomial 25, [68, 66, 0], ⟨145, true, (281543/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (718457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [64, 4, 89, 93, 51, 12, 1], ⟨156, true, (152867/1000000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (152867/1000000)⟩, ⟨134, false, (718457/1000000)⟩, ⟨145, true, (281543/1000000)⟩, ⟨157, true, (95543/1000000)⟩, ⟨356, true, (40169/250000)⟩, ⟨246, true, (53619/500000)⟩, ⟨56, true, (107337/1000000)⟩, ⟨149, true, (30951/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨156, true, (152867/1000000)⟩, ⟨134, false, (718457/1000000)⟩, ⟨145, true, (281543/1000000)⟩, ⟨157, true, (95543/1000000)⟩, ⟨356, true, (40169/250000)⟩, ⟨246, true, (53619/500000)⟩, ⟨56, true, (107337/1000000)⟩, ⟨149, true, (30951/200000)⟩, ⟨14, true, (13549/100000)⟩, ⟨234, true, (4917/50000)⟩, ⟨129, true, (321291/1000000)⟩, ⟨127, true, (154613/500000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨48, true, (320671/1000000)⟩, ⟨17, true, (25029/250000)⟩, ⟨67, true, (1489/15625)⟩, ⟨179, true, (65973/500000)⟩, ⟨467, true, (96471/1000000)⟩, ⟨245, true, (60727/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨456, false, (2321/4000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 19, 20, 39, 43, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [34, 5, 58, 62, 14, 11, 38], ⟨167, true, (123249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [22, 49, 16, 63, 56, 11, 17], ⟨169, true, (135507/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [35, 6, 8, 61, 15, 46, 41], ⟨468, true, (26947/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [35, 38, 57, 59, 67, 15, 56], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [35, 44, 54, 23, 14, 11, 41], ⟨179, true, (132093/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [32, 3, 52, 54, 55, 8, 41], ⟨567, true, (9341/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 9, 44, 46, 64, 12, 62], ⟨67, true, (23829/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [27, 1, 24, 47, 15, 29, 63], ⟨17, true, (5007/50000)⟩⟩]
def state16 : List Endpoint := [⟨17, true, (5007/50000)⟩, ⟨67, true, (23829/250000)⟩, ⟨567, true, (9341/100000)⟩, ⟨179, true, (132093/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨468, true, (26947/200000)⟩, ⟨169, true, (135507/1000000)⟩, ⟨167, true, (123249/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 14, [66, 62, 5], ⟨48, true, (64147/200000)⟩⟩, ⟨.polynomial 15, [5, 58, 50], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 17, [61, 59, 10], ⟨125, true, (338867/1000000)⟩⟩, ⟨.polynomial 18, [60, 59, 10], ⟨127, true, (309249/1000000)⟩⟩, ⟨.polynomial 19, [61, 59, 10], ⟨129, true, (321507/1000000)⟩⟩, ⟨.polynomial 20, [53, 30, 7], ⟨456, true, (282881/1000000)⟩⟩, ⟨.polynomial 3, [74, 16, 36, 59, 40], ⟨14, true, (135527/1000000)⟩⟩, ⟨.polynomial 5, [67, 52, 2, 17, 43], ⟨149, true, (19359/125000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (19359/125000)⟩, ⟨14, true, (135527/1000000)⟩, ⟨456, true, (282881/1000000)⟩, ⟨129, true, (321507/1000000)⟩, ⟨127, true, (309249/1000000)⟩, ⟨125, true, (338867/1000000)⟩, ⟨123, true, (38151/125000)⟩, ⟨48, true, (64147/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 22, [62, 72, 18, 75, 58, 74, 17], ⟨56, true, (107369/1000000)⟩⟩, ⟨.polynomial 6, [62, 64, 1, 13, 60, 66, 41], ⟨246, true, (107259/1000000)⟩⟩, ⟨.polynomial 23, [27, 18, 63, 69, 8, 4, 48], ⟨356, true, (160687/1000000)⟩⟩, ⟨.polynomial 24, [71, 55, 3, 69, 6, 59, 48], ⟨157, true, (47789/500000)⟩⟩, ⟨.polynomial 25, [60, 58, 0], ⟨145, true, (140789/500000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (359211/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [56, 4, 80, 84, 44, 11, 1], ⟨156, true, (38219/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [57, 5, 81, 85, 15, 11, 61], ⟨167, true, (15407/125000)⟩⟩]
def state18 : List Endpoint := [⟨167, true, (15407/125000)⟩, ⟨156, true, (38219/250000)⟩, ⟨134, false, (359211/500000)⟩, ⟨145, true, (140789/500000)⟩, ⟨157, true, (47789/500000)⟩, ⟨356, true, (160687/1000000)⟩, ⟨246, true, (107259/1000000)⟩, ⟨56, true, (107369/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [45, 72, 17, 86, 79, 11, 19], ⟨169, true, (33893/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [58, 6, 8, 84, 16, 69, 64], ⟨468, true, (539/4000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [58, 61, 80, 82, 90, 16, 79], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [58, 67, 77, 46, 14, 11, 64], ⟨179, true, (66069/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [55, 3, 75, 77, 78, 8, 64], ⟨567, true, (11677/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 9, 67, 69, 87, 12, 85], ⟨67, true, (95321/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [50, 1, 47, 70, 15, 52, 86], ⟨17, true, (100147/1000000)⟩⟩, ⟨.polynomial 14, [89, 85, 5], ⟨48, true, (1283/4000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (1283/4000)⟩, ⟨17, true, (100147/1000000)⟩, ⟨67, true, (95321/1000000)⟩, ⟨567, true, (11677/125000)⟩, ⟨179, true, (66069/500000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨468, true, (539/4000)⟩, ⟨169, true, (33893/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨48, true, (1283/4000)⟩, ⟨17, true, (100147/1000000)⟩, ⟨67, true, (95321/1000000)⟩, ⟨567, true, (11677/125000)⟩, ⟨179, true, (66069/500000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨169, true, (33893/250000)⟩, ⟨167, true, (15407/125000)⟩, ⟨156, true, (38219/250000)⟩, ⟨134, false, (359211/500000)⟩, ⟨145, true, (140789/500000)⟩, ⟨467, true, (96471/1000000)⟩, ⟨245, true, (60727/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨456, false, (2321/4000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 15, [5, 41, 33], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 17, [44, 42, 9], ⟨125, true, (84719/250000)⟩⟩, ⟨.polynomial 18, [43, 42, 9], ⟨127, true, (38657/125000)⟩⟩, ⟨.polynomial 19, [44, 42, 9], ⟨129, true, (80393/250000)⟩⟩, ⟨.polynomial 20, [36, 15, 7], ⟨456, true, (282887/1000000)⟩⟩, ⟨.polynomial 1, [4, 41, 50, 42, 24], ⟨234, true, (98341/1000000)⟩⟩, ⟨.polynomial 3, [58, 16, 22, 43, 26], ⟨14, true, (67769/500000)⟩⟩, ⟨.polynomial 5, [51, 36, 3, 17, 29], ⟨149, true, (154907/1000000)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (154907/1000000)⟩, ⟨14, true, (67769/500000)⟩, ⟨234, true, (98341/1000000)⟩, ⟨456, true, (282887/1000000)⟩, ⟨129, true, (80393/250000)⟩, ⟨127, true, (38657/125000)⟩, ⟨125, true, (84719/250000)⟩, ⟨123, true, (305209/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 22, [46, 56, 18, 59, 42, 58, 17], ⟨56, true, (107379/1000000)⟩⟩, ⟨.polynomial 26, [21, 56, 19, 62, 53, 58, 31], ⟨49, true, (174269/1000000)⟩⟩, ⟨.polynomial 6, [47, 49, 2, 15, 45, 51, 28], ⟨246, true, (53633/500000)⟩⟩, ⟨.polynomial 23, [5, 19, 48, 54, 10, 6, 35], ⟨356, true, (16069/100000)⟩⟩, ⟨.polynomial 24, [56, 40, 4, 54, 8, 44, 35], ⟨157, true, (95589/1000000)⟩⟩, ⟨.polynomial 25, [45, 43, 0], ⟨145, true, (281589/1000000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (718411/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [42, 4, 65, 69, 31, 13, 1], ⟨156, true, (76439/500000)⟩⟩]
def state21 : List Endpoint := [⟨156, true, (76439/500000)⟩, ⟨134, false, (718411/1000000)⟩, ⟨145, true, (281589/1000000)⟩, ⟨157, true, (95589/1000000)⟩, ⟨356, true, (16069/100000)⟩, ⟨246, true, (53633/500000)⟩, ⟨49, true, (174269/1000000)⟩, ⟨56, true, (107379/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [43, 5, 66, 70, 17, 13, 46], ⟨167, true, (61629/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [32, 57, 19, 71, 64, 13, 21], ⟨169, true, (16949/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [44, 6, 9, 69, 18, 54, 49], ⟨468, true, (67377/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [44, 51, 61, 32, 72, 9, 68], ⟨79, true, (129023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [45, 52, 62, 33, 16, 12, 49], ⟨179, true, (132151/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [42, 3, 60, 62, 63, 8, 49], ⟨567, true, (46709/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [39, 9, 52, 54, 72, 13, 70], ⟨67, true, (95323/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [37, 1, 34, 55, 16, 39, 71], ⟨17, true, (100149/1000000)⟩⟩]
def state22 : List Endpoint := [⟨17, true, (100149/1000000)⟩, ⟨67, true, (95323/1000000)⟩, ⟨567, true, (46709/500000)⟩, ⟨179, true, (132151/1000000)⟩, ⟨79, true, (129023/1000000)⟩, ⟨468, true, (67377/500000)⟩, ⟨169, true, (16949/125000)⟩, ⟨167, true, (61629/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 14, [74, 70, 5], ⟨48, true, (160377/500000)⟩⟩, ⟨.polynomial 17, [68, 66, 9], ⟨125, true, (169439/500000)⟩⟩, ⟨.polynomial 18, [67, 66, 9], ⟨127, true, (154629/500000)⟩⟩, ⟨.polynomial 19, [68, 66, 9], ⟨129, true, (40199/125000)⟩⟩, ⟨.polynomial 20, [60, 39, 6], ⟨456, true, (282889/1000000)⟩⟩, ⟨.polynomial 5, [73, 58, 1, 15, 51], ⟨149, true, (77459/500000)⟩⟩, ⟨.polynomial 22, [68, 78, 16, 81, 64, 80, 15], ⟨56, true, (53691/500000)⟩⟩, ⟨.polynomial 6, [68, 70, 1, 36, 66, 72, 49], ⟨246, true, (26817/250000)⟩⟩]
def state23 : List Endpoint := [⟨246, true, (26817/250000)⟩, ⟨56, true, (53691/500000)⟩, ⟨149, true, (77459/500000)⟩, ⟨456, true, (282889/1000000)⟩, ⟨129, true, (40199/125000)⟩, ⟨127, true, (154629/500000)⟩, ⟨125, true, (169439/500000)⟩, ⟨48, true, (160377/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨246, true, (26817/250000)⟩, ⟨56, true, (53691/500000)⟩, ⟨149, true, (77459/500000)⟩, ⟨456, true, (282889/1000000)⟩, ⟨129, true, (40199/125000)⟩, ⟨127, true, (154629/500000)⟩, ⟨125, true, (169439/500000)⟩, ⟨48, true, (160377/500000)⟩, ⟨17, true, (100149/1000000)⟩, ⟨67, true, (95323/1000000)⟩, ⟨179, true, (132151/1000000)⟩, ⟨79, true, (129023/1000000)⟩, ⟨156, true, (76439/500000)⟩, ⟨234, true, (98341/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨245, true, (60727/200000)⟩, ⟨247, true, (23527/200000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 26, 31, 37, 44, 45, 47, 48, 49, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 86, 87, 88] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 23, [13, 12, 34, 39, 14, 3, 23], ⟨356, true, (160691/1000000)⟩⟩, ⟨.polynomial 24, [41, 28, 3, 39, 5, 32, 23], ⟨157, true, (11949/125000)⟩⟩, ⟨.polynomial 25, [33, 31, 0], ⟨145, true, (35199/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [29, 3, 48, 51, 22, 9, 0], ⟨156, true, (152879/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [30, 4, 49, 52, 12, 9, 33], ⟨167, true, (123259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [23, 41, 14, 53, 48, 9, 15], ⟨169, true, (67799/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [31, 5, 7, 52, 13, 39, 36], ⟨468, true, (26951/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [31, 38, 45, 24, 11, 9, 35], ⟨179, true, (26431/200000)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (26431/200000)⟩, ⟨468, true, (26951/200000)⟩, ⟨169, true, (67799/500000)⟩, ⟨167, true, (123259/1000000)⟩, ⟨156, true, (152879/1000000)⟩, ⟨145, true, (35199/125000)⟩, ⟨157, true, (11949/125000)⟩, ⟨356, true, (160691/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 14, [53, 50, 1], ⟨48, true, (64151/200000)⟩⟩, ⟨.polynomial 17, [48, 46, 5], ⟨125, true, (338879/1000000)⟩⟩, ⟨.polynomial 18, [47, 46, 5], ⟨127, true, (309259/1000000)⟩⟩, ⟨.polynomial 19, [48, 46, 5], ⟨129, true, (160799/500000)⟩⟩, ⟨.polynomial 0, [25, 2, 26, 28, 35], ⟨235, true, (17969/125000)⟩⟩, ⟨.polynomial 5, [53, 41, 1, 10, 34], ⟨149, true, (154921/1000000)⟩⟩, ⟨.polynomial 24, [54, 41, 0, 52, 2, 45, 36], ⟨157, true, (95593/1000000)⟩⟩, ⟨.polynomial 25, [46, 44, 0], ⟨145, true, (281593/1000000)⟩⟩]
def state25 : List Endpoint := [⟨145, true, (281593/1000000)⟩, ⟨157, true, (95593/1000000)⟩, ⟨149, true, (154921/1000000)⟩, ⟨235, true, (17969/125000)⟩, ⟨129, true, (160799/500000)⟩, ⟨127, true, (309259/1000000)⟩, ⟨125, true, (338879/1000000)⟩, ⟨48, true, (64151/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨145, true, (281593/1000000)⟩, ⟨157, true, (95593/1000000)⟩, ⟨235, true, (17969/125000)⟩, ⟨129, true, (160799/500000)⟩, ⟨127, true, (309259/1000000)⟩, ⟨48, true, (64151/200000)⟩, ⟨179, true, (26431/200000)⟩, ⟨17, true, (100149/1000000)⟩, ⟨67, true, (95323/1000000)⟩, ⟨79, true, (129023/1000000)⟩, ⟨234, true, (98341/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 3, 4, 5, 7, 8, 24, 25, 27, 29, 30, 31, 34, 36, 37, 44, 45, 47, 48, 49, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [13, 22, 8, 32, 28, 3, 6], ⟨169, true, (135599/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [15, 2, 18, 19, 11, 3, 12], ⟨237, true, (139103/1000000)⟩⟩, ⟨.polynomial 19, [25, 23, 1], ⟨129, true, (321599/1000000)⟩⟩, ⟨.polynomial 5, [28, 19, 0, 3, 18], ⟨149, true, (77461/500000)⟩⟩]
def state26 : List Endpoint := [⟨149, true, (77461/500000)⟩, ⟨129, true, (321599/1000000)⟩, ⟨237, true, (139103/1000000)⟩, ⟨169, true, (135599/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-64151/200000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305209/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-77461/500000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-119209/1000000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-139103/1000000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-100149/1000000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-309259/1000000),[])]
def factor14 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-129023/1000000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
namespace CoordinateRelation17
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation17
def factor17 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor18 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-321599/1000000),[])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2]),(-1,[4])]
def factor31 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (64151/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((64151/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨149, true, (77461/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((77461/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨237, true, (139103/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((139103/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (100149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((100149/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (309259/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((309259/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (129023/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((129023/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation17.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation17.rel.index facts true).getD [] = (CoordinateRelation17.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation17.rel.terms) hs (by decide +kernel) hr
    unfold factor17
    norm_num [CoordinateRelation17.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨129, true, (321599/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((321599/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((61821/500000),(555527/1000000)), ((61993/500000),(526877/1000000)), ((265719/500000),(54751/62500)), ((8493/20000),(873723/1000000)), ((212309/500000),(54751/62500)), ((530047/1000000),(873723/1000000)), ((7749/62500),(115933/250000)), ((108321/500000),(19069/31250)), ((376383/1000000),(220/251)), ((530629/1000000),(220/251)), ((703973/1000000),1), ((24729/200000),(34577/62500)), ((6977/50000),(31657/55000)), ((71099/100000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((81533/125000),1), ((31/251),(27787/50000)), ((31/251),(31657/55000)), ((39161/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(558181/1000000)⟩, ⟨0,5,true,(441819/1000000)⟩, ⟨1,11,false,(27787/50000)⟩, ⟨2,1,false,(528279/1000000)⟩, ⟨2,2,true,(471721/1000000)⟩, ⟨3,10,true,(81533/125000)⟩, ⟨4,13,true,(23469/40000)⟩, ⟨5,13,true,(39161/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((441819/1000000),(220/251)), ((31/251),(465879/1000000)), ((43301/200000),(161721/250000)), ((66501/500000),(220/251)), ((519567/1000000),(220/251)), ((81533/125000),1), ((31/251),(27787/50000)), ((31/251),(31657/55000)), ((39161/62500),1)]
def cutGroup1 : List Cut := [⟨6,7,true,(79157/500000)⟩, ⟨7,6,false,(153019/250000)⟩, ⟨7,7,false,(161721/250000)⟩, ⟨8,9,true,(92367/500000)⟩, ⟨9,8,true,(66501/500000)⟩, ⟨10,9,true,(519567/1000000)⟩, ⟨11,7,true,(43301/200000)⟩, ⟨12,6,false,(465879/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((31/251),(465879/1000000)), ((43301/200000),(613477/1000000)), ((7457/20000),(220/251)), ((519567/1000000),(220/251)), ((702049/1000000),1), ((31/251),(27787/50000)), ((69037/500000),(31657/55000)), ((39161/62500),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(18023/100000)⟩, ⟨14,8,true,(50753/250000)⟩, ⟨15,7,false,(613477/1000000)⟩, ⟨16,8,true,(7457/20000)⟩, ⟨17,2,true,(529671/1000000)⟩, ⟨17,5,true,(529671/1000000)⟩, ⟨18,12,true,(69037/500000)⟩, ⟨3,10,true,(702049/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(109257/125000)), ((23343/55000),(220/251)), ((529671/1000000),(109257/125000)), ((123909/1000000),(464299/1000000)), ((43301/200000),(306487/500000)), ((188057/500000),(220/251)), ((530417/1000000),(220/251)), ((702049/1000000),1), ((31/251),(27787/50000)), ((69037/500000),(31657/55000)), ((354933/500000),1)]
def cutGroup3 : List Cut := [⟨5,5,false,(109257/125000)⟩, ⟨5,13,true,(354933/500000)⟩, ⟨19,6,true,(123909/1000000)⟩, ⟨10,9,true,(530417/1000000)⟩, ⟨12,6,false,(464299/1000000)⟩, ⟨15,7,false,(306487/500000)⟩, ⟨16,8,true,(188057/500000)⟩, ⟨20,3,false,(109257/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(558181/1000000)), ((1549/12500),(528279/1000000)), ((531249/1000000),(876091/1000000)), ((212309/500000),(873987/1000000)), ((23343/55000),(876091/1000000)), ((529973/1000000),(873987/1000000)), ((123909/1000000),(464299/1000000)), ((43301/200000),(306487/500000)), ((188057/500000),(220/251)), ((530417/1000000),(220/251)), ((702049/1000000),1), ((31/251),(27787/50000)), ((69037/500000),(31657/55000)), ((354933/500000),1)]
def cutGroup4 : List Cut := [⟨21,2,false,(876091/1000000)⟩, ⟨22,4,false,(876091/1000000)⟩, ⟨23,3,false,(873987/1000000)⟩, ⟨24,5,false,(873987/1000000)⟩, ⟨25,1,true,(1549/12500)⟩, ⟨26,3,true,(212309/500000)⟩, ⟨17,2,true,(531249/1000000)⟩, ⟨17,5,true,(529973/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((61821/500000),(555527/1000000)), ((61971/500000),(526877/1000000)), ((531249/1000000),(876057/1000000)), ((212309/500000),(873987/1000000)), ((23343/55000),(876091/1000000)), ((529973/1000000),(873987/1000000)), ((123909/1000000),(464299/1000000)), ((43301/200000),(306487/500000)), ((188057/500000),(220/251)), ((530417/1000000),(220/251)), ((702049/1000000),1), ((24729/200000),(34577/62500)), ((6977/50000),(31657/55000)), ((354933/500000),1)]
def cutGroup5 : List Cut := [⟨27,0,true,(61821/500000)⟩, ⟨28,1,true,(61971/500000)⟩, ⟨0,0,false,(555527/1000000)⟩, ⟨1,11,false,(34577/62500)⟩, ⟨29,11,true,(24729/200000)⟩, ⟨2,1,false,(526877/1000000)⟩, ⟨18,12,true,(6977/50000)⟩, ⟨3,2,false,(876057/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((61821/500000),(555527/1000000)), ((61971/500000),(526877/1000000)), ((531249/1000000),(876057/1000000)), ((212309/500000),(873987/1000000)), ((23343/55000),(876091/1000000)), ((529973/1000000),(109217/125000)), ((7749/62500),(115933/250000)), ((108321/500000),(19069/31250)), ((188057/500000),(220/251)), ((530629/1000000),(220/251)), ((703973/1000000),1), ((24729/200000),(34577/62500)), ((6977/50000),(31657/55000)), ((71099/100000),1)]
def cutGroup6 : List Cut := [⟨3,10,true,(703973/1000000)⟩, ⟨5,5,false,(109217/125000)⟩, ⟨5,13,true,(71099/100000)⟩, ⟨19,6,true,(7749/62500)⟩, ⟨10,9,true,(530629/1000000)⟩, ⟨11,7,true,(108321/500000)⟩, ⟨12,6,false,(115933/250000)⟩, ⟨15,7,false,(19069/31250)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((61821/500000),(555527/1000000)), ((61993/500000),(526877/1000000)), ((531249/1000000),(54751/62500)), ((212309/500000),(873723/1000000)), ((23343/55000),(54751/62500)), ((529973/1000000),(873723/1000000)), ((7749/62500),(115933/250000)), ((108321/500000),(19069/31250)), ((376383/1000000),(220/251)), ((530629/1000000),(220/251)), ((703973/1000000),1), ((24729/200000),(34577/62500)), ((6977/50000),(31657/55000)), ((71099/100000),1)]
def cutGroup7 : List Cut := [⟨16,8,true,(376383/1000000)⟩, ⟨20,3,false,(109217/125000)⟩, ⟨30,4,false,(876057/1000000)⟩, ⟨21,2,false,(54751/62500)⟩, ⟨22,4,false,(54751/62500)⟩, ⟨23,3,false,(873723/1000000)⟩, ⟨24,5,false,(873723/1000000)⟩, ⟨25,1,true,(61993/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨31,4,true,(212309/500000)⟩, ⟨26,3,true,(8493/20000)⟩, ⟨17,2,true,(265719/500000)⟩, ⟨17,5,true,(530047/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBHP hBPS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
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
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  exact coordinate_bounds p hs hstate26


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,4) true, Bracket.fact (2,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-187279872473/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((22596327302899/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-148086146471/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((31154407709/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-492887/195312500))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((42234712501/1375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-24712018859/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (2,7,8) false) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht7 (by rfl)
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: tb15
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht15 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    apply Bracket.fact_intro (2,9,7) false
    change sarea (W 2) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,9,7) true) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,9,7) true hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (0,2,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
          [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6093272256831/11000000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (2,9,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨145, false, (35142653647/62500000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (6263746718419/11000000000000)⟩, ⟨125, false, (831927774497/1000000000000)⟩, ⟨249, false, (8694089939/10000000000)⟩, ⟨124, false, (873723/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (65706590769/100000000000)⟩, ⟨18, false, (750081/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41067684831/62500000000)⟩, ⟨35, false, (54751/62500)⟩, ⟨34, false, (6517748337/7812500000)⟩, ⟨29, false, (6093272256831/11000000000000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (21905345457/50000000000)⟩, ⟨349, true, (29662979427/137500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (16282695213/125000000000)⟩, ⟨134, true, (27357346353/62500000000)⟩, ⟨345, true, (7749/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (35416886213/125000000000)⟩, ⟨249, true, (1255471474459/5500000000000)⟩, ⟨124, true, (474515744831/1000000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23604830293/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (35142653647/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((35142653647/62500000000))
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
    cap_seed hs (2,1,9) false (6263746718419/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6263746718419/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (831927774497/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((831927774497/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (8694089939/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((8694089939/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (873723/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((873723/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,4) true (65706590769/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((65706590769/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (750081/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((750081/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,1) true (41067684831/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41067684831/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (54751/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((54751/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (6517748337/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((6517748337/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (6093272256831/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((6093272256831/11000000000000))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (21905345457/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-21905345457/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (29662979427/137500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-29662979427/137500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (16282695213/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-16282695213/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (27357346353/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-27357346353/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (7749/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-7749/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (35416886213/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-35416886213/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (1255471474459/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-1255471474459/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (474515744831/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-474515744831/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23604830293/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23604830293/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C12

namespace C13
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    signed_clause hs C12.terms (by
      have h := p.upper_area.1
      norm_num [C12.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [55, 54, 29], ⟨34, true, (316261/1000000)⟩⟩, ⟨.polynomial 1, [45, 39, 44, 42, 7], ⟨235, true, (119249/1000000)⟩⟩, ⟨.polynomial 2, [42, 34, 41, 37, 5], ⟨246, true, (114779/1000000)⟩⟩, ⟨.polynomial 3, [46, 31, 45, 33, 5], ⟨234, true, (96601/1000000)⟩⟩, ⟨.polynomial 3, [47, 32, 46, 34, 12], ⟨138, true, (50721/500000)⟩⟩, ⟨.polynomial 4, [46, 25, 45, 27, 5], ⟨247, true, (124629/1000000)⟩⟩, ⟨.polynomial 5, [62, 25, 54, 32, 7], ⟨15, true, (96653/1000000)⟩⟩, ⟨.polynomial 6, [47, 26, 41, 30, 11], ⟨149, true, (36653/250000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (36653/250000)⟩, ⟨15, true, (96653/1000000)⟩, ⟨247, true, (124629/1000000)⟩, ⟨138, true, (50721/500000)⟩, ⟨234, true, (96601/1000000)⟩, ⟨246, true, (114779/1000000)⟩, ⟨235, true, (119249/1000000)⟩, ⟨34, true, (316261/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [62, 3, 54, 38, 60, 32, 19], ⟨468, true, (115797/1000000)⟩⟩, ⟨.polynomial 8, [49, 27, 1, 45, 43, 31, 14], ⟨157, true, (19257/200000)⟩⟩, ⟨.polynomial 9, [64, 56, 1], ⟨48, true, (301797/1000000)⟩⟩, ⟨.polynomial 10, [5, 47, 33], ⟨245, true, (310629/1000000)⟩⟩, ⟨.polynomial 11, [34, 32, 2], ⟨145, true, (56457/200000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (143543/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [30, 11, 68, 72, 62, 48, 6], ⟨169, true, (25059/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,4, false⟩, [29, 47, 60, 73, 14, 11, 42], ⟨346, true, (3837/25000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (3837/25000)⟩, ⟨169, true, (25059/200000)⟩, ⟨134, false, (143543/200000)⟩, ⟨145, true, (56457/200000)⟩, ⟨245, true, (310629/1000000)⟩, ⟨48, true, (301797/1000000)⟩, ⟨157, true, (19257/200000)⟩, ⟨468, true, (115797/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [30, 48, 61, 74, 73, 14, 41], ⟨356, true, (161053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [30, 1, 71, 72, 10, 43, 4], ⟨156, true, (155409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [30, 1, 69, 73, 7, 46, 39], ⟨468, true, (65693/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [29, 41, 69, 72, 35, 34], ⟨27, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [29, 37, 66, 69, 80, 63, 62], ⟨236, true, (116061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [28, 43, 57, 15, 55, 13, 40], ⟨179, true, (25059/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [25, 7, 54, 57, 18, 52, 49], ⟨346, true, (21471/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [23, 13, 43, 45, 11, 63], ⟨247, true, (6493/50000)⟩⟩]
def state2 : List Endpoint := [⟨247, true, (6493/50000)⟩, ⟨346, true, (21471/125000)⟩, ⟨179, true, (25059/200000)⟩, ⟨236, true, (116061/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨468, true, (65693/500000)⟩, ⟨156, true, (155409/1000000)⟩, ⟨356, true, (161053/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 13, [78, 70, 5], ⟨48, true, (158693/500000)⟩⟩, ⟨.polynomial 14, [4, 60, 49], ⟨123, true, (302061/1000000)⟩⟩, ⟨.polynomial 15, [2, 62, 48], ⟨245, true, (15793/50000)⟩⟩, ⟨.polynomial 16, [64, 62, 9], ⟨125, true, (341409/1000000)⟩⟩, ⟨.polynomial 17, [63, 60, 13], ⟨129, true, (62259/200000)⟩⟩, ⟨.polynomial 1, [25, 1, 3, 2, 35], ⟨235, true, (29389/200000)⟩⟩, ⟨.polynomial 3, [4, 58, 72, 60, 32], ⟨234, true, (99709/1000000)⟩⟩, ⟨.polynomial 4, [4, 51, 71, 53, 31], ⟨247, true, (65363/500000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (65363/500000)⟩, ⟨234, true, (99709/1000000)⟩, ⟨235, true, (29389/200000)⟩, ⟨129, true, (62259/200000)⟩, ⟨125, true, (341409/1000000)⟩, ⟨245, true, (15793/50000)⟩, ⟨123, true, (302061/1000000)⟩, ⟨48, true, (158693/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨247, true, (65363/500000)⟩, ⟨234, true, (99709/1000000)⟩, ⟨235, true, (29389/200000)⟩, ⟨129, true, (62259/200000)⟩, ⟨123, true, (302061/1000000)⟩, ⟨48, true, (158693/500000)⟩, ⟨346, true, (21471/125000)⟩, ⟨179, true, (25059/200000)⟩, ⟨27, false, (597/1000)⟩, ⟨134, false, (143543/200000)⟩, ⟨145, true, (56457/200000)⟩, ⟨15, true, (96653/1000000)⟩, ⟨145, false, (35142653647/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (6263746718419/11000000000000)⟩, ⟨125, false, (831927774497/1000000000000)⟩, ⟨249, false, (8694089939/10000000000)⟩, ⟨124, false, (873723/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (750081/1000000)⟩, ⟨35, false, (54751/62500)⟩, ⟨34, false, (6517748337/7812500000)⟩, ⟨29, false, (6093272256831/11000000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (21905345457/50000000000)⟩, ⟨349, true, (29662979427/137500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27357346353/62500000000)⟩, ⟨345, true, (7749/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (474515744831/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23604830293/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 6, 7, 9, 10, 12, 18, 19, 25, 32, 34, 35, 36, 37, 38, 39, 41, 44, 45, 46, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 67, 68, 69, 72, 74, 77, 78, 79, 80, 81, 86, 87, 88, 89, 90, 91, 92] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 6, [41, 25, 3, 10, 15], ⟨149, true, (9917/62500)⟩⟩, ⟨.polynomial 18, [36, 48, 11, 50, 32, 49, 10], ⟨56, true, (27353/250000)⟩⟩, ⟨.polynomial 8, [43, 26, 1, 41, 5, 30, 18], ⟨157, true, (10103/100000)⟩⟩, ⟨.polynomial 10, [3, 42, 31], ⟨245, true, (158363/500000)⟩⟩, ⟨.polynomial 11, [32, 30, 1], ⟨145, true, (28703/100000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (71297/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [14, 43, 51, 58, 52, 9, 13], ⟨169, true, (33009/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [29, 43, 50, 59, 58, 9, 37], ⟨356, true, (165703/1000000)⟩⟩]
def state4 : List Endpoint := [⟨356, true, (165703/1000000)⟩, ⟨169, true, (33009/250000)⟩, ⟨134, false, (71297/100000)⟩, ⟨145, true, (28703/100000)⟩, ⟨245, true, (158363/500000)⟩, ⟨157, true, (10103/100000)⟩, ⟨56, true, (27353/250000)⟩, ⟨149, true, (9917/62500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [29, 14, 56, 57, 19, 39, 3], ⟨156, true, (77969/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [29, 1, 7, 58, 14, 42, 36], ⟨468, true, (135443/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [29, 33, 54, 57, 64, 14, 52], ⟨236, true, (2973/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [29, 39, 50, 11, 14, 10, 36], ⟨179, true, (131273/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [26, 5, 48, 50, 13, 46, 44], ⟨346, true, (173861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [25, 10, 39, 41, 61, 11, 60], ⟨67, true, (47857/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [26, 11, 40, 42, 10, 55], ⟨247, true, (130869/1000000)⟩⟩, ⟨.polynomial 13, [63, 59, 5], ⟨48, true, (321443/1000000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (321443/1000000)⟩, ⟨247, true, (130869/1000000)⟩, ⟨67, true, (47857/500000)⟩, ⟨346, true, (173861/1000000)⟩, ⟨179, true, (131273/1000000)⟩, ⟨236, true, (2973/25000)⟩, ⟨468, true, (135443/1000000)⟩, ⟨156, true, (77969/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 14, [5, 54, 45], ⟨123, true, (7623/25000)⟩⟩, ⟨.polynomial 15, [2, 56, 45], ⟨245, true, (316869/1000000)⟩⟩, ⟨.polynomial 16, [58, 56, 9], ⟨125, true, (170969/500000)⟩⟩, ⟨.polynomial 17, [57, 55, 12], ⟨129, true, (79509/250000)⟩⟩, ⟨.polynomial 1, [21, 1, 3, 2, 37], ⟨235, true, (29921/200000)⟩⟩, ⟨.polynomial 3, [4, 54, 63, 55, 34], ⟨234, true, (50047/500000)⟩⟩, ⟨.polynomial 4, [4, 48, 63, 50, 34], ⟨247, true, (32723/250000)⟩⟩, ⟨.polynomial 6, [64, 48, 3, 18, 38], ⟨149, true, (162773/1000000)⟩⟩]
def state6 : List Endpoint := [⟨149, true, (162773/1000000)⟩, ⟨247, true, (32723/250000)⟩, ⟨234, true, (50047/500000)⟩, ⟨235, true, (29921/200000)⟩, ⟨129, true, (79509/250000)⟩, ⟨125, true, (170969/500000)⟩, ⟨245, true, (316869/1000000)⟩, ⟨123, true, (7623/25000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [59, 71, 19, 73, 55, 72, 18], ⟨56, true, (110759/1000000)⟩⟩, ⟨.polynomial 8, [66, 49, 1, 64, 5, 53, 41], ⟨157, true, (10219/100000)⟩⟩, ⟨.polynomial 10, [3, 65, 54], ⟨245, true, (79223/250000)⟩⟩, ⟨.polynomial 11, [55, 53, 1], ⟨145, true, (28819/100000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (71181/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [37, 66, 15, 81, 75, 9, 17], ⟨169, true, (135041/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [52, 66, 73, 82, 81, 9, 60], ⟨356, true, (166149/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [52, 18, 79, 80, 42, 62, 3], ⟨156, true, (156067/1000000)⟩⟩]
def state7 : List Endpoint := [⟨156, true, (156067/1000000)⟩, ⟨356, true, (166149/1000000)⟩, ⟨169, true, (135041/1000000)⟩, ⟨134, false, (71181/100000)⟩, ⟨145, true, (28819/100000)⟩, ⟨245, true, (79223/250000)⟩, ⟨157, true, (10219/100000)⟩, ⟨56, true, (110759/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 1, 7, 81, 16, 65, 59], ⟨468, true, (136327/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 56, 77, 80, 87, 16, 75], ⟨236, true, (4771/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [52, 62, 73, 11, 14, 10, 59], ⟨179, true, (26547/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [49, 5, 71, 73, 13, 69, 67], ⟨346, true, (4353/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [48, 10, 62, 64, 84, 11, 83], ⟨67, true, (95937/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [49, 11, 63, 65, 10, 78], ⟨247, true, (8181/62500)⟩⟩, ⟨.polynomial 13, [86, 82, 5], ⟨48, true, (322327/1000000)⟩⟩, ⟨.polynomial 14, [5, 77, 68], ⟨123, true, (12211/40000)⟩⟩]
def state8 : List Endpoint := [⟨123, true, (12211/40000)⟩, ⟨48, true, (322327/1000000)⟩, ⟨247, true, (8181/62500)⟩, ⟨67, true, (95937/1000000)⟩, ⟨346, true, (4353/25000)⟩, ⟨179, true, (26547/200000)⟩, ⟨236, true, (4771/40000)⟩, ⟨468, true, (136327/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨123, true, (12211/40000)⟩, ⟨48, true, (322327/1000000)⟩, ⟨247, true, (8181/62500)⟩, ⟨67, true, (95937/1000000)⟩, ⟨346, true, (4353/25000)⟩, ⟨179, true, (26547/200000)⟩, ⟨156, true, (156067/1000000)⟩, ⟨169, true, (135041/1000000)⟩, ⟨134, false, (71181/100000)⟩, ⟨145, true, (28819/100000)⟩, ⟨234, true, (50047/500000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (96653/1000000)⟩, ⟨145, false, (35142653647/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨129, false, (6263746718419/11000000000000)⟩, ⟨125, false, (831927774497/1000000000000)⟩, ⟨249, false, (8694089939/10000000000)⟩, ⟨124, false, (873723/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (750081/1000000)⟩, ⟨35, false, (54751/62500)⟩, ⟨34, false, (6517748337/7812500000)⟩, ⟨29, false, (6093272256831/11000000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (21905345457/50000000000)⟩, ⟨349, true, (29662979427/137500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27357346353/62500000000)⟩, ⟨345, true, (7749/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (474515744831/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23604830293/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 18, 48, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [2, 40, 29], ⟨245, true, (9903/31250)⟩⟩, ⟨.polynomial 16, [42, 40, 7], ⟨125, true, (342067/1000000)⟩⟩, ⟨.polynomial 17, [41, 39, 9], ⟨129, true, (321041/1000000)⟩⟩, ⟨.polynomial 1, [13, 1, 3, 2, 21], ⟨235, true, (149909/1000000)⟩⟩, ⟨.polynomial 3, [4, 38, 47, 39, 18], ⟨234, true, (50071/500000)⟩⟩, ⟨.polynomial 4, [4, 32, 47, 34, 18], ⟨247, true, (130897/1000000)⟩⟩, ⟨.polynomial 6, [48, 32, 3, 15, 22], ⟨149, true, (164257/1000000)⟩⟩, ⟨.polynomial 18, [43, 54, 16, 56, 39, 55, 15], ⟨56, true, (111091/1000000)⟩⟩]
def state9 : List Endpoint := [⟨56, true, (111091/1000000)⟩, ⟨149, true, (164257/1000000)⟩, ⟨247, true, (130897/1000000)⟩, ⟨234, true, (50071/500000)⟩, ⟨235, true, (149909/1000000)⟩, ⟨129, true, (321041/1000000)⟩, ⟨125, true, (342067/1000000)⟩, ⟨245, true, (9903/31250)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 8, [50, 33, 1, 48, 5, 37, 25], ⟨157, true, (10267/100000)⟩⟩, ⟨.polynomial 10, [3, 49, 38], ⟨245, true, (316897/1000000)⟩⟩, ⟨.polynomial 11, [39, 37, 1], ⟨145, true, (28867/100000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (71133/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [23, 50, 15, 64, 58, 9, 17], ⟨169, true, (27167/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [36, 50, 57, 65, 64, 9, 44], ⟨356, true, (166201/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [36, 18, 62, 63, 26, 46, 3], ⟨156, true, (156121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [36, 1, 7, 64, 16, 49, 43], ⟨468, true, (34127/250000)⟩⟩]
def state10 : List Endpoint := [⟨468, true, (34127/250000)⟩, ⟨156, true, (156121/1000000)⟩, ⟨356, true, (166201/1000000)⟩, ⟨169, true, (27167/200000)⟩, ⟨134, false, (71133/100000)⟩, ⟨145, true, (28867/100000)⟩, ⟨245, true, (316897/1000000)⟩, ⟨157, true, (10267/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [36, 40, 61, 63, 70, 16, 59], ⟨236, true, (119319/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [36, 46, 57, 11, 14, 10, 43], ⟨179, true, (6667/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [33, 5, 55, 57, 13, 53, 51], ⟨346, true, (174153/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [32, 10, 46, 48, 67, 11, 66], ⟨67, true, (11999/125000)⟩⟩, ⟨.polynomial 13, [68, 65, 4], ⟨48, true, (80627/250000)⟩⟩, ⟨.polynomial 14, [4, 60, 51], ⟨123, true, (305319/1000000)⟩⟩, ⟨.polynomial 16, [63, 61, 7], ⟨125, true, (342121/1000000)⟩⟩, ⟨.polynomial 17, [62, 60, 10], ⟨129, true, (64367/200000)⟩⟩]
def state11 : List Endpoint := [⟨129, true, (64367/200000)⟩, ⟨125, true, (342121/1000000)⟩, ⟨123, true, (305319/1000000)⟩, ⟨48, true, (80627/250000)⟩, ⟨67, true, (11999/125000)⟩, ⟨346, true, (174153/1000000)⟩, ⟨179, true, (6667/50000)⟩, ⟨236, true, (119319/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [19, 1, 2, 14, 42], ⟨235, true, (2999/20000)⟩⟩, ⟨.polynomial 3, [3, 59, 68, 60, 39], ⟨234, true, (25037/250000)⟩⟩, ⟨.polynomial 6, [68, 52, 2, 15, 42], ⟨149, true, (82359/500000)⟩⟩, ⟨.polynomial 18, [63, 74, 16, 76, 59, 75, 15], ⟨56, true, (111229/1000000)⟩⟩, ⟨.polynomial 8, [70, 53, 1, 68, 4, 57, 45], ⟨157, true, (25701/250000)⟩⟩, ⟨.polynomial 11, [58, 56, 0], ⟨145, true, (72201/250000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (177799/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [42, 69, 11, 83, 77, 7, 13], ⟨169, true, (68039/500000)⟩⟩]
def state12 : List Endpoint := [⟨169, true, (68039/500000)⟩, ⟨134, false, (177799/250000)⟩, ⟨145, true, (72201/250000)⟩, ⟨157, true, (25701/250000)⟩, ⟨56, true, (111229/1000000)⟩, ⟨149, true, (82359/500000)⟩, ⟨234, true, (25037/250000)⟩, ⟨235, true, (2999/20000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 69, 76, 84, 83, 7, 63], ⟨356, true, (166207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 14, 81, 82, 45, 65, 3], ⟨156, true, (19517/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 1, 6, 83, 13, 68, 62], ⟨468, true, (4267/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 59, 80, 82, 89, 13, 78], ⟨236, true, (29831/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [55, 65, 76, 30, 12, 9, 62], ⟨179, true, (133509/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [52, 5, 74, 76, 11, 72, 70], ⟨346, true, (174157/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 9, 65, 67, 86, 10, 85], ⟨67, true, (19203/200000)⟩⟩, ⟨.polynomial 13, [87, 84, 4], ⟨48, true, (20159/62500)⟩⟩]
def state13 : List Endpoint := [⟨48, true, (20159/62500)⟩, ⟨67, true, (19203/200000)⟩, ⟨346, true, (174157/1000000)⟩, ⟨179, true, (133509/1000000)⟩, ⟨236, true, (29831/250000)⟩, ⟨468, true, (4267/31250)⟩, ⟨156, true, (19517/125000)⟩, ⟨356, true, (166207/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨48, true, (20159/62500)⟩, ⟨67, true, (19203/200000)⟩, ⟨346, true, (174157/1000000)⟩, ⟨179, true, (133509/1000000)⟩, ⟨236, true, (29831/250000)⟩, ⟨156, true, (19517/125000)⟩, ⟨169, true, (68039/500000)⟩, ⟨134, false, (177799/250000)⟩, ⟨145, true, (72201/250000)⟩, ⟨234, true, (25037/250000)⟩, ⟨245, true, (316897/1000000)⟩, ⟨247, true, (130897/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (96653/1000000)⟩, ⟨145, false, (35142653647/62500000000)⟩, ⟨138, false, (69/100)⟩, ⟨125, false, (831927774497/1000000000000)⟩, ⟨249, false, (8694089939/10000000000)⟩, ⟨124, false, (873723/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (750081/1000000)⟩, ⟨35, false, (54751/62500)⟩, ⟨34, false, (6517748337/7812500000)⟩, ⟨29, false, (6093272256831/11000000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (21905345457/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (27357346353/62500000000)⟩, ⟨345, true, (7749/62500)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (474515744831/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23604830293/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 6, 8, 9, 10, 14, 30, 34, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [4, 38, 30], ⟨123, true, (76331/250000)⟩⟩, ⟨.polynomial 16, [41, 39, 6], ⟨125, true, (42767/125000)⟩⟩, ⟨.polynomial 17, [40, 38, 8], ⟨129, true, (161039/500000)⟩⟩, ⟨.polynomial 1, [12, 1, 2, 13, 21], ⟨235, true, (37489/250000)⟩⟩, ⟨.polynomial 3, [3, 37, 46, 38, 19], ⟨234, true, (100149/1000000)⟩⟩, ⟨.polynomial 6, [46, 31, 2, 13, 21], ⟨149, true, (82427/500000)⟩⟩, ⟨.polynomial 18, [41, 52, 14, 54, 38, 53, 13], ⟨56, true, (111267/1000000)⟩⟩, ⟨.polynomial 8, [48, 32, 1, 46, 4, 36, 24], ⟨157, true, (20569/200000)⟩⟩]
def state14 : List Endpoint := [⟨157, true, (20569/200000)⟩, ⟨56, true, (111267/1000000)⟩, ⟨149, true, (82427/500000)⟩, ⟨234, true, (100149/1000000)⟩, ⟨235, true, (37489/250000)⟩, ⟨129, true, (161039/500000)⟩, ⟨125, true, (42767/125000)⟩, ⟨123, true, (76331/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 11, [37, 35, 0], ⟨145, true, (57769/200000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (142231/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [22, 47, 11, 61, 55, 7, 13], ⟨169, true, (17019/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [34, 47, 54, 62, 61, 7, 42], ⟨356, true, (2597/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [34, 14, 59, 60, 25, 44, 3], ⟨156, true, (7807/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [34, 1, 6, 61, 13, 46, 41], ⟨468, true, (136551/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [34, 38, 58, 60, 67, 13, 56], ⟨236, true, (4773/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [34, 44, 54, 26, 12, 9, 41], ⟨179, true, (3339/25000)⟩⟩]
def state15 : List Endpoint := [⟨179, true, (3339/25000)⟩, ⟨236, true, (4773/40000)⟩, ⟨468, true, (136551/1000000)⟩, ⟨156, true, (7807/50000)⟩, ⟨356, true, (2597/15625)⟩, ⟨169, true, (17019/125000)⟩, ⟨134, false, (142231/200000)⟩, ⟨145, true, (57769/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [30, 8, 43, 45, 63, 9, 62], ⟨67, true, (96021/1000000)⟩⟩, ⟨.polynomial 13, [64, 61, 3], ⟨48, true, (322551/1000000)⟩⟩, ⟨.polynomial 14, [3, 56, 48], ⟨123, true, (12213/40000)⟩⟩, ⟨.polynomial 16, [59, 57, 6], ⟨125, true, (17107/50000)⟩⟩, ⟨.polynomial 17, [58, 56, 9], ⟨129, true, (40269/125000)⟩⟩, ⟨.polynomial 1, [16, 1, 2, 31, 39], ⟨235, true, (149957/1000000)⟩⟩, ⟨.polynomial 6, [63, 48, 1, 13, 38], ⟨149, true, (5153/31250)⟩⟩, ⟨.polynomial 18, [58, 69, 14, 71, 55, 70, 13], ⟨56, true, (111279/1000000)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (111279/1000000)⟩, ⟨149, true, (5153/31250)⟩, ⟨235, true, (149957/1000000)⟩, ⟨129, true, (40269/125000)⟩, ⟨125, true, (17107/50000)⟩, ⟨123, true, (12213/40000)⟩, ⟨48, true, (322551/1000000)⟩, ⟨67, true, (96021/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨56, true, (111279/1000000)⟩, ⟨149, true, (5153/31250)⟩, ⟨235, true, (149957/1000000)⟩, ⟨129, true, (40269/125000)⟩, ⟨123, true, (12213/40000)⟩, ⟨48, true, (322551/1000000)⟩, ⟨67, true, (96021/1000000)⟩, ⟨179, true, (3339/25000)⟩, ⟨247, true, (130897/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨145, false, (35142653647/62500000000)⟩, ⟨125, false, (831927774497/1000000000000)⟩, ⟨249, false, (8694089939/10000000000)⟩, ⟨245, false, (69/100)⟩, ⟨35, false, (54751/62500)⟩, ⟨29, false, (6093272256831/11000000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (474515744831/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23604830293/50000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 8, 35, 36, 38, 40, 41, 43, 45, 47, 49, 50, 51, 52, 53, 55, 57, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 8, [27, 16, 1, 26, 3, 20, 12], ⟨157, true, (102857/1000000)⟩⟩, ⟨.polynomial 11, [21, 19, 0], ⟨145, true, (288857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [11, 26, 8, 39, 33, 5, 9], ⟨169, true, (5447/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [18, 26, 32, 40, 39, 5, 24], ⟨356, true, (166209/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [18, 0, 4, 38, 9, 26, 23], ⟨468, true, (136553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [18, 25, 31, 13, 8, 6, 22], ⟨179, true, (16697/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [16, 5, 24, 26, 39, 6, 38], ⟨67, true, (96023/1000000)⟩⟩, ⟨.polynomial 13, [40, 37, 2], ⟨48, true, (322553/1000000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (322553/1000000)⟩, ⟨67, true, (96023/1000000)⟩, ⟨179, true, (16697/125000)⟩, ⟨468, true, (136553/1000000)⟩, ⟨356, true, (166209/1000000)⟩, ⟨169, true, (5447/40000)⟩, ⟨145, true, (288857/1000000)⟩, ⟨157, true, (102857/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 17, [33, 31, 5], ⟨129, true, (12887/40000)⟩⟩, ⟨.polynomial 6, [36, 26, 0, 7, 20], ⟨149, true, (164909/1000000)⟩⟩, ⟨.polynomial 8, [37, 26, 0, 36, 1, 30, 22], ⟨157, true, (102861/1000000)⟩⟩, ⟨.polynomial 11, [31, 29, 0], ⟨145, true, (288861/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [21, 36, 5, 49, 43, 3, 6], ⟨169, true, (136181/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [26, 33, 39, 21, 4, 3, 30], ⟨179, true, (6679/50000)⟩⟩, ⟨.polynomial 17, [39, 37, 1], ⟨129, true, (322181/1000000)⟩⟩, ⟨.polynomial 6, [42, 32, 0, 3, 26], ⟨149, true, (10307/62500)⟩⟩]
def state18 : List Endpoint := [⟨149, true, (10307/62500)⟩, ⟨129, true, (322181/1000000)⟩, ⟨179, true, (6679/50000)⟩, ⟨169, true, (136181/1000000)⟩, ⟨145, true, (288861/1000000)⟩, ⟨157, true, (102861/1000000)⟩, ⟨149, true, (164909/1000000)⟩, ⟨129, true, (12887/40000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 8, [43, 32, 0, 42, 1, 36, 28], ⟨157, true, (51431/500000)⟩⟩, ⟨.polynomial 11, [37, 35, 0], ⟨145, true, (144431/500000)⟩⟩, ⟨.polynomial 12, [0], ⟨134, false, (355569/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [28, 43, 12, 56, 50, 4, 5], ⟨169, true, (136183/1000000)⟩⟩, ⟨.polynomial 17, [45, 43, 0], ⟨129, true, (322183/1000000)⟩⟩]
def state19 : List Endpoint := [⟨129, true, (322183/1000000)⟩, ⟨169, true, (136183/1000000)⟩, ⟨134, false, (355569/500000)⟩, ⟨145, true, (144431/500000)⟩, ⟨157, true, (51431/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-322553/1000000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-12213/40000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-322183/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((355569/500000),[])]
def factor8 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
def factor20 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state19, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (322553/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((322553/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (12213/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((12213/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (322183/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((322183/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨134, false, (355569/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((355569/500000):ℚ):ℝ) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((4951/40000),(554549/1000000)), ((31021/250000),(262899/500000)), ((26589/50000),(437709/500000)), ((212349/500000),(435133/500000)), ((212349/500000),(437709/500000)), ((265221/500000),(436607/500000)), ((31023/250000),(57883/125000)), ((8671/40000),(607747/1000000)), ((3013/8000),(220/251)), ((106151/200000),(220/251)), ((705193/1000000),1), ((4951/40000),(136961/250000)), ((5677/40000),(31657/55000)), ((356391/500000),1)]

def box0 : Box := [((24733/200000),(138809/250000)), ((61993/500000),(131641/250000)), ((265719/500000),(54751/62500)), ((8493/20000),(217701/250000)), ((212309/500000),(54751/62500)), ((530047/1000000),(873723/1000000)), ((7749/62500),(115933/250000)), ((108321/500000),(19069/31250)), ((376383/1000000),(220/251)), ((530629/1000000),(220/251)), ((352099/500000),1), ((24733/200000),(55117/100000)), ((140973/1000000),(31657/55000)), ((71099/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(24733/200000)⟩, ⟨1,0,false,(138809/250000)⟩, ⟨2,11,false,(55117/100000)⟩, ⟨3,11,true,(24733/200000)⟩, ⟨4,1,false,(131641/250000)⟩, ⟨5,12,true,(140973/1000000)⟩, ⟨6,10,true,(352099/500000)⟩, ⟨7,3,false,(217701/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((24733/200000),(138809/250000)), ((61993/500000),(131641/250000)), ((265719/500000),(54751/62500)), ((8493/20000),(217701/250000)), ((212309/500000),(54751/62500)), ((530047/1000000),(873477/1000000)), ((124031/1000000),(115869/250000)), ((43333/200000),(121699/200000)), ((376521/1000000),(220/251)), ((530667/1000000),(220/251)), ((352099/500000),1), ((24733/200000),(55117/100000)), ((140973/1000000),(31657/55000)), ((177959/250000),1)]
def cutGroup1 : List Cut := [⟨8,5,false,(873477/1000000)⟩, ⟨8,13,true,(177959/250000)⟩, ⟨9,6,true,(124031/1000000)⟩, ⟨10,9,true,(530667/1000000)⟩, ⟨11,7,true,(43333/200000)⟩, ⟨12,6,false,(115869/250000)⟩, ⟨13,7,false,(121699/200000)⟩, ⟨14,8,true,(376521/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((24733/200000),(138809/250000)), ((31011/250000),(131641/250000)), ((10633/20000),(437763/500000)), ((212339/500000),(217701/250000)), ((8493/20000),(437763/500000)), ((106071/200000),(873393/1000000)), ((124031/1000000),(115869/250000)), ((43333/200000),(121699/200000)), ((376521/1000000),(220/251)), ((530667/1000000),(220/251)), ((352099/500000),1), ((24733/200000),(55117/100000)), ((140973/1000000),(31657/55000)), ((177959/250000),1)]
def cutGroup2 : List Cut := [⟨15,2,false,(437763/500000)⟩, ⟨16,4,false,(437763/500000)⟩, ⟨17,5,false,(873393/1000000)⟩, ⟨18,1,true,(31011/250000)⟩, ⟨19,4,true,(8493/20000)⟩, ⟨20,3,true,(212339/500000)⟩, ⟨21,2,true,(10633/20000)⟩, ⟨21,5,true,(106071/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((24751/200000),(69341/125000)), ((124059/1000000),(262971/500000)), ((10633/20000),(87551/100000)), ((212339/500000),(217701/250000)), ((8493/20000),(437763/500000)), ((106071/200000),(873393/1000000)), ((124031/1000000),(115869/250000)), ((43333/200000),(121699/200000)), ((376521/1000000),(220/251)), ((530667/1000000),(220/251)), ((352099/500000),1), ((123757/1000000),(548251/1000000)), ((35437/250000),(31657/55000)), ((177959/250000),1)]
def cutGroup3 : List Cut := [⟨0,0,true,(24751/200000)⟩, ⟨22,1,true,(124059/1000000)⟩, ⟨1,0,false,(69341/125000)⟩, ⟨2,11,false,(548251/1000000)⟩, ⟨3,11,true,(123757/1000000)⟩, ⟨4,1,false,(262971/500000)⟩, ⟨5,12,true,(35437/250000)⟩, ⟨6,2,false,(87551/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((24751/200000),(69341/125000)), ((124059/1000000),(262971/500000)), ((10633/20000),(87551/100000)), ((212339/500000),(870397/1000000)), ((8493/20000),(437763/500000)), ((106071/200000),(873259/1000000)), ((62041/500000),(115787/250000)), ((43351/200000),(121699/200000)), ((376521/1000000),(220/251)), ((530729/1000000),(220/251)), ((44063/62500),1), ((123757/1000000),(548251/1000000)), ((35437/250000),(31657/55000)), ((178153/250000),1)]
def cutGroup4 : List Cut := [⟨6,10,true,(44063/62500)⟩, ⟨7,3,false,(870397/1000000)⟩, ⟨8,5,false,(873259/1000000)⟩, ⟨8,13,true,(178153/250000)⟩, ⟨9,6,true,(62041/500000)⟩, ⟨10,9,true,(530729/1000000)⟩, ⟨11,7,true,(43351/200000)⟩, ⟨12,6,false,(115787/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24751/200000),(69341/125000)), ((31021/250000),(262971/500000)), ((10633/20000),(437721/500000)), ((212339/500000),(870397/1000000)), ((212339/500000),(437721/500000)), ((106071/200000),(174649/200000)), ((62041/500000),(115787/250000)), ((43351/200000),(60793/100000)), ((376591/1000000),(220/251)), ((530729/1000000),(220/251)), ((44063/62500),1), ((123757/1000000),(548251/1000000)), ((35437/250000),(31657/55000)), ((178153/250000),1)]
def cutGroup5 : List Cut := [⟨13,7,false,(60793/100000)⟩, ⟨14,8,true,(376591/1000000)⟩, ⟨23,4,false,(87551/100000)⟩, ⟨15,2,false,(437721/500000)⟩, ⟨16,4,false,(437721/500000)⟩, ⟨17,5,false,(174649/200000)⟩, ⟨18,1,true,(31021/250000)⟩, ⟨19,4,true,(212339/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((4951/40000),(554549/1000000)), ((31021/250000),(262899/500000)), ((531759/1000000),(437721/500000)), ((212349/500000),(870397/1000000)), ((212339/500000),(437721/500000)), ((66303/125000),(174649/200000)), ((62041/500000),(115787/250000)), ((43351/200000),(60793/100000)), ((376591/1000000),(220/251)), ((530729/1000000),(220/251)), ((44063/62500),1), ((4951/40000),(136961/250000)), ((35437/250000),(31657/55000)), ((178153/250000),1)]
def cutGroup6 : List Cut := [⟨20,3,true,(212349/500000)⟩, ⟨21,2,true,(531759/1000000)⟩, ⟨21,5,true,(66303/125000)⟩, ⟨0,0,true,(4951/40000)⟩, ⟨1,0,false,(554549/1000000)⟩, ⟨2,11,false,(136961/250000)⟩, ⟨3,11,true,(4951/40000)⟩, ⟨4,1,false,(262899/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((4951/40000),(554549/1000000)), ((31021/250000),(262899/500000)), ((531759/1000000),(437721/500000)), ((212349/500000),(435133/500000)), ((212339/500000),(437721/500000)), ((66303/125000),(436607/500000)), ((31023/250000),(115787/250000)), ((8671/40000),(60793/100000)), ((376591/1000000),(220/251)), ((106151/200000),(220/251)), ((705193/1000000),1), ((4951/40000),(136961/250000)), ((5677/40000),(31657/55000)), ((356391/500000),1)]
def cutGroup7 : List Cut := [⟨5,12,true,(5677/40000)⟩, ⟨6,10,true,(705193/1000000)⟩, ⟨7,3,false,(435133/500000)⟩, ⟨8,5,false,(436607/500000)⟩, ⟨8,13,true,(356391/500000)⟩, ⟨9,6,true,(31023/250000)⟩, ⟨10,9,true,(106151/200000)⟩, ⟨11,7,true,(8671/40000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨12,6,false,(57883/125000)⟩, ⟨13,7,false,(607747/1000000)⟩, ⟨14,8,true,(3013/8000)⟩, ⟨15,2,false,(437709/500000)⟩, ⟨16,4,false,(437709/500000)⟩, ⟨19,4,true,(212349/500000)⟩, ⟨21,2,true,(26589/50000)⟩, ⟨21,5,true,(265221/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state19, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  exact coordinate_bounds p hbox hs hstate19


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRmpmmm
