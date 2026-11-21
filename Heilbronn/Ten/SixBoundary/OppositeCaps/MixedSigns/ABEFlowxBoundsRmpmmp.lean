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

/-! The scalar contradiction of the AB/EF route BoundsRmpmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRmpmmp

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,1) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht19
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb19 = some (Bracket.fact (2,7,9) true))
  let tb20 := (Bracket.fact (2,7,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,4,5,1⟩
def clause : Clause := [[(-1,[34, 15]), (1,[35, 14]), (-1,[13, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (-1,[256, 34]), (1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.supportPent (7,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨2,3,4,5,1⟩
def clause : Clause := [[(-1,[234, 125]), (1,[235, 124]), (-1,[123, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    signed_clause hs C15.terms (by
      have h := p.upper_area.1
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [64, 56, 63, 60, 15], ⟨14, true, (29603/250000)⟩⟩, ⟨.polynomial 1, [50, 34, 49, 36, 4], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 1, [51, 35, 50, 37, 11], ⟨138, true, (99119/1000000)⟩⟩, ⟨.polynomial 2, [2, 29, 60, 32, 16], ⟨148, true, (32193/250000)⟩⟩, ⟨.polynomial 3, [51, 28, 50, 31, 5], ⟨247, true, (22731/200000)⟩⟩, ⟨.polynomial 4, [68, 34, 61, 40, 9], ⟨14, true, (66921/500000)⟩⟩, ⟨.polynomial 5, [69, 27, 57, 38, 8], ⟨15, true, (11851/125000)⟩⟩, ⟨.polynomial 5, [70, 28, 58, 39, 18], ⟨139, true, (99119/1000000)⟩⟩]
def state0 : List Endpoint := [⟨139, true, (99119/1000000)⟩, ⟨15, true, (11851/125000)⟩, ⟨14, true, (66921/500000)⟩, ⟨247, true, (22731/200000)⟩, ⟨148, true, (32193/250000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨234, true, (11851/125000)⟩, ⟨14, true, (29603/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [54, 39, 49, 43, 16], ⟨146, true, (11961/100000)⟩⟩, ⟨.polynomial 7, [44, 59, 0, 70, 40, 66, 19], ⟨346, true, (2033/20000)⟩⟩, ⟨.polynomial 8, [69, 7, 60, 45, 67, 41, 24], ⟨468, true, (56543/500000)⟩⟩, ⟨.polynomial 9, [55, 3, 49, 43, 53, 42, 19], ⟨569, true, (56543/500000)⟩⟩, ⟨.polynomial 10, [44, 71, 5, 2, 75, 40, 27], ⟨146, true, (144837/1000000)⟩⟩, ⟨.polynomial 11, [75, 72, 3], ⟨34, true, (5753/20000)⟩⟩, ⟨.polynomial 12, [73, 64, 3], ⟨48, true, (149543/500000)⟩⟩, ⟨.polynomial 13, [10, 58, 42], ⟨245, true, (59931/200000)⟩⟩]
def state1 : List Endpoint := [⟨245, true, (59931/200000)⟩, ⟨48, true, (149543/500000)⟩, ⟨34, true, (5753/20000)⟩, ⟨146, true, (144837/1000000)⟩, ⟨569, true, (56543/500000)⟩, ⟨468, true, (56543/500000)⟩, ⟨346, true, (2033/20000)⟩, ⟨146, true, (11961/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [60, 54, 4], ⟨259, true, (149543/500000)⟩⟩, ⟨.polynomial 15, [46], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [36, 63, 77, 83, 70, 58, 42], ⟨167, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [36, 63, 74, 84, 5, 17, 55], ⟨346, true, (124667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [36, 0, 79, 82, 13, 52, 49], ⟨156, true, (75869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [35, 52, 74, 83, 6, 54, 17], ⟨468, true, (3177/25000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [35, 49, 76, 80, 40, 39], ⟨27, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,1, false⟩, [36, 50, 77, 81, 89, 29, 28], ⟨127, false, (370407/500000)⟩⟩]
def state2 : List Endpoint := [⟨127, false, (370407/500000)⟩, ⟨27, false, (597/1000)⟩, ⟨468, true, (3177/25000)⟩, ⟨156, true, (75869/500000)⟩, ⟨346, true, (124667/1000000)⟩, ⟨167, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨259, true, (149543/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [36, 2, 74, 83, 37, 24], ⟨456, false, (2321/4000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [35, 44, 75, 78, 92, 74, 73], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [34, 57, 67, 0, 21, 60, 50], ⟨467, true, (9591/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [34, 57, 65, 1, 93, 90, 78], ⟨16, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [34, 15, 69, 73, 11, 53, 49], ⟨569, true, (63527/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [5, 10, 68, 70, 27, 64, 63], ⟨346, true, (134893/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [31, 52, 54, 57, 14, 76], ⟨247, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [6, 51, 4, 58, 25, 24, 3], ⟨17, true, (13057/125000)⟩⟩]
def state3 : List Endpoint := [⟨17, true, (13057/125000)⟩, ⟨247, true, (1828/15625)⟩, ⟨346, true, (134893/1000000)⟩, ⟨569, true, (63527/500000)⟩, ⟨16, true, (28993/250000)⟩, ⟨467, true, (9591/100000)⟩, ⟨236, true, (28993/250000)⟩, ⟨456, false, (2321/4000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨17, true, (13057/125000)⟩, ⟨247, true, (1828/15625)⟩, ⟨346, true, (134893/1000000)⟩, ⟨569, true, (63527/500000)⟩, ⟨16, true, (28993/250000)⟩, ⟨467, true, (9591/100000)⟩, ⟨236, true, (28993/250000)⟩, ⟨456, false, (2321/4000)⟩, ⟨27, false, (597/1000)⟩, ⟨468, true, (3177/25000)⟩, ⟨156, true, (75869/500000)⟩, ⟨167, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (11851/125000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 25, 33, 34, 35, 36, 37, 38, 39, 40, 42, 47, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 75, 76, 78, 80, 82, 83, 91, 94, 97, 98, 99] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 16, [53, 52, 2], ⟨34, true, (320893/1000000)⟩⟩, ⟨.polynomial 17, [54, 5, 37], ⟨13, true, (75493/250000)⟩⟩, ⟨.polynomial 18, [54, 52, 11], ⟨48, true, (7827/25000)⟩⟩, ⟨.polynomial 19, [9, 48, 39], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 20, [5, 50, 37], ⟨245, true, (18937/62500)⟩⟩, ⟨.polynomial 21, [52, 50, 15], ⟨125, true, (168869/500000)⟩⟩, ⟨.polynomial 22, [53, 49, 9], ⟨259, true, (156527/500000)⟩⟩, ⟨.polynomial 23, [52, 51, 18], ⟨127, true, (304069/1000000)⟩⟩]
def state4 : List Endpoint := [⟨127, true, (304069/1000000)⟩, ⟨259, true, (156527/500000)⟩, ⟨125, true, (168869/500000)⟩, ⟨245, true, (18937/62500)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (7827/25000)⟩, ⟨13, true, (75493/250000)⟩, ⟨34, true, (320893/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [41, 13, 34], ⟨456, true, (28191/100000)⟩⟩, ⟨.polynomial 1, [5, 47, 58, 49, 25], ⟨234, true, (6119/62500)⟩⟩, ⟨.polynomial 3, [5, 40, 58, 43, 24], ⟨247, true, (117531/1000000)⟩⟩, ⟨.polynomial 4, [9, 45, 24, 51, 28], ⟨14, true, (142029/1000000)⟩⟩, ⟨.polynomial 5, [10, 39, 63, 49, 27], ⟨15, true, (6119/62500)⟩⟩, ⟨.polynomial 25, [8, 66, 4, 69, 60, 12, 36], ⟨246, true, (24027/250000)⟩⟩, ⟨.polynomial 26, [55, 18, 48, 67, 51, 66, 26], ⟨56, true, (110597/1000000)⟩⟩, ⟨.polynomial 10, [52, 67, 2, 17, 13, 6, 38], ⟨146, true, (19653/125000)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (19653/125000)⟩, ⟨56, true, (110597/1000000)⟩, ⟨246, true, (24027/250000)⟩, ⟨15, true, (6119/62500)⟩, ⟨14, true, (142029/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨234, true, (6119/62500)⟩, ⟨456, true, (28191/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 27, [6, 26, 56, 63, 12, 7, 35], ⟨356, true, (79553/500000)⟩⟩, ⟨.polynomial 13, [6, 63, 50], ⟨245, true, (303531/1000000)⟩⟩, ⟨.polynomial 28, [60, 26], ⟨79, true, (116181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [43, 5, 71, 73, 6, 13, 53], ⟨156, true, (77319/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [44, 6, 72, 74, 20, 12, 50], ⟨167, true, (30761/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [44, 4, 6, 74, 18, 59, 53], ⟨468, true, (2659/20000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [44, 47, 72, 26, 78, 18, 71], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [44, 59, 68, 0, 12, 62, 53], ⟨467, true, (12057/125000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (12057/125000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨468, true, (2659/20000)⟩, ⟨167, true, (30761/250000)⟩, ⟨156, true, (77319/500000)⟩, ⟨79, true, (116181/1000000)⟩, ⟨245, true, (303531/1000000)⟩, ⟨356, true, (79553/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 59, 67, 1, 79, 22, 75], ⟨16, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [44, 9, 70, 11, 18, 56, 52], ⟨569, true, (16559/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [44, 6, 71, 73, 16, 67, 66], ⟨346, true, (136919/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [41, 55, 57, 60, 9, 75], ⟨247, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [35, 54, 4, 61, 16, 15, 3], ⟨17, true, (54163/500000)⟩⟩, ⟨.polynomial 16, [82, 81, 2], ⟨34, true, (322919/1000000)⟩⟩, ⟨.polynomial 17, [83, 5, 66], ⟨13, true, (304809/1000000)⟩⟩, ⟨.polynomial 18, [83, 81, 9], ⟨48, true, (6379/20000)⟩⟩]
def state7 : List Endpoint := [⟨48, true, (6379/20000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨34, true, (322919/1000000)⟩, ⟨17, true, (54163/500000)⟩, ⟨247, true, (58809/500000)⟩, ⟨346, true, (136919/1000000)⟩, ⟨569, true, (16559/125000)⟩, ⟨16, true, (118809/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 19, [9, 77, 68], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 20, [5, 79, 66], ⟨245, true, (151809/500000)⟩⟩, ⟨.polynomial 21, [81, 79, 14], ⟨125, true, (170319/500000)⟩⟩, ⟨.polynomial 22, [82, 78, 9], ⟨259, true, (39809/125000)⟩⟩, ⟨.polynomial 23, [81, 80, 15], ⟨127, true, (77261/250000)⟩⟩, ⟨.polynomial 24, [70, 13, 63], ⟨456, true, (35307/125000)⟩⟩, ⟨.polynomial 1, [5, 76, 87, 78, 54], ⟨234, true, (98287/1000000)⟩⟩, ⟨.polynomial 3, [5, 69, 87, 72, 53], ⟨247, true, (1838/15625)⟩⟩]
def state8 : List Endpoint := [⟨247, true, (1838/15625)⟩, ⟨234, true, (98287/1000000)⟩, ⟨456, true, (35307/125000)⟩, ⟨127, true, (77261/250000)⟩, ⟨259, true, (39809/125000)⟩, ⟨125, true, (170319/500000)⟩, ⟨245, true, (151809/500000)⟩, ⟨123, true, (304809/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨247, true, (1838/15625)⟩, ⟨234, true, (98287/1000000)⟩, ⟨456, true, (35307/125000)⟩, ⟨127, true, (77261/250000)⟩, ⟨259, true, (39809/125000)⟩, ⟨125, true, (170319/500000)⟩, ⟨245, true, (151809/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (6379/20000)⟩, ⟨13, true, (304809/1000000)⟩, ⟨34, true, (322919/1000000)⟩, ⟨17, true, (54163/500000)⟩, ⟨346, true, (136919/1000000)⟩, ⟨16, true, (118809/1000000)⟩, ⟨156, true, (77319/500000)⟩, ⟨79, true, (116181/1000000)⟩, ⟨15, true, (6119/62500)⟩, ⟨456, false, (2321/4000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 20, 21, 27, 47, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 4, [9, 39, 16, 45, 22], ⟨14, true, (9027/62500)⟩⟩, ⟨.polynomial 5, [10, 33, 57, 43, 21], ⟨15, true, (98287/1000000)⟩⟩, ⟨.polynomial 25, [8, 60, 4, 63, 54, 12, 30], ⟨246, true, (1507/15625)⟩⟩, ⟨.polynomial 26, [49, 16, 42, 61, 45, 60, 21], ⟨56, true, (111083/1000000)⟩⟩, ⟨.polynomial 10, [46, 61, 2, 16, 13, 6, 32], ⟨146, true, (158613/1000000)⟩⟩, ⟨.polynomial 27, [6, 19, 50, 57, 12, 7, 29], ⟨356, true, (160599/1000000)⟩⟩, ⟨.polynomial 13, [6, 57, 44], ⟨245, true, (18977/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [36, 4, 64, 66, 5, 12, 46], ⟨156, true, (38827/250000)⟩⟩]
def state9 : List Endpoint := [⟨156, true, (38827/250000)⟩, ⟨245, true, (18977/62500)⟩, ⟨356, true, (160599/1000000)⟩, ⟨146, true, (158613/1000000)⟩, ⟨56, true, (111083/1000000)⟩, ⟨246, true, (1507/15625)⟩, ⟨15, true, (98287/1000000)⟩, ⟨14, true, (9027/62500)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [37, 5, 65, 67, 19, 11, 43], ⟨167, true, (124261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [37, 3, 5, 67, 17, 52, 46], ⟨468, true, (84/625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [37, 40, 65, 23, 71, 17, 64], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [37, 52, 61, 0, 11, 55, 46], ⟨467, true, (9647/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [37, 52, 60, 1, 72, 21, 68], ⟨16, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [37, 8, 63, 10, 17, 49, 45], ⟨569, true, (66901/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [37, 6, 64, 66, 15, 60, 59], ⟨346, true, (137217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [34, 48, 50, 53, 8, 68], ⟨247, true, (23527/200000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (23527/200000)⟩, ⟨346, true, (137217/1000000)⟩, ⟨569, true, (66901/500000)⟩, ⟨16, true, (2979/25000)⟩, ⟨467, true, (9647/100000)⟩, ⟨236, true, (2979/25000)⟩, ⟨468, true, (84/625)⟩, ⟨167, true, (124261/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [33, 47, 4, 54, 15, 14, 3], ⟨17, true, (27257/250000)⟩⟩, ⟨.polynomial 16, [75, 74, 2], ⟨34, true, (323217/1000000)⟩⟩, ⟨.polynomial 17, [76, 5, 59], ⟨13, true, (7629/25000)⟩⟩, ⟨.polynomial 18, [76, 74, 9], ⟨48, true, (801/2500)⟩⟩, ⟨.polynomial 19, [9, 70, 61], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 20, [5, 72, 59], ⟨245, true, (60727/200000)⟩⟩, ⟨.polynomial 21, [74, 72, 14], ⟨125, true, (85327/250000)⟩⟩, ⟨.polynomial 22, [75, 71, 9], ⟨259, true, (159901/500000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (159901/500000)⟩, ⟨125, true, (85327/250000)⟩, ⟨245, true, (60727/200000)⟩, ⟨123, true, (7629/25000)⟩, ⟨48, true, (801/2500)⟩, ⟨13, true, (7629/25000)⟩, ⟨34, true, (323217/1000000)⟩, ⟨17, true, (27257/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [74, 73, 15], ⟨127, true, (310261/1000000)⟩⟩, ⟨.polynomial 24, [63, 13, 56], ⟨456, true, (28247/100000)⟩⟩, ⟨.polynomial 1, [5, 69, 80, 71, 47], ⟨234, true, (49167/500000)⟩⟩, ⟨.polynomial 4, [8, 66, 25, 72, 49], ⟨14, true, (144729/1000000)⟩⟩, ⟨.polynomial 5, [9, 60, 84, 70, 48], ⟨15, true, (49167/500000)⟩⟩, ⟨.polynomial 25, [7, 87, 3, 90, 81, 11, 57], ⟨246, true, (96483/1000000)⟩⟩, ⟨.polynomial 26, [76, 17, 69, 88, 72, 87, 48], ⟨56, true, (13893/125000)⟩⟩, ⟨.polynomial 10, [73, 88, 2, 16, 12, 5, 59], ⟨146, true, (158771/1000000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (158771/1000000)⟩, ⟨56, true, (13893/125000)⟩, ⟨246, true, (96483/1000000)⟩, ⟨15, true, (49167/500000)⟩, ⟨14, true, (144729/1000000)⟩, ⟨234, true, (49167/500000)⟩, ⟨456, true, (28247/100000)⟩, ⟨127, true, (310261/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [5, 24, 77, 84, 11, 6, 56], ⟨356, true, (160801/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [62, 3, 90, 92, 4, 10, 72], ⟨156, true, (155433/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [63, 4, 91, 93, 17, 9, 69], ⟨167, true, (31131/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 2, 4, 93, 15, 78, 72], ⟨468, true, (67359/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 66, 91, 23, 97, 15, 90], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [63, 78, 87, 0, 21, 81, 72], ⟨467, true, (96471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 78, 86, 1, 98, 19, 94], ⟨16, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 7, 89, 9, 15, 75, 71], ⟨569, true, (134083/1000000)⟩⟩]
def state13 : List Endpoint := [⟨569, true, (134083/1000000)⟩, ⟨16, true, (119203/1000000)⟩, ⟨467, true, (96471/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨468, true, (67359/500000)⟩, ⟨167, true, (31131/250000)⟩, ⟨156, true, (155433/1000000)⟩, ⟨356, true, (160801/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨569, true, (134083/1000000)⟩, ⟨16, true, (119203/1000000)⟩, ⟨467, true, (96471/1000000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨468, true, (67359/500000)⟩, ⟨167, true, (31131/250000)⟩, ⟨156, true, (155433/1000000)⟩, ⟨15, true, (49167/500000)⟩, ⟨14, true, (144729/1000000)⟩, ⟨234, true, (49167/500000)⟩, ⟨245, true, (60727/200000)⟩, ⟨79, true, (116181/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 11, 12, 13, 18, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [18, 6, 43, 45, 9, 39, 38], ⟨346, true, (68627/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [13, 26, 3, 33, 9, 8, 2], ⟨17, true, (54557/500000)⟩⟩, ⟨.polynomial 16, [52, 51, 1], ⟨34, true, (161627/500000)⟩⟩, ⟨.polynomial 17, [53, 4, 38], ⟨13, true, (305203/1000000)⟩⟩, ⟨.polynomial 18, [53, 51, 8], ⟨48, true, (160359/500000)⟩⟩, ⟨.polynomial 19, [8, 48, 40], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 21, [51, 49, 12], ⟨125, true, (341433/1000000)⟩⟩, ⟨.polynomial 22, [52, 48, 7], ⟨259, true, (320083/1000000)⟩⟩]
def state14 : List Endpoint := [⟨259, true, (320083/1000000)⟩, ⟨125, true, (341433/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨48, true, (160359/500000)⟩, ⟨13, true, (305203/1000000)⟩, ⟨34, true, (161627/500000)⟩, ⟨17, true, (54557/500000)⟩, ⟨346, true, (68627/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 23, [51, 50, 13], ⟨127, true, (77631/250000)⟩⟩, ⟨.polynomial 24, [41, 11, 34], ⟨456, true, (282471/1000000)⟩⟩, ⟨.polynomial 1, [4, 47, 56, 48, 26], ⟨234, true, (4917/50000)⟩⟩, ⟨.polynomial 4, [7, 44, 18, 49, 28], ⟨14, true, (28953/200000)⟩⟩, ⟨.polynomial 5, [8, 38, 60, 48, 27], ⟨15, true, (4917/50000)⟩⟩, ⟨.polynomial 25, [23, 63, 3, 66, 58, 10, 35], ⟨246, true, (96487/1000000)⟩⟩, ⟨.polynomial 26, [53, 15, 47, 64, 50, 63, 27], ⟨56, true, (111151/1000000)⟩⟩, ⟨.polynomial 10, [51, 64, 2, 14, 11, 5, 37], ⟨146, true, (158791/1000000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (158791/1000000)⟩, ⟨56, true, (111151/1000000)⟩, ⟨246, true, (96487/1000000)⟩, ⟨15, true, (4917/50000)⟩, ⟨14, true, (28953/200000)⟩, ⟨234, true, (4917/50000)⟩, ⟨456, true, (282471/1000000)⟩, ⟨127, true, (77631/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 27, [5, 22, 54, 61, 10, 6, 35], ⟨356, true, (16083/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [40, 3, 66, 68, 4, 10, 50], ⟨156, true, (77727/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [41, 4, 67, 69, 16, 9, 47], ⟨167, true, (124571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [41, 2, 4, 69, 14, 56, 50], ⟨468, true, (2106/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [41, 44, 67, 21, 73, 14, 66], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 55, 62, 0, 73, 17, 69], ⟨16, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 6, 65, 8, 14, 52, 48], ⟨569, true, (134139/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [41, 5, 66, 68, 12, 62, 61], ⟨346, true, (68629/500000)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (68629/500000)⟩, ⟨569, true, (134139/1000000)⟩, ⟨16, true, (14901/125000)⟩, ⟨236, true, (14901/125000)⟩, ⟨468, true, (2106/15625)⟩, ⟨167, true, (124571/1000000)⟩, ⟨156, true, (77727/500000)⟩, ⟨356, true, (16083/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [36, 49, 26, 56, 12, 11, 2], ⟨17, true, (873/8000)⟩⟩, ⟨.polynomial 17, [75, 3, 60], ⟨13, true, (38151/125000)⟩⟩, ⟨.polynomial 18, [75, 73, 6], ⟨48, true, (20049/62500)⟩⟩, ⟨.polynomial 19, [6, 70, 62], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 21, [73, 71, 10], ⟨125, true, (170727/500000)⟩⟩, ⟨.polynomial 22, [74, 70, 6], ⟨259, true, (320139/1000000)⟩⟩, ⟨.polynomial 23, [73, 72, 11], ⟨127, true, (310571/1000000)⟩⟩, ⟨.polynomial 29, [20, 2, 3, 41, 50], ⟨235, true, (3601/25000)⟩⟩]
def state17 : List Endpoint := [⟨235, true, (3601/25000)⟩, ⟨127, true, (310571/1000000)⟩, ⟨259, true, (320139/1000000)⟩, ⟨125, true, (170727/500000)⟩, ⟨123, true, (38151/125000)⟩, ⟨48, true, (20049/62500)⟩, ⟨13, true, (38151/125000)⟩, ⟨17, true, (873/8000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 4, [6, 65, 19, 70, 49], ⟨14, true, (14477/100000)⟩⟩, ⟨.polynomial 26, [72, 11, 66, 83, 69, 82, 46], ⟨56, true, (6947/62500)⟩⟩, ⟨.polynomial 10, [70, 83, 21, 10, 8, 24, 56], ⟨146, true, (158793/1000000)⟩⟩, ⟨.polynomial 27, [24, 17, 73, 80, 7, 25, 54], ⟨356, true, (80417/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 5,1, false⟩, [59, 22, 85, 87, 23, 7, 69], ⟨156, true, (155457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [60, 23, 86, 88, 12, 6, 66], ⟨167, true, (124579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 2, 4, 88, 11, 75, 69], ⟨468, true, (134797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 63, 86, 17, 92, 11, 85], ⟨236, true, (119209/1000000)⟩⟩]
def state18 : List Endpoint := [⟨236, true, (119209/1000000)⟩, ⟨468, true, (134797/1000000)⟩, ⟨167, true, (124579/1000000)⟩, ⟨156, true, (155457/1000000)⟩, ⟨356, true, (80417/500000)⟩, ⟨146, true, (158793/1000000)⟩, ⟨56, true, (6947/62500)⟩, ⟨14, true, (14477/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨236, true, (119209/1000000)⟩, ⟨468, true, (134797/1000000)⟩, ⟨167, true, (124579/1000000)⟩, ⟨156, true, (155457/1000000)⟩, ⟨146, true, (158793/1000000)⟩, ⟨56, true, (6947/62500)⟩, ⟨14, true, (14477/100000)⟩, ⟨235, true, (3601/25000)⟩, ⟨259, true, (320139/1000000)⟩, ⟨13, true, (38151/125000)⟩, ⟨246, true, (96487/1000000)⟩, ⟨15, true, (4917/50000)⟩, ⟨456, true, (282471/1000000)⟩, ⟨467, true, (96471/1000000)⟩, ⟨79, true, (116181/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨134, false, (721/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 5, 6, 7, 8, 10, 14, 26, 27, 30, 42, 51, 52, 53, 54, 55, 56, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [21, 32, 38, 0, 49, 9, 45], ⟨16, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [21, 5, 41, 11, 9, 30, 26], ⟨569, true, (2683/20000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [17, 26, 15, 33, 8, 13, 1], ⟨17, true, (54563/500000)⟩⟩, ⟨.polynomial 17, [50, 2, 36], ⟨13, true, (305209/1000000)⟩⟩, ⟨.polynomial 18, [50, 48, 5], ⟨48, true, (320797/1000000)⟩⟩, ⟨.polynomial 19, [5, 45, 38], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 30, [6, 44, 38], ⟨239, true, (305209/1000000)⟩⟩, ⟨.polynomial 22, [49, 45, 5], ⟨259, true, (6403/20000)⟩⟩]
def state19 : List Endpoint := [⟨259, true, (6403/20000)⟩, ⟨239, true, (305209/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨48, true, (320797/1000000)⟩, ⟨13, true, (305209/1000000)⟩, ⟨17, true, (54563/500000)⟩, ⟨569, true, (2683/20000)⟩, ⟨16, true, (119209/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [48, 47, 10], ⟨127, true, (310579/1000000)⟩⟩, ⟨.polynomial 1, [3, 44, 52, 45, 28], ⟨234, true, (98341/1000000)⟩⟩, ⟨.polynomial 5, [6, 35, 55, 44, 28], ⟨15, true, (98341/1000000)⟩⟩, ⟨.polynomial 27, [1, 14, 47, 53, 5, 23, 31], ⟨356, true, (32167/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [35, 22, 58, 60, 9, 3, 40], ⟨167, true, (6229/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [35, 1, 18, 60, 8, 48, 43], ⟨468, true, (337/2500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [34, 18, 54, 24, 6, 43, 39], ⟨569, true, (16769/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [32, 41, 43, 46, 5, 22, 9], ⟨237, true, (139149/1000000)⟩⟩]
def state20 : List Endpoint := [⟨237, true, (139149/1000000)⟩, ⟨569, true, (16769/125000)⟩, ⟨468, true, (337/2500)⟩, ⟨167, true, (6229/50000)⟩, ⟨356, true, (32167/200000)⟩, ⟨15, true, (98341/1000000)⟩, ⟨234, true, (98341/1000000)⟩, ⟨127, true, (310579/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [31, 40, 29, 47, 22, 5, 15], ⟨17, true, (109127/1000000)⟩⟩, ⟨.polynomial 18, [63, 61, 3], ⟨48, true, (401/1250)⟩⟩, ⟨.polynomial 22, [60, 56, 3], ⟨259, true, (40019/125000)⟩⟩, ⟨.polynomial 23, [59, 58, 6], ⟨127, true, (15529/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [43, 30, 66, 68, 3, 0, 48], ⟨167, true, (124581/1000000)⟩⟩, ⟨.polynomial 23, [61, 60, 0], ⟨127, true, (310581/1000000)⟩⟩]
def state21 : List Endpoint := [⟨127, true, (310581/1000000)⟩, ⟨167, true, (124581/1000000)⟩, ⟨127, true, (15529/50000)⟩, ⟨259, true, (40019/125000)⟩, ⟨48, true, (401/1250)⟩, ⟨17, true, (109127/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-305209/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-401/1250),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-305209/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305209/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-40019/125000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-119209/1000000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-119209/1000000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-139149/1000000),[])]
def factor12 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-109127/1000000),[])]
def factor13 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-116181/1000000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-310581/1000000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-279/1000),[])]
def factor20 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor21 : Polynomial := [(-1,[6]), (1,[1])]
def factor22 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor24 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((721/1000),[])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
def factor36 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (2,4,5,9) [6, 7] false
end CoordinateRelation37
def factor37 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 13]), (-1,[1, 13]), (-1,[12])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (401/1250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((401/1250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (40019/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((40019/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨16, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨237, true, (139149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((139149/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (109127/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((109127/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (116181/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((116181/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (310581/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((310581/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (721/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((721/1000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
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
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,4,5,9) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((6113/40000),(104853/200000)), ((5729/20000),(521443/1000000)), ((152141/250000),(430897/500000)), ((65167/125000),(825729/1000000)), ((7852/15625),(430897/500000)), ((571803/1000000),(436571/500000)), ((5729/20000),(521443/1000000)), ((15333/62500),(505853/1000000)), ((244753/500000),(220/251)), ((602401/1000000),(220/251)), ((786373/1000000),1), ((6113/40000),(268787/500000)), ((129109/1000000),(531397/1000000)), ((365189/500000),1)]

def box0 : Box := [((31/251),(528279/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((471721/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(111139/200000)), ((31/251),(556343/1000000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(528279/1000000)⟩, ⟨0,5,true,(471721/1000000)⟩, ⟨1,11,false,(111139/200000)⟩, ⟨2,1,false,(285643/500000)⟩, ⟨2,2,true,(214357/500000)⟩, ⟨3,1,false,(528279/1000000)⟩, ⟨3,2,true,(471721/1000000)⟩, ⟨4,12,false,(556343/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(528279/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((471721/1000000),(220/251)), ((79157/500000),(153019/250000)), ((79157/500000),(153019/250000)), ((31/251),(220/251)), ((36959/200000),(220/251)), ((81533/125000),1), ((31/251),(111139/200000)), ((31/251),(556343/1000000)), ((81533/125000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(81533/125000)⟩, ⟨6,13,true,(134601/250000)⟩, ⟨7,13,true,(81533/125000)⟩, ⟨8,7,true,(79157/500000)⟩, ⟨9,6,true,(79157/500000)⟩, ⟨10,6,false,(153019/250000)⟩, ⟨10,7,false,(153019/250000)⟩, ⟨11,9,true,(36959/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(528279/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((471721/1000000),(220/251)), ((43301/200000),(153019/250000)), ((43301/200000),(153019/250000)), ((80501/200000),(220/251)), ((26163/50000),(220/251)), ((81533/125000),1), ((31/251),(111139/200000)), ((31/251),(556343/1000000)), ((81533/125000),1)]
def cutGroup2 : List Cut := [⟨12,8,true,(5797/40000)⟩, ⟨13,9,true,(26163/50000)⟩, ⟨14,7,true,(43301/200000)⟩, ⟨15,6,true,(43301/200000)⟩, ⟨16,8,true,(2361/12500)⟩, ⟨17,8,true,(41019/200000)⟩, ⟨18,8,true,(373961/1000000)⟩, ⟨19,8,true,(80501/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((140911/1000000),(528279/1000000)), ((43301/200000),(528279/1000000)), ((21711/40000),(220/251)), ((94959/200000),(220/251)), ((23343/55000),(220/251)), ((21711/40000),(220/251)), ((43301/200000),(528279/1000000)), ((43301/200000),(153019/250000)), ((419561/1000000),(220/251)), ((26163/50000),(220/251)), ((81533/125000),1), ((31/251),(111139/200000)), ((12643/100000),(556343/1000000)), ((81533/125000),1)]
def cutGroup3 : List Cut := [⟨20,8,true,(419561/1000000)⟩, ⟨21,1,true,(43301/200000)⟩, ⟨21,6,false,(528279/1000000)⟩, ⟨22,3,true,(94959/200000)⟩, ⟨23,2,true,(21711/40000)⟩, ⟨23,5,true,(21711/40000)⟩, ⟨24,0,true,(140911/1000000)⟩, ⟨25,12,true,(12643/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((140911/1000000),(528279/1000000)), ((43301/200000),(528279/1000000)), ((7059/12500),(87357/100000)), ((94959/200000),(429187/500000)), ((23343/55000),(220/251)), ((21711/40000),(876011/1000000)), ((43301/200000),(528279/1000000)), ((43301/200000),(276221/500000)), ((419561/1000000),(220/251)), ((26163/50000),(220/251)), ((740803/1000000),1), ((140911/1000000),(111139/200000)), ((12643/100000),(556343/1000000)), ((44677/62500),1)]
def cutGroup4 : List Cut := [⟨26,11,true,(140911/1000000)⟩, ⟨3,2,true,(7059/12500)⟩, ⟨5,2,false,(87357/100000)⟩, ⟨5,10,true,(740803/1000000)⟩, ⟨27,3,false,(429187/500000)⟩, ⟨7,5,false,(876011/1000000)⟩, ⟨7,13,true,(44677/62500)⟩, ⟨10,7,false,(276221/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((70769/500000),(528279/1000000)), ((43301/200000),(528279/1000000)), ((7059/12500),(108783/125000)), ((94959/200000),(429187/500000)), ((23343/55000),(87357/100000)), ((21711/40000),(876011/1000000)), ((259743/1000000),(528279/1000000)), ((233911/1000000),(276221/500000)), ((214651/500000),(220/251)), ((57619/100000),(220/251)), ((740803/1000000),1), ((70769/500000),(111139/200000)), ((12643/100000),(556343/1000000)), ((44677/62500),1)]
def cutGroup5 : List Cut := [⟨13,9,true,(57619/100000)⟩, ⟨14,7,true,(233911/1000000)⟩, ⟨15,6,true,(259743/1000000)⟩, ⟨18,8,true,(214651/500000)⟩, ⟨28,4,false,(87357/100000)⟩, ⟨29,0,true,(70769/500000)⟩, ⟨30,11,true,(70769/500000)⟩, ⟨31,2,false,(108783/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((70769/500000),(528279/1000000)), ((259743/1000000),(528279/1000000)), ((7059/12500),(108783/125000)), ((7852/15625),(429187/500000)), ((94959/200000),(108783/125000)), ((558179/1000000),(874973/1000000)), ((259743/1000000),(528279/1000000)), ((233911/1000000),(276221/500000)), ((462799/1000000),(220/251)), ((57619/100000),(220/251)), ((740803/1000000),1), ((70769/500000),(111139/200000)), ((317/2500),(556343/1000000)), ((44677/62500),1)]
def cutGroup6 : List Cut := [⟨32,4,false,(108783/125000)⟩, ⟨33,5,false,(874973/1000000)⟩, ⟨34,12,true,(317/2500)⟩, ⟨20,8,true,(462799/1000000)⟩, ⟨21,1,true,(259743/1000000)⟩, ⟨35,4,true,(94959/200000)⟩, ⟨22,3,true,(7852/15625)⟩, ⟨23,5,true,(558179/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((19041/125000),(104853/200000)), ((259743/1000000),(521443/1000000)), ((152141/250000),(108783/125000)), ((7852/15625),(429187/500000)), ((94959/200000),(108783/125000)), ((558179/1000000),(874973/1000000)), ((259743/1000000),(528279/1000000)), ((233911/1000000),(276221/500000)), ((462799/1000000),(220/251)), ((57619/100000),(220/251)), ((740803/1000000),1), ((19041/125000),(268787/500000)), ((128693/1000000),(556343/1000000)), ((44677/62500),1)]
def cutGroup7 : List Cut := [⟨24,0,true,(19041/125000)⟩, ⟨0,0,false,(104853/200000)⟩, ⟨1,11,false,(268787/500000)⟩, ⟨25,12,true,(128693/1000000)⟩, ⟨26,11,true,(19041/125000)⟩, ⟨2,2,true,(70619/125000)⟩, ⟨3,1,false,(521443/1000000)⟩, ⟨3,2,true,(152141/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((19041/125000),(104853/200000)), ((259743/1000000),(521443/1000000)), ((152141/250000),(868281/1000000)), ((7852/15625),(825729/1000000)), ((94959/200000),(108783/125000)), ((558179/1000000),(874591/1000000)), ((259743/1000000),(528279/1000000)), ((233911/1000000),(505853/1000000)), ((477221/1000000),(220/251)), ((57619/100000),(220/251)), ((786373/1000000),1), ((19041/125000),(268787/500000)), ((128693/1000000),(17191/31250)), ((365189/500000),1)]
def cutGroup8 : List Cut := [⟨4,12,false,(17191/31250)⟩, ⟨5,2,false,(868281/1000000)⟩, ⟨5,10,true,(786373/1000000)⟩, ⟨27,3,false,(825729/1000000)⟩, ⟨7,5,false,(874591/1000000)⟩, ⟨7,13,true,(365189/500000)⟩, ⟨10,7,false,(505853/1000000)⟩, ⟨36,8,true,(477221/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((6113/40000),(104853/200000)), ((259743/1000000),(521443/1000000)), ((152141/250000),(430897/500000)), ((7852/15625),(825729/1000000)), ((94959/200000),(868281/1000000)), ((558179/1000000),(874591/1000000)), ((5729/20000),(528279/1000000)), ((15333/62500),(505853/1000000)), ((48229/100000),(220/251)), ((602401/1000000),(220/251)), ((786373/1000000),1), ((6113/40000),(268787/500000)), ((128693/1000000),(17191/31250)), ((365189/500000),1)]
def cutGroup9 : List Cut := [⟨13,9,true,(602401/1000000)⟩, ⟨14,7,true,(15333/62500)⟩, ⟨15,6,true,(5729/20000)⟩, ⟨18,8,true,(48229/100000)⟩, ⟨28,4,false,(868281/1000000)⟩, ⟨29,0,true,(6113/40000)⟩, ⟨30,11,true,(6113/40000)⟩, ⟨31,2,false,(430897/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((6113/40000),(104853/200000)), ((5729/20000),(521443/1000000)), ((152141/250000),(430897/500000)), ((65167/125000),(825729/1000000)), ((7852/15625),(430897/500000)), ((558179/1000000),(436571/500000)), ((5729/20000),(521443/1000000)), ((15333/62500),(505853/1000000)), ((244753/500000),(220/251)), ((602401/1000000),(220/251)), ((786373/1000000),1), ((6113/40000),(268787/500000)), ((129109/1000000),(17191/31250)), ((365189/500000),1)]
def cutGroup10 : List Cut := [⟨32,4,false,(430897/500000)⟩, ⟨33,5,false,(436571/500000)⟩, ⟨34,12,true,(129109/1000000)⟩, ⟨20,8,true,(244753/500000)⟩, ⟨21,1,true,(5729/20000)⟩, ⟨21,6,false,(521443/1000000)⟩, ⟨35,4,true,(7852/15625)⟩, ⟨22,3,true,(65167/125000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,5,true,(571803/1000000)⟩, ⟨37,12,false,(531397/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state21, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  exact coordinate_bounds p hs hstate21


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,1) false, Bracket.fact (6,8,1) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-152090809897/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((11078981633/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-511545173731/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-286232248589/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((1840508619/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((1962324412697/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((520722611651/7843750000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-8370592823/250000000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-39634336119/1000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-40928573589/500000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-50234517307/500000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((39510739551/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (6,8,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  let tb17 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,9) false) :: tb12
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht12 (by rfl)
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
          [(1,[2, 13]), (-1,[1, 13])] ((35959/62500))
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

def seeds : List Endpoint := [⟨169, false, (99941923063/250000000000)⟩, ⟨456, false, (29928559311/62500000000)⟩, ⟨145, false, (235844578899/500000000000)⟩, ⟨139, false, (672872004209/1000000000000)⟩, ⟨135, false, (430897/500000)⟩, ⟨125, false, (409308876421/500000000000)⟩, ⟨124, false, (17191210923/20000000000)⟩, ⟨245, false, (37556297487/62500000000)⟩, ⟨239, false, (35959/62500)⟩, ⟨123, false, (15698656589/31250000000)⟩, ⟨235, false, (35959/62500)⟩, ⟨234, false, (29692389111/62500000000)⟩, ⟨18, false, (720317/1000000)⟩, ⟨58, false, (33887/40000)⟩, ⟨15, false, (310382434349/500000000000)⟩, ⟨45, false, (10343561003/15625000000)⟩, ⟨39, false, (32452043139/40000000000)⟩, ⟨13, false, (310382434349/500000000000)⟩, ⟨24, false, (85182661569/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (64497439361/125000000000)⟩, ⟨349, true, (13659523613/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264155421101/500000000000)⟩, ⟨345, true, (69103/500000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (286232248589/1000000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (205002024317/500000000000)⟩, ⟨124, true, (545487336119/1000000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (27648651823/50000000000)⟩, ⟨28, true, (4807098149/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (99941923063/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((99941923063/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (29928559311/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((29928559311/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (235844578899/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((235844578899/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (672872004209/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((672872004209/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (430897/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((430897/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (409308876421/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((409308876421/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (17191210923/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((17191210923/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (37556297487/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((37556297487/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (35959/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((35959/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (15698656589/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((15698656589/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (35959/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((35959/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (29692389111/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((29692389111/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (720317/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((720317/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (33887/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((33887/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (310382434349/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((310382434349/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (10343561003/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((10343561003/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (32452043139/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((32452043139/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (310382434349/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((310382434349/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (85182661569/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((85182661569/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (64497439361/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-64497439361/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (13659523613/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-13659523613/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (264155421101/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-264155421101/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (69103/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-69103/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,7) false (286232248589/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
              [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-286232248589/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (205002024317/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-205002024317/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (545487336119/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-545487336119/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (27648651823/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-27648651823/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (4807098149/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-4807098149/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,4,1,7⟩
def clause : Clause := [[(1,[245, 157]), (-1,[125, 457]), (-1,[257, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 3 1 2 6 8 9
def clause : Clause := [[(-1,[268, 139]), (1,[689, 123]), (-1,[289, 136]), (-1,[269, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (-1,[256, 48]), (1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 2 9 3 1 6 8
def clause : Clause := [[(-1,[136, 289]), (1,[168, 239]), (-1,[368, 129]), (-1,[138, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (3,1,6,9)
def clause : Clause := [[(-1,[136]), (1,[369]), (-1,[139]), (1,[169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C20.terms (by
      have h := p.upper_area.1
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C21.terms (by
      have h := p.upper_area.2
      norm_num [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [62, 53, 61, 56, 16], ⟨15, true, (95369/1000000)⟩⟩, ⟨.polynomial 1, [67, 30, 63, 50, 11], ⟨38, true, (3263/31250)⟩⟩, ⟨.polynomial 2, [53, 34, 51, 35, 13], ⟨138, true, (39509/250000)⟩⟩, ⟨.polynomial 3, [52, 34, 51, 35, 14], ⟨389, true, (21619/200000)⟩⟩, ⟨.polynomial 4, [51, 28, 50, 29, 6], ⟨247, true, (162559/1000000)⟩⟩, ⟨.polynomial 5, [39, 29, 38, 30, 7], ⟨347, true, (32853/250000)⟩⟩, ⟨.polynomial 6, [51, 31, 49, 32, 13], ⟨157, true, (21327/200000)⟩⟩, ⟨.polynomial 7, [68, 33, 6, 40, 11], ⟨14, true, (148789/1000000)⟩⟩]
def state0 : List Endpoint := [⟨14, true, (148789/1000000)⟩, ⟨157, true, (21327/200000)⟩, ⟨347, true, (32853/250000)⟩, ⟨247, true, (162559/1000000)⟩, ⟨389, true, (21619/200000)⟩, ⟨138, true, (39509/250000)⟩, ⟨38, true, (3263/31250)⟩, ⟨15, true, (95369/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 30, 61, 38, 11], ⟨15, true, (27469/250000)⟩⟩, ⟨.polynomial 8, [70, 31, 62, 39, 23], ⟨139, true, (119099/1000000)⟩⟩, ⟨.polynomial 9, [44, 51, 36, 60, 43, 54, 14], ⟨246, true, (51017/500000)⟩⟩, ⟨.polynomial 10, [70, 8, 63, 44, 69, 39, 28], ⟨468, true, (144623/1000000)⟩⟩, ⟨.polynomial 11, [56, 2, 48, 42, 54, 40, 21], ⟨569, true, (8461/50000)⟩⟩, ⟨.polynomial 12, [50, 3, 48, 41, 49, 10, 22], ⟨689, true, (20591/200000)⟩⟩, ⟨.polynomial 13, [76, 38, 5, 8, 75, 39, 18], ⟨47, true, (13317/125000)⟩⟩, ⟨.polynomial 14, [74, 67, 3], ⟨48, true, (330623/1000000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (330623/1000000)⟩, ⟨47, true, (13317/125000)⟩, ⟨689, true, (20591/200000)⟩, ⟨569, true, (8461/50000)⟩, ⟨468, true, (144623/1000000)⟩, ⟨246, true, (51017/500000)⟩, ⟨139, true, (119099/1000000)⟩, ⟨15, true, (27469/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [11, 59, 41], ⟨245, true, (348559/1000000)⟩⟩, ⟨.polynomial 16, [61, 53, 4], ⟨259, true, (17761/50000)⟩⟩, ⟨.polynomial 17, [55, 54, 4], ⟨289, true, (57791/200000)⟩⟩, ⟨.polynomial 18, [44, 43, 12], ⟨145, true, (58527/200000)⟩⟩, ⟨.polynomial 19, [3, 30], ⟨345, true, (76263/500000)⟩⟩, ⟨.polynomial 20, [1], ⟨134, false, (141473/200000)⟩⟩, ⟨.polynomial 21, [1], ⟨135, false, (423737/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [41, 12, 82, 87, 77, 63, 47], ⟨167, true, (11937/100000)⟩⟩]
def state2 : List Endpoint := [⟨167, true, (11937/100000)⟩, ⟨135, false, (423737/500000)⟩, ⟨134, false, (141473/200000)⟩, ⟨345, true, (76263/500000)⟩, ⟨145, true, (58527/200000)⟩, ⟨289, true, (57791/200000)⟩, ⟨259, true, (17761/50000)⟩, ⟨245, true, (348559/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [39, 49, 81, 9, 22, 56, 53], ⟨378, true, (94603/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [37, 45, 77, 80, 91, 76, 74], ⟨236, true, (58507/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [35, 54, 67, 0, 21, 20, 50], ⟨467, true, (28247/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [36, 55, 68, 1, 8, 23, 46], ⟨689, true, (132071/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [36, 55, 64, 2, 93, 89, 81], ⟨16, true, (24613/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,9, true⟩, [37, 56, 65, 3, 37], ⟨369, false, (36533/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,1, false⟩, [37, 55, 73, 25, 36, 35], ⟨127, false, (715453/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [38, 56, 74, 26, 76, 11], ⟨157, true, (21749/200000)⟩⟩]
def state3 : List Endpoint := [⟨157, true, (21749/200000)⟩, ⟨127, false, (715453/1000000)⟩, ⟨369, false, (36533/100000)⟩, ⟨16, true, (24613/200000)⟩, ⟨689, true, (132071/1000000)⟩, ⟨467, true, (28247/250000)⟩, ⟨236, true, (58507/500000)⟩, ⟨378, true, (94603/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨157, true, (21749/200000)⟩, ⟨127, false, (715453/1000000)⟩, ⟨369, false, (36533/100000)⟩, ⟨16, true, (24613/200000)⟩, ⟨689, true, (132071/1000000)⟩, ⟨467, true, (28247/250000)⟩, ⟨236, true, (58507/500000)⟩, ⟨378, true, (94603/1000000)⟩, ⟨167, true, (11937/100000)⟩, ⟨135, false, (423737/500000)⟩, ⟨134, false, (141473/200000)⟩, ⟨345, true, (76263/500000)⟩, ⟨259, true, (17761/50000)⟩, ⟨245, true, (348559/1000000)⟩, ⟨48, true, (330623/1000000)⟩, ⟨15, true, (27469/250000)⟩, ⟨14, true, (148789/1000000)⟩, ⟨138, true, (39509/250000)⟩, ⟨169, false, (99941923063/250000000000)⟩, ⟨456, false, (29928559311/62500000000)⟩, ⟨145, false, (235844578899/500000000000)⟩, ⟨139, false, (672872004209/1000000000000)⟩, ⟨125, false, (409308876421/500000000000)⟩, ⟨124, false, (17191210923/20000000000)⟩, ⟨245, false, (37556297487/62500000000)⟩, ⟨239, false, (35959/62500)⟩, ⟨123, false, (15698656589/31250000000)⟩, ⟨235, false, (35959/62500)⟩, ⟨234, false, (29692389111/62500000000)⟩, ⟨18, false, (720317/1000000)⟩, ⟨58, false, (33887/40000)⟩, ⟨15, false, (310382434349/500000000000)⟩, ⟨13, false, (310382434349/500000000000)⟩, ⟨24, false, (85182661569/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (64497439361/125000000000)⟩, ⟨349, true, (13659523613/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264155421101/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (205002024317/500000000000)⟩, ⟨124, true, (545487336119/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (4807098149/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 23, 24, 29, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 49, 50, 51, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 73, 75, 76, 77, 78, 81, 84, 85, 91, 92, 95, 96, 97, 98] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [1, 8, 49, 51, 56, 17, 7], ⟨368, true, (50831/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [21, 1, 39, 40, 14, 56], ⟨247, true, (176273/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [22, 2, 40, 41, 25, 24], ⟨127, false, (341007/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [23, 3, 41, 42, 14, 49], ⟨347, true, (33559/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [24, 4, 42, 43, 49, 46, 21], ⟨378, true, (52911/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [24, 40, 10, 44, 21, 20, 8], ⟨17, true, (59997/500000)⟩⟩, ⟨.polynomial 22, [66, 9, 47], ⟨13, true, (61813/200000)⟩⟩, ⟨.polynomial 23, [13, 58, 48], ⟨123, true, (151507/500000)⟩⟩]
def state4 : List Endpoint := [⟨123, true, (151507/500000)⟩, ⟨13, true, (61813/200000)⟩, ⟨17, true, (59997/500000)⟩, ⟨378, true, (52911/500000)⟩, ⟨347, true, (33559/250000)⟩, ⟨127, false, (341007/500000)⟩, ⟨247, true, (176273/1000000)⟩, ⟨368, true, (50831/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 24, [14, 55, 48], ⟨239, true, (151507/500000)⟩⟩, ⟨.polynomial 25, [7, 61, 48], ⟨245, true, (362273/1000000)⟩⟩, ⟨.polynomial 26, [61, 59, 18], ⟨127, true, (30537/100000)⟩⟩, ⟨.polynomial 27, [59, 58, 15], ⟨289, true, (318071/1000000)⟩⟩, ⟨.polynomial 28, [51, 50, 12], ⟨145, true, (58949/200000)⟩⟩, ⟨.polynomial 29, [52, 18, 48], ⟨456, true, (74747/250000)⟩⟩, ⟨.polynomial 2, [6, 59, 70, 60, 42], ⟨138, true, (162737/1000000)⟩⟩, ⟨.polynomial 3, [71, 59, 6, 60, 43], ⟨389, true, (28199/250000)⟩⟩]
def state5 : List Endpoint := [⟨389, true, (28199/250000)⟩, ⟨138, true, (162737/1000000)⟩, ⟨456, true, (74747/250000)⟩, ⟨145, true, (58949/200000)⟩, ⟨289, true, (318071/1000000)⟩, ⟨127, true, (30537/100000)⟩, ⟨245, true, (362273/1000000)⟩, ⟨239, true, (151507/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [27, 1, 61, 59, 26], ⟨358, true, (6433/62500)⟩⟩, ⟨.polynomial 4, [7, 55, 72, 56, 37], ⟨247, true, (178977/1000000)⟩⟩, ⟨.polynomial 6, [72, 57, 70, 5, 42], ⟨157, true, (6817/62500)⟩⟩, ⟨.polynomial 7, [12, 6, 34, 65, 28], ⟨14, true, (87993/500000)⟩⟩, ⟨.polynomial 8, [13, 56, 78, 63, 41], ⟨15, true, (7127/62500)⟩⟩, ⟨.polynomial 8, [14, 57, 79, 64, 52], ⟨139, true, (30901/250000)⟩⟩, ⟨.polynomial 31, [12, 79, 8, 83, 75, 36, 52], ⟨246, true, (118477/1000000)⟩⟩, ⟨.polynomial 32, [64, 11, 22, 73, 8, 70, 48], ⟨168, true, (94151/1000000)⟩⟩]
def state6 : List Endpoint := [⟨168, true, (94151/1000000)⟩, ⟨246, true, (118477/1000000)⟩, ⟨139, true, (30901/250000)⟩, ⟨15, true, (7127/62500)⟩, ⟨14, true, (87993/500000)⟩, ⟨157, true, (6817/62500)⟩, ⟨247, true, (178977/1000000)⟩, ⟨358, true, (6433/62500)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 10, [83, 9, 81, 70, 38, 65, 56], ⟨468, true, (153061/1000000)⟩⟩, ⟨.polynomial 11, [78, 3, 72, 68, 37, 66, 51], ⟨569, true, (36833/200000)⟩⟩, ⟨.polynomial 14, [85, 83, 1], ⟨48, true, (339061/1000000)⟩⟩, ⟨.polynomial 15, [9, 79, 66], ⟨245, true, (364977/1000000)⟩⟩, ⟨.polynomial 16, [81, 75, 2], ⟨259, true, (74033/200000)⟩⟩, ⟨.polynomial 33, [70, 31, 47], ⟨139, false, (336049/500000)⟩⟩, ⟨.polynomial 18, [69, 68, 11], ⟨145, true, (9221/31250)⟩⟩, ⟨.polynomial 19, [3, 58], ⟨345, true, (15971/100000)⟩⟩]
def state7 : List Endpoint := [⟨345, true, (15971/100000)⟩, ⟨145, true, (9221/31250)⟩, ⟨139, false, (336049/500000)⟩, ⟨259, true, (74033/200000)⟩, ⟨245, true, (364977/1000000)⟩, ⟨48, true, (339061/1000000)⟩, ⟨569, true, (36833/200000)⟩, ⟨468, true, (153061/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 20, [1], ⟨134, false, (22029/31250)⟩⟩, ⟨.polynomial 21, [1], ⟨135, false, (84029/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [67, 11, 93, 96, 28, 23, 72], ⟨167, true, (5067/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [64, 11, 92, 38, 99, 27, 91], ⟨236, true, (60057/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [62, 77, 87, 0, 18, 32, 74], ⟨467, true, (2331/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [63, 78, 88, 1, 25, 21, 71], ⟨689, true, (138331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 78, 85, 2, 101, 31, 96], ⟨16, true, (5117/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,9, true⟩, [64, 79, 86, 3, 64], ⟨369, false, (36223/100000)⟩⟩]
def state8 : List Endpoint := [⟨369, false, (36223/100000)⟩, ⟨16, true, (5117/40000)⟩, ⟨689, true, (138331/1000000)⟩, ⟨467, true, (2331/20000)⟩, ⟨236, true, (60057/500000)⟩, ⟨167, true, (5067/40000)⟩, ⟨135, false, (84029/100000)⟩, ⟨134, false, (22029/31250)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨369, false, (36223/100000)⟩, ⟨16, true, (5117/40000)⟩, ⟨689, true, (138331/1000000)⟩, ⟨467, true, (2331/20000)⟩, ⟨236, true, (60057/500000)⟩, ⟨167, true, (5067/40000)⟩, ⟨135, false, (84029/100000)⟩, ⟨134, false, (22029/31250)⟩, ⟨345, true, (15971/100000)⟩, ⟨145, true, (9221/31250)⟩, ⟨139, false, (336049/500000)⟩, ⟨259, true, (74033/200000)⟩, ⟨245, true, (364977/1000000)⟩, ⟨48, true, (339061/1000000)⟩, ⟨15, true, (7127/62500)⟩, ⟨14, true, (87993/500000)⟩, ⟨247, true, (178977/1000000)⟩, ⟨358, true, (6433/62500)⟩, ⟨138, true, (162737/1000000)⟩, ⟨378, true, (52911/500000)⟩, ⟨127, false, (341007/500000)⟩, ⟨169, false, (99941923063/250000000000)⟩, ⟨456, false, (29928559311/62500000000)⟩, ⟨145, false, (235844578899/500000000000)⟩, ⟨245, false, (37556297487/62500000000)⟩, ⟨239, false, (35959/62500)⟩, ⟨123, false, (15698656589/31250000000)⟩, ⟨235, false, (35959/62500)⟩, ⟨234, false, (29692389111/62500000000)⟩, ⟨18, false, (720317/1000000)⟩, ⟨58, false, (33887/40000)⟩, ⟨15, false, (310382434349/500000000000)⟩, ⟨13, false, (310382434349/500000000000)⟩, ⟨24, false, (85182661569/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64497439361/125000000000)⟩, ⟨349, true, (13659523613/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264155421101/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (205002024317/500000000000)⟩, ⟨124, true, (545487336119/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (4807098149/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 19, 20, 22, 23, 25, 35, 37, 58, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [24, 39, 51, 16, 53, 9], ⟨157, true, (54561/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [21, 6, 49, 51, 56, 19, 20], ⟨368, true, (104257/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [25, 1, 40, 41, 14, 56], ⟨247, true, (17951/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [26, 2, 41, 42, 11, 48], ⟨347, true, (33913/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [27, 3, 42, 43, 48, 21, 22], ⟨378, true, (108707/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [27, 40, 8, 44, 20, 19, 6], ⟨17, true, (64381/500000)⟩⟩, ⟨.polynomial 22, [65, 7, 47], ⟨13, true, (12557/40000)⟩⟩, ⟨.polynomial 23, [11, 57, 48], ⟨123, true, (153057/500000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (153057/500000)⟩, ⟨13, true, (12557/40000)⟩, ⟨17, true, (64381/500000)⟩, ⟨378, true, (108707/1000000)⟩, ⟨347, true, (33913/250000)⟩, ⟨247, true, (17951/100000)⟩, ⟨368, true, (104257/1000000)⟩, ⟨157, true, (54561/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [12, 54, 48], ⟨239, true, (153057/500000)⟩⟩, ⟨.polynomial 25, [6, 60, 48], ⟨245, true, (36551/100000)⟩⟩, ⟨.polynomial 26, [60, 58, 15], ⟨127, true, (12507/40000)⟩⟩, ⟨.polynomial 27, [58, 57, 13], ⟨289, true, (324331/1000000)⟩⟩, ⟨.polynomial 28, [51, 50, 11], ⟨145, true, (147561/500000)⟩⟩, ⟨.polynomial 29, [52, 16, 48], ⟨456, true, (6051/20000)⟩⟩, ⟨.polynomial 2, [6, 58, 69, 59, 42], ⟨138, true, (10209/62500)⟩⟩, ⟨.polynomial 3, [70, 58, 6, 59, 43], ⟨389, true, (113403/1000000)⟩⟩]
def state10 : List Endpoint := [⟨389, true, (113403/1000000)⟩, ⟨138, true, (10209/62500)⟩, ⟨456, true, (6051/20000)⟩, ⟨145, true, (147561/500000)⟩, ⟨289, true, (324331/1000000)⟩, ⟨127, true, (12507/40000)⟩, ⟨245, true, (36551/100000)⟩, ⟨239, true, (153057/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [24, 1, 60, 58, 23], ⟨358, true, (105079/1000000)⟩⟩, ⟨.polynomial 4, [7, 55, 71, 56, 40], ⟨247, true, (35923/200000)⟩⟩, ⟨.polynomial 6, [71, 57, 69, 5, 42], ⟨157, true, (10913/100000)⟩⟩, ⟨.polynomial 7, [12, 6, 33, 64, 25], ⟨14, true, (181949/1000000)⟩⟩, ⟨.polynomial 8, [13, 56, 77, 62, 30], ⟨15, true, (28709/250000)⟩⟩, ⟨.polynomial 8, [14, 57, 78, 63, 52], ⟨139, true, (31083/250000)⟩⟩, ⟨.polynomial 31, [12, 78, 8, 82, 74, 35, 52], ⟨246, true, (15033/125000)⟩⟩, ⟨.polynomial 32, [64, 11, 21, 72, 8, 69, 48], ⟨168, true, (95681/1000000)⟩⟩]
def state11 : List Endpoint := [⟨168, true, (95681/1000000)⟩, ⟨246, true, (15033/125000)⟩, ⟨139, true, (31083/250000)⟩, ⟨15, true, (28709/250000)⟩, ⟨14, true, (181949/1000000)⟩, ⟨157, true, (10913/100000)⟩, ⟨247, true, (35923/200000)⟩, ⟨358, true, (105079/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 10, [82, 9, 80, 69, 37, 65, 56], ⟨468, true, (9651/62500)⟩⟩, ⟨.polynomial 11, [77, 3, 71, 67, 36, 66, 51], ⟨569, true, (93533/500000)⟩⟩, ⟨.polynomial 14, [84, 82, 1], ⟨48, true, (5319/15625)⟩⟩, ⟨.polynomial 15, [9, 78, 66], ⟨245, true, (73123/200000)⟩⟩, ⟨.polynomial 16, [80, 74, 2], ⟨259, true, (186533/500000)⟩⟩, ⟨.polynomial 33, [70, 29, 50], ⟨139, false, (334499/500000)⟩⟩, ⟨.polynomial 18, [69, 68, 11], ⟨145, true, (29513/100000)⟩⟩, ⟨.polynomial 19, [3, 58], ⟨345, true, (159989/1000000)⟩⟩]
def state12 : List Endpoint := [⟨345, true, (159989/1000000)⟩, ⟨145, true, (29513/100000)⟩, ⟨139, false, (334499/500000)⟩, ⟨259, true, (186533/500000)⟩, ⟨245, true, (73123/200000)⟩, ⟨48, true, (5319/15625)⟩, ⟨569, true, (93533/500000)⟩, ⟨468, true, (9651/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨345, true, (159989/1000000)⟩, ⟨145, true, (29513/100000)⟩, ⟨139, false, (334499/500000)⟩, ⟨259, true, (186533/500000)⟩, ⟨245, true, (73123/200000)⟩, ⟨48, true, (5319/15625)⟩, ⟨168, true, (95681/1000000)⟩, ⟨246, true, (15033/125000)⟩, ⟨15, true, (28709/250000)⟩, ⟨14, true, (181949/1000000)⟩, ⟨247, true, (35923/200000)⟩, ⟨358, true, (105079/1000000)⟩, ⟨389, true, (113403/1000000)⟩, ⟨138, true, (10209/62500)⟩, ⟨289, true, (324331/1000000)⟩, ⟨127, true, (12507/40000)⟩, ⟨123, true, (153057/500000)⟩, ⟨13, true, (12557/40000)⟩, ⟨17, true, (64381/500000)⟩, ⟨378, true, (108707/1000000)⟩, ⟨347, true, (33913/250000)⟩, ⟨16, true, (5117/40000)⟩, ⟨127, false, (341007/500000)⟩, ⟨456, false, (29928559311/62500000000)⟩, ⟨145, false, (235844578899/500000000000)⟩, ⟨245, false, (37556297487/62500000000)⟩, ⟨239, false, (35959/62500)⟩, ⟨123, false, (15698656589/31250000000)⟩, ⟨234, false, (29692389111/62500000000)⟩, ⟨18, false, (720317/1000000)⟩, ⟨58, false, (33887/40000)⟩, ⟨15, false, (310382434349/500000000000)⟩, ⟨13, false, (310382434349/500000000000)⟩, ⟨24, false, (85182661569/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64497439361/125000000000)⟩, ⟨349, true, (13659523613/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264155421101/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (205002024317/500000000000)⟩, ⟨124, true, (545487336119/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (4807098149/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 8, 9, 11, 12, 14, 15, 16, 17, 20, 21, 24, 25, 26, 27, 28, 33, 52, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [1], ⟨134, false, (70487/100000)⟩⟩, ⟨.polynomial 21, [1], ⟨135, false, (840011/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [35, 9, 60, 63, 20, 17, 40], ⟨167, true, (12929/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [32, 9, 59, 24, 66, 19, 58], ⟨236, true, (24103/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [31, 45, 54, 0, 14, 24, 42], ⟨467, true, (11693/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [32, 46, 55, 1, 19, 17, 39], ⟨689, true, (69801/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [32, 46, 52, 2, 68, 23, 63], ⟨16, true, (12871/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 5,1, false⟩, [32, 46, 58, 17, 60, 8], ⟨157, true, (109131/1000000)⟩⟩]
def state13 : List Endpoint := [⟨157, true, (109131/1000000)⟩, ⟨16, true, (12871/100000)⟩, ⟨689, true, (69801/500000)⟩, ⟨467, true, (11693/100000)⟩, ⟨236, true, (24103/200000)⟩, ⟨167, true, (12929/100000)⟩, ⟨135, false, (840011/1000000)⟩, ⟨134, false, (70487/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [30, 5, 56, 58, 63, 21, 27], ⟨368, true, (104733/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [33, 1, 47, 48, 13, 63], ⟨247, true, (44909/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [34, 2, 48, 49, 10, 55], ⟨347, true, (135707/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [35, 3, 49, 50, 55, 22, 24], ⟨378, true, (437/4000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [35, 47, 7, 51, 21, 20, 5], ⟨17, true, (32641/250000)⟩⟩, ⟨.polynomial 22, [72, 6, 54], ⟨13, true, (31471/100000)⟩⟩, ⟨.polynomial 23, [10, 64, 55], ⟨123, true, (61303/200000)⟩⟩, ⟨.polynomial 24, [11, 61, 55], ⟨239, true, (61303/200000)⟩⟩]
def state14 : List Endpoint := [⟨239, true, (61303/200000)⟩, ⟨123, true, (61303/200000)⟩, ⟨13, true, (31471/100000)⟩, ⟨17, true, (32641/250000)⟩, ⟨378, true, (437/4000)⟩, ⟨347, true, (135707/1000000)⟩, ⟨247, true, (44909/250000)⟩, ⟨368, true, (104733/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 25, [6, 67, 55], ⟨245, true, (91409/250000)⟩⟩, ⟨.polynomial 26, [67, 65, 14], ⟨127, true, (31529/100000)⟩⟩, ⟨.polynomial 27, [65, 64, 12], ⟨289, true, (162801/500000)⟩⟩, ⟨.polynomial 28, [58, 57, 11], ⟨145, true, (295131/1000000)⟩⟩, ⟨.polynomial 29, [59, 15, 55], ⟨456, true, (30293/100000)⟩⟩, ⟨.polynomial 2, [6, 65, 76, 66, 49], ⟨138, true, (163423/1000000)⟩⟩, ⟨.polynomial 3, [77, 65, 6, 66, 50], ⟨389, true, (113481/1000000)⟩⟩, ⟨.polynomial 30, [23, 1, 67, 65, 22], ⟨358, true, (105171/1000000)⟩⟩]
def state15 : List Endpoint := [⟨358, true, (105171/1000000)⟩, ⟨389, true, (113481/1000000)⟩, ⟨138, true, (163423/1000000)⟩, ⟨456, true, (30293/100000)⟩, ⟨145, true, (295131/1000000)⟩, ⟨289, true, (162801/500000)⟩, ⟨127, true, (31529/100000)⟩, ⟨245, true, (91409/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 4, [7, 62, 78, 63, 48], ⟨247, true, (4491/25000)⟩⟩, ⟨.polynomial 6, [78, 64, 76, 5, 50], ⟨157, true, (27283/250000)⟩⟩, ⟨.polynomial 7, [12, 6, 34, 71, 24], ⟨14, true, (91397/500000)⟩⟩, ⟨.polynomial 8, [13, 63, 84, 69, 29], ⟨15, true, (115477/1000000)⟩⟩, ⟨.polynomial 8, [14, 64, 85, 70, 59], ⟨139, true, (124449/1000000)⟩⟩, ⟨.polynomial 31, [12, 85, 8, 89, 81, 34, 59], ⟨246, true, (753/6250)⟩⟩, ⟨.polynomial 32, [71, 11, 21, 79, 8, 76, 56], ⟨168, true, (11997/125000)⟩⟩, ⟨.polynomial 10, [89, 9, 87, 76, 36, 72, 63], ⟨468, true, (154631/1000000)⟩⟩]
def state16 : List Endpoint := [⟨468, true, (154631/1000000)⟩, ⟨168, true, (11997/125000)⟩, ⟨246, true, (753/6250)⟩, ⟨139, true, (124449/1000000)⟩, ⟨15, true, (115477/1000000)⟩, ⟨14, true, (91397/500000)⟩, ⟨157, true, (27283/250000)⟩, ⟨247, true, (4491/25000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨468, true, (154631/1000000)⟩, ⟨168, true, (11997/125000)⟩, ⟨246, true, (753/6250)⟩, ⟨139, true, (124449/1000000)⟩, ⟨15, true, (115477/1000000)⟩, ⟨14, true, (91397/500000)⟩, ⟨157, true, (27283/250000)⟩, ⟨247, true, (4491/25000)⟩, ⟨358, true, (105171/1000000)⟩, ⟨389, true, (113481/1000000)⟩, ⟨138, true, (163423/1000000)⟩, ⟨289, true, (162801/500000)⟩, ⟨127, true, (31529/100000)⟩, ⟨123, true, (61303/200000)⟩, ⟨13, true, (31471/100000)⟩, ⟨17, true, (32641/250000)⟩, ⟨378, true, (437/4000)⟩, ⟨347, true, (135707/1000000)⟩, ⟨16, true, (12871/100000)⟩, ⟨259, true, (186533/500000)⟩, ⟨127, false, (341007/500000)⟩, ⟨456, false, (29928559311/62500000000)⟩, ⟨145, false, (235844578899/500000000000)⟩, ⟨239, false, (35959/62500)⟩, ⟨123, false, (15698656589/31250000000)⟩, ⟨234, false, (29692389111/62500000000)⟩, ⟨18, false, (720317/1000000)⟩, ⟨58, false, (33887/40000)⟩, ⟨15, false, (310382434349/500000000000)⟩, ⟨13, false, (310382434349/500000000000)⟩, ⟨24, false, (85182661569/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64497439361/125000000000)⟩, ⟨349, true, (13659523613/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264155421101/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (545487336119/1000000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (4807098149/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 18, 19, 20, 21, 25, 35, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [49, 3, 43, 39, 19, 38, 24], ⟨569, true, (1501/8000)⟩⟩, ⟨.polynomial 14, [55, 53, 1], ⟨48, true, (340631/1000000)⟩⟩, ⟨.polynomial 15, [9, 50, 38], ⟨245, true, (9141/25000)⟩⟩, ⟨.polynomial 16, [52, 46, 2], ⟨259, true, (2989/8000)⟩⟩, ⟨.polynomial 18, [40, 39, 10], ⟨145, true, (73783/250000)⟩⟩, ⟨.polynomial 20, [0], ⟨134, false, (176217/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [36, 8, 60, 63, 21, 18, 41], ⟨167, true, (129977/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [33, 8, 59, 25, 66, 20, 58], ⟨236, true, (60283/500000)⟩⟩]
def state17 : List Endpoint := [⟨236, true, (60283/500000)⟩, ⟨167, true, (129977/1000000)⟩, ⟨134, false, (176217/250000)⟩, ⟨145, true, (73783/250000)⟩, ⟨259, true, (2989/8000)⟩, ⟨245, true, (9141/25000)⟩, ⟨48, true, (340631/1000000)⟩, ⟨569, true, (1501/8000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [32, 46, 55, 0, 15, 25, 43], ⟨467, true, (23389/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [33, 47, 56, 1, 20, 18, 40], ⟨689, true, (34963/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [33, 47, 53, 2, 68, 24, 63], ⟨16, true, (128837/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [31, 4, 56, 58, 62, 21, 27], ⟨368, true, (52409/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [34, 18, 47, 48, 9, 62], ⟨247, true, (179641/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [35, 19, 48, 49, 54, 21, 23], ⟨378, true, (27321/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [35, 46, 5, 50, 19, 18, 3], ⟨17, true, (26229/200000)⟩⟩, ⟨.polynomial 22, [70, 4, 53], ⟨13, true, (314837/1000000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (314837/1000000)⟩, ⟨17, true, (26229/200000)⟩, ⟨378, true, (27321/250000)⟩, ⟨247, true, (179641/1000000)⟩, ⟨368, true, (52409/500000)⟩, ⟨16, true, (128837/1000000)⟩, ⟨689, true, (34963/250000)⟩, ⟨467, true, (23389/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [8, 63, 54], ⟨123, true, (153283/500000)⟩⟩, ⟨.polynomial 24, [9, 60, 54], ⟨239, true, (153283/500000)⟩⟩, ⟨.polynomial 25, [5, 66, 54], ⟨245, true, (365641/1000000)⟩⟩, ⟨.polynomial 26, [66, 64, 12], ⟨127, true, (315977/1000000)⟩⟩, ⟨.polynomial 27, [64, 63, 10], ⟨289, true, (81463/250000)⟩⟩, ⟨.polynomial 29, [57, 12, 53], ⟨456, true, (60589/200000)⟩⟩, ⟨.polynomial 2, [5, 63, 73, 64, 47], ⟨138, true, (163433/1000000)⟩⟩, ⟨.polynomial 3, [74, 63, 5, 64, 48], ⟨389, true, (113491/1000000)⟩⟩]
def state19 : List Endpoint := [⟨389, true, (113491/1000000)⟩, ⟨138, true, (163433/1000000)⟩, ⟨456, true, (60589/200000)⟩, ⟨289, true, (81463/250000)⟩, ⟨127, true, (315977/1000000)⟩, ⟨245, true, (365641/1000000)⟩, ⟨239, true, (153283/500000)⟩, ⟨123, true, (153283/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨389, true, (113491/1000000)⟩, ⟨138, true, (163433/1000000)⟩, ⟨456, true, (60589/200000)⟩, ⟨289, true, (81463/250000)⟩, ⟨127, true, (315977/1000000)⟩, ⟨245, true, (365641/1000000)⟩, ⟨123, true, (153283/500000)⟩, ⟨13, true, (314837/1000000)⟩, ⟨17, true, (26229/200000)⟩, ⟨378, true, (27321/250000)⟩, ⟨368, true, (52409/500000)⟩, ⟨16, true, (128837/1000000)⟩, ⟨134, false, (176217/250000)⟩, ⟨259, true, (2989/8000)⟩, ⟨48, true, (340631/1000000)⟩, ⟨127, false, (341007/500000)⟩, ⟨239, false, (35959/62500)⟩, ⟨123, false, (15698656589/31250000000)⟩, ⟨234, false, (29692389111/62500000000)⟩, ⟨18, false, (720317/1000000)⟩, ⟨58, false, (33887/40000)⟩, ⟨15, false, (310382434349/500000000000)⟩, ⟨13, false, (310382434349/500000000000)⟩, ⟨24, false, (85182661569/125000000000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64497439361/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264155421101/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (4807098149/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 18, 20, 22, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 8, [7, 26, 44, 32, 21], ⟨139, true, (31117/250000)⟩⟩, ⟨.polynomial 31, [6, 44, 3, 48, 42, 15, 21], ⟨246, true, (60253/500000)⟩⟩, ⟨.polynomial 32, [33, 5, 12, 40, 3, 37, 18], ⟨168, true, (3001/31250)⟩⟩, ⟨.polynomial 10, [48, 4, 46, 37, 17, 34, 25], ⟨468, true, (30933/200000)⟩⟩, ⟨.polynomial 11, [45, 3, 39, 36, 17, 35, 21], ⟨569, true, (46933/250000)⟩⟩, ⟨.polynomial 14, [50, 48, 1], ⟨48, true, (68133/200000)⟩⟩, ⟨.polynomial 16, [47, 41, 1], ⟨259, true, (93433/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [30, 5, 52, 55, 15, 11, 35], ⟨167, true, (5207/40000)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (5207/40000)⟩, ⟨259, true, (93433/250000)⟩, ⟨48, true, (68133/200000)⟩, ⟨569, true, (46933/250000)⟩, ⟨468, true, (30933/200000)⟩, ⟨168, true, (3001/31250)⟩, ⟨246, true, (60253/500000)⟩, ⟨139, true, (31117/250000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [27, 5, 51, 19, 58, 14, 50], ⟨236, true, (120573/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 8,9, false⟩, [26, 40, 48, 0, 12, 9, 33], ⟨689, true, (1399/10000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [26, 40, 45, 1, 59, 17, 54], ⟨16, true, (64429/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [26, 3, 48, 50, 53, 12, 20], ⟨368, true, (13103/125000)⟩⟩, ⟨.polynomial 22, [58, 1, 43], ⟨13, true, (157429/500000)⟩⟩, ⟨.polynomial 23, [4, 52, 44], ⟨123, true, (306573/1000000)⟩⟩, ⟨.polynomial 27, [50, 49, 4], ⟨289, true, (3259/10000)⟩⟩, ⟨.polynomial 2, [1, 48, 57, 49, 33], ⟨138, true, (81717/500000)⟩⟩]
def state21 : List Endpoint := [⟨138, true, (81717/500000)⟩, ⟨289, true, (3259/10000)⟩, ⟨123, true, (306573/1000000)⟩, ⟨13, true, (157429/500000)⟩, ⟨368, true, (13103/125000)⟩, ⟨16, true, (64429/500000)⟩, ⟨689, true, (1399/10000)⟩, ⟨236, true, (120573/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 8, [3, 42, 60, 48, 37], ⟨139, true, (15559/125000)⟩⟩, ⟨.polynomial 32, [48, 2, 5, 55, 1, 52, 33], ⟨168, true, (96041/1000000)⟩⟩, ⟨.polynomial 10, [63, 2, 61, 52, 12, 49, 40], ⟨468, true, (15467/100000)⟩⟩, ⟨.polynomial 11, [60, 2, 54, 51, 12, 50, 36], ⟨569, true, (187753/1000000)⟩⟩, ⟨.polynomial 14, [65, 63, 1], ⟨48, true, (34067/100000)⟩⟩, ⟨.polynomial 16, [62, 56, 1], ⟨259, true, (373753/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [41, 4, 65, 11, 72, 8, 64], ⟨236, true, (60287/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [39, 53, 58, 0, 72, 10, 67], ⟨16, true, (128861/1000000)⟩⟩]
def state22 : List Endpoint := [⟨16, true, (128861/1000000)⟩, ⟨236, true, (60287/500000)⟩, ⟨259, true, (373753/1000000)⟩, ⟨48, true, (34067/100000)⟩, ⟨569, true, (187753/1000000)⟩, ⟨468, true, (15467/100000)⟩, ⟨168, true, (96041/1000000)⟩, ⟨139, true, (15559/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨16, true, (128861/1000000)⟩, ⟨236, true, (60287/500000)⟩, ⟨259, true, (373753/1000000)⟩, ⟨48, true, (34067/100000)⟩, ⟨139, true, (15559/125000)⟩, ⟨138, true, (81717/500000)⟩, ⟨134, false, (176217/250000)⟩, ⟨239, false, (35959/62500)⟩, ⟨123, false, (15698656589/31250000000)⟩, ⟨13, false, (310382434349/500000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (64497439361/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (264155421101/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 7, 8, 36, 40, 41, 46, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 22, [28, 0, 16], ⟨13, true, (314861/1000000)⟩⟩, ⟨.polynomial 23, [2, 22, 17], ⟨123, true, (153287/500000)⟩⟩, ⟨.polynomial 10, [29, 7, 27, 21, 5, 18, 11], ⟨468, true, (154671/1000000)⟩⟩, ⟨.polynomial 11, [26, 7, 23, 20, 5, 19, 11], ⟨569, true, (46939/250000)⟩⟩, ⟨.polynomial 14, [31, 29, 1], ⟨48, true, (340671/1000000)⟩⟩, ⟨.polynomial 16, [28, 25, 1], ⟨259, true, (93439/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [13, 21, 26, 7, 35, 5, 32], ⟨16, true, (64431/500000)⟩⟩, ⟨.polynomial 22, [35, 0, 23], ⟨13, true, (157431/500000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (157431/500000)⟩, ⟨16, true, (64431/500000)⟩, ⟨259, true, (93439/250000)⟩, ⟨48, true, (340671/1000000)⟩, ⟨569, true, (46939/250000)⟩, ⟨468, true, (154671/1000000)⟩, ⟨123, true, (153287/500000)⟩, ⟨13, true, (314861/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 11, [31, 12, 28, 25, 2, 24, 16], ⟨569, true, (187757/1000000)⟩⟩, ⟨.polynomial 16, [32, 29, 0], ⟨259, true, (373757/1000000)⟩⟩]
def state24 : List Endpoint := [⟨259, true, (373757/1000000)⟩, ⟨569, true, (187757/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-157431/500000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-340671/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-153287/500000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-373757/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((176217/250000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6]), (1,[1])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
def factor25 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor27 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), ((907/1000),[]), (1,[3, 8])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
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
  · have he := hb (⟨13, true, (157431/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((157431/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (340671/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((340671/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨123, true, (153287/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((153287/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (373757/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((373757/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, false, (176217/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((176217/250000):ℚ):ℝ) at he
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
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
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
  · have he := p.projected_budgets.2.t3
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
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
  · have he := hb (⟨457, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((89357/500000),(492919/1000000)), ((83691/250000),(49087/100000)), ((67423/100000),(52443/62500)), ((699/1250),(756669/1000000)), ((274133/500000),(52443/62500)), ((151601/250000),(867993/1000000)), ((83691/250000),(239531/500000)), ((2169/8000),(26661/62500)), ((555867/1000000),(10623/12500)), ((649899/1000000),(220/251)), ((871319/1000000),1), ((89357/500000),(212809/500000)), ((134923/1000000),(93969/200000)), ((96511/125000),1)]

def box0 : Box := [((80821/500000),(253893/500000)), ((5729/20000),(510679/1000000)), ((127513/200000),(430897/500000)), ((65167/125000),(825729/1000000)), ((7852/15625),(430897/500000)), ((571803/1000000),(436571/500000)), ((5729/20000),(521443/1000000)), ((15333/62500),(505853/1000000)), ((244753/500000),(220/251)), ((602401/1000000),(220/251)), ((786373/1000000),1), ((80821/500000),(242529/500000)), ((130709/1000000),(488037/1000000)), ((365189/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(80821/500000)⟩, ⟨1,0,false,(253893/500000)⟩, ⟨2,11,false,(242529/500000)⟩, ⟨3,12,true,(130709/1000000)⟩, ⟨4,11,true,(80821/500000)⟩, ⟨5,1,false,(510679/1000000)⟩, ⟨5,2,true,(127513/200000)⟩, ⟨6,12,false,(488037/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((80821/500000),(253893/500000)), ((5729/20000),(510679/1000000)), ((127513/200000),(859959/1000000)), ((65167/125000),(24391/31250)), ((7852/15625),(430897/500000)), ((571803/1000000),(109099/125000)), ((5729/20000),(127921/250000)), ((15333/62500),(473923/1000000)), ((511919/1000000),(220/251)), ((602401/1000000),(220/251)), ((821141/1000000),1), ((80821/500000),(242529/500000)), ((130709/1000000),(488037/1000000)), ((372331/500000),1)]
def cutGroup1 : List Cut := [⟨7,2,false,(859959/1000000)⟩, ⟨7,10,true,(821141/1000000)⟩, ⟨8,3,false,(24391/31250)⟩, ⟨9,5,false,(109099/125000)⟩, ⟨9,13,true,(372331/500000)⟩, ⟨10,6,false,(127921/250000)⟩, ⟨10,7,false,(473923/1000000)⟩, ⟨11,8,true,(511919/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((162159/1000000),(253893/500000)), ((5729/20000),(510679/1000000)), ((127513/200000),(849601/1000000)), ((65167/125000),(24391/31250)), ((7852/15625),(859959/1000000)), ((571803/1000000),(109099/125000)), ((7641/25000),(127921/250000)), ((127321/500000),(473923/1000000)), ((513541/1000000),(220/251)), ((77571/125000),(220/251)), ((821141/1000000),1), ((162159/1000000),(242529/500000)), ((130709/1000000),(488037/1000000)), ((372331/500000),1)]
def cutGroup2 : List Cut := [⟨12,9,true,(77571/125000)⟩, ⟨13,7,true,(127321/500000)⟩, ⟨14,6,true,(7641/25000)⟩, ⟨15,8,true,(513541/1000000)⟩, ⟨16,4,false,(859959/1000000)⟩, ⟨17,0,true,(162159/1000000)⟩, ⟨18,11,true,(162159/1000000)⟩, ⟨19,2,false,(849601/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((162159/1000000),(253893/500000)), ((7641/25000),(510679/1000000)), ((127513/200000),(849601/1000000)), ((107149/200000),(24391/31250)), ((65167/125000),(849601/1000000)), ((586819/1000000),(174127/200000)), ((7641/25000),(510679/1000000)), ((127321/500000),(473923/1000000)), ((513541/1000000),(220/251)), ((77571/125000),(220/251)), ((821141/1000000),1), ((162159/1000000),(242529/500000)), ((131267/1000000),(488037/1000000)), ((372331/500000),1)]
def cutGroup3 : List Cut := [⟨20,4,false,(849601/1000000)⟩, ⟨21,5,false,(174127/200000)⟩, ⟨22,12,true,(131267/1000000)⟩, ⟨23,1,true,(7641/25000)⟩, ⟨23,6,false,(510679/1000000)⟩, ⟨24,4,true,(65167/125000)⟩, ⟨25,3,true,(107149/200000)⟩, ⟨26,5,true,(586819/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((21371/125000),(125009/250000)), ((7641/25000),(19899/40000)), ((328883/500000),(849601/1000000)), ((107149/200000),(24391/31250)), ((65167/125000),(849601/1000000)), ((586819/1000000),(174127/200000)), ((7641/25000),(510679/1000000)), ((127321/500000),(473923/1000000)), ((513541/1000000),(220/251)), ((77571/125000),(220/251)), ((821141/1000000),1), ((21371/125000),(439841/1000000)), ((3323/25000),(118961/250000)), ((372331/500000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(21371/125000)⟩, ⟨1,0,false,(125009/250000)⟩, ⟨2,11,false,(439841/1000000)⟩, ⟨3,12,true,(3323/25000)⟩, ⟨4,11,true,(21371/125000)⟩, ⟨5,1,false,(19899/40000)⟩, ⟨5,2,true,(328883/500000)⟩, ⟨6,12,false,(118961/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((21371/125000),(125009/250000)), ((7641/25000),(19899/40000)), ((328883/500000),(847427/1000000)), ((107149/200000),(766289/1000000)), ((65167/125000),(849601/1000000)), ((586819/1000000),(217559/250000)), ((7641/25000),(30787/62500)), ((127321/500000),(223313/500000)), ((268153/500000),(220/251)), ((77571/125000),(220/251)), ((851883/1000000),1), ((21371/125000),(439841/1000000)), ((3323/25000),(118961/250000)), ((190231/250000),1)]
def cutGroup5 : List Cut := [⟨7,2,false,(847427/1000000)⟩, ⟨7,10,true,(851883/1000000)⟩, ⟨8,3,false,(766289/1000000)⟩, ⟨9,5,false,(217559/250000)⟩, ⟨9,13,true,(190231/250000)⟩, ⟨10,6,false,(30787/62500)⟩, ⟨10,7,false,(223313/500000)⟩, ⟨11,8,true,(268153/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((85827/500000),(125009/250000)), ((7641/25000),(19899/40000)), ((328883/500000),(421801/500000)), ((107149/200000),(766289/1000000)), ((65167/125000),(421801/500000)), ((586819/1000000),(217559/250000)), ((160749/500000),(30787/62500)), ((8249/31250),(223313/500000)), ((268153/500000),(220/251)), ((158763/250000),(220/251)), ((851883/1000000),1), ((85827/500000),(439841/1000000)), ((3323/25000),(118961/250000)), ((190231/250000),1)]
def cutGroup6 : List Cut := [⟨12,9,true,(158763/250000)⟩, ⟨13,7,true,(8249/31250)⟩, ⟨14,6,true,(160749/500000)⟩, ⟨16,4,false,(847427/1000000)⟩, ⟨17,0,true,(85827/500000)⟩, ⟨18,11,true,(85827/500000)⟩, ⟨19,2,false,(421801/500000)⟩, ⟨20,4,false,(421801/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((57/320),(99181/200000)), ((160749/500000),(19899/40000)), ((328883/500000),(421801/500000)), ((274133/500000),(766289/1000000)), ((107149/200000),(421801/500000)), ((597659/1000000),(43457/50000)), ((160749/500000),(30787/62500)), ((8249/31250),(223313/500000)), ((268153/500000),(220/251)), ((158763/250000),(220/251)), ((851883/1000000),1), ((85827/500000),(439841/1000000)), ((16667/125000),(118961/250000)), ((190231/250000),1)]
def cutGroup7 : List Cut := [⟨21,5,false,(43457/50000)⟩, ⟨22,12,true,(16667/125000)⟩, ⟨23,1,true,(160749/500000)⟩, ⟨24,4,true,(107149/200000)⟩, ⟨25,3,true,(274133/500000)⟩, ⟨26,5,true,(597659/1000000)⟩, ⟨0,0,true,(57/320)⟩, ⟨1,0,false,(99181/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((57/320),(99181/200000)), ((160749/500000),(49087/100000)), ((67423/100000),(841881/1000000)), ((274133/500000),(766289/1000000)), ((107149/200000),(421801/500000)), ((597659/1000000),(43457/50000)), ((160749/500000),(30787/62500)), ((8249/31250),(223313/500000)), ((268153/500000),(220/251)), ((158763/250000),(220/251)), ((871319/1000000),1), ((57/320),(212809/500000)), ((16823/125000),(93969/200000)), ((190231/250000),1)]
def cutGroup8 : List Cut := [⟨2,11,false,(212809/500000)⟩, ⟨3,12,true,(16823/125000)⟩, ⟨4,11,true,(57/320)⟩, ⟨5,1,false,(49087/100000)⟩, ⟨5,2,true,(67423/100000)⟩, ⟨6,12,false,(93969/200000)⟩, ⟨7,2,false,(841881/1000000)⟩, ⟨7,10,true,(871319/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((57/320),(99181/200000)), ((160749/500000),(49087/100000)), ((67423/100000),(841881/1000000)), ((274133/500000),(756669/1000000)), ((107149/200000),(421801/500000)), ((151441/250000),(868833/1000000)), ((160749/500000),(239531/500000)), ((8249/31250),(26661/62500)), ((268153/500000),(10623/12500)), ((158763/250000),(220/251)), ((871319/1000000),1), ((57/320),(212809/500000)), ((16823/125000),(93969/200000)), ((96511/125000),1)]
def cutGroup9 : List Cut := [⟨8,3,false,(756669/1000000)⟩, ⟨9,5,false,(868833/1000000)⟩, ⟨9,13,true,(96511/125000)⟩, ⟨10,5,true,(151441/250000)⟩, ⟨10,6,false,(239531/500000)⟩, ⟨10,7,false,(26661/62500)⟩, ⟨27,8,false,(54119/62500)⟩, ⟨28,8,false,(10623/12500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((89357/500000),(492919/1000000)), ((160749/500000),(49087/100000)), ((67423/100000),(841881/1000000)), ((274133/500000),(756669/1000000)), ((107149/200000),(841881/1000000)), ((151441/250000),(868833/1000000)), ((83691/250000),(239531/500000)), ((2169/8000),(26661/62500)), ((555867/1000000),(10623/12500)), ((649899/1000000),(220/251)), ((871319/1000000),1), ((89357/500000),(212809/500000)), ((16823/125000),(93969/200000)), ((96511/125000),1)]
def cutGroup10 : List Cut := [⟨11,8,true,(555867/1000000)⟩, ⟨12,9,true,(649899/1000000)⟩, ⟨13,0,false,(492919/1000000)⟩, ⟨13,7,true,(2169/8000)⟩, ⟨14,6,true,(83691/250000)⟩, ⟨16,4,false,(841881/1000000)⟩, ⟨17,0,true,(89357/500000)⟩, ⟨18,11,true,(89357/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨19,2,false,(52443/62500)⟩, ⟨20,4,false,(52443/62500)⟩, ⟨21,5,false,(867993/1000000)⟩, ⟨22,12,true,(134923/1000000)⟩, ⟨23,1,true,(83691/250000)⟩, ⟨24,4,true,(274133/500000)⟩, ⟨25,3,true,(699/1250)⟩, ⟨26,5,true,(151601/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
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
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  exact coordinate_bounds p hbox hs hstate24


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRmpmmp
