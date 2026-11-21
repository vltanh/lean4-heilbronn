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

/-! The scalar contradiction of the AB/EF route BoundsRpppmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRpppmp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (4,6,9) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (6,9,8) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: tb8
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 5, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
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

def seeds : List Endpoint := [⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,1) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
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
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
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
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [49, 44, 47, 45, 0], ⟨234, true, (107811/1000000)⟩⟩, ⟨.polynomial 1, [47, 36, 44, 42, 2], ⟨246, true, (120173/1000000)⟩⟩, ⟨.polynomial 2, [60, 34, 58, 35, 14], ⟨138, true, (85997/500000)⟩⟩, ⟨.polynomial 3, [65, 27, 57, 48, 12], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [49, 31, 48, 33, 8], ⟨148, true, (22037/200000)⟩⟩, ⟨.polynomial 5, [65, 28, 57, 50, 14], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 6, [64, 25, 58, 37, 14], ⟨139, true, (99119/1000000)⟩⟩, ⟨.polynomial 7, [50, 26, 1, 33, 8], ⟨149, true, (97719/1000000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (97719/1000000)⟩, ⟨139, true, (99119/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨148, true, (22037/200000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨138, true, (85997/500000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨234, true, (107811/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 58, 3, 67, 52, 61, 8], ⟨46, true, (9941/100000)⟩⟩, ⟨.polynomial 9, [39, 52, 26, 8, 2, 7, 12], ⟨369, true, (19733/200000)⟩⟩, ⟨.polynomial 10, [65, 50, 34, 71, 64, 52, 14], ⟨17, true, (112813/1000000)⟩⟩, ⟨.polynomial 11, [52, 4, 46, 42, 50, 41, 17], ⟨569, true, (56543/500000)⟩⟩, ⟨.polynomial 12, [71, 3, 10], ⟨24, true, (312583/1000000)⟩⟩, ⟨.polynomial 13, [67, 2, 37], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 14, [10, 54, 42], ⟨245, true, (306173/1000000)⟩⟩, ⟨.polynomial 15, [56, 50, 3], ⟨259, true, (149543/500000)⟩⟩]
def state1 : List Endpoint := [⟨259, true, (149543/500000)⟩, ⟨245, true, (306173/1000000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨24, true, (312583/1000000)⟩, ⟨569, true, (56543/500000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨369, true, (19733/200000)⟩, ⟨46, true, (9941/100000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 26], ⟨15, true, (97267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [32, 15, 8, 76, 73, 64, 49], ⟨368, true, (62697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [31, 54, 68, 77, 72, 14, 40], ⟨467, true, (9739/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [30, 1, 69, 76, 2, 50, 39], ⟨156, true, (162341/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [29, 44, 9, 74, 35, 34], ⟨27, false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [30, 45, 10, 75, 8, 66], ⟨247, true, (777/6250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [31, 46, 11, 76, 82, 25], ⟨127, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [32, 47, 12, 77, 79, 55, 20], ⟨378, true, (3929/31250)⟩⟩]
def state2 : List Endpoint := [⟨378, true, (3929/31250)⟩, ⟨127, false, (1297/2000)⟩, ⟨247, true, (777/6250)⟩, ⟨27, false, (573089/1000000)⟩, ⟨156, true, (162341/1000000)⟩, ⟨467, true, (9739/100000)⟩, ⟨368, true, (62697/500000)⟩, ⟨15, true, (97267/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [29, 14, 59, 72, 84, 82, 76], ⟨16, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [28, 50, 63, 23, 9, 51, 44], ⟨569, true, (158599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [28, 47, 60, 4, 86, 12, 78], ⟨17, true, (158513/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [28, 1, 62, 68, 12, 70], ⟨246, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [29, 2, 63, 69, 31, 57, 20], ⟨146, false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [30, 3, 64, 70, 31, 55], ⟨469, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 48, 11, 54, 75, 2], ⟨247, true, (12499/100000)⟩⟩, ⟨.polynomial 17, [88, 6, 61], ⟨13, true, (75493/250000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (75493/250000)⟩, ⟨247, true, (12499/100000)⟩, ⟨469, false, (1297/2000)⟩, ⟨146, false, (79083/125000)⟩, ⟨246, true, (123529/1000000)⟩, ⟨17, true, (158513/1000000)⟩, ⟨569, true, (158599/1000000)⟩, ⟨16, true, (28993/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨13, true, (75493/250000)⟩, ⟨247, true, (12499/100000)⟩, ⟨469, false, (1297/2000)⟩, ⟨146, false, (79083/125000)⟩, ⟨17, true, (158513/1000000)⟩, ⟨569, true, (158599/1000000)⟩, ⟨16, true, (28993/250000)⟩, ⟨378, true, (3929/31250)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨156, true, (162341/1000000)⟩, ⟨467, true, (9739/100000)⟩, ⟨368, true, (62697/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 24, 27, 31, 32, 33, 34, 35, 36, 39, 41, 44, 45, 47, 48, 50, 51, 53, 54, 56, 58, 60, 61, 62, 64, 65, 67, 68, 69, 70, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 89, 91, 92, 95] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 18, [54, 50, 12], ⟨38, true, (155697/500000)⟩⟩, ⟨.polynomial 19, [54, 5, 32], ⟨14, true, (344513/1000000)⟩⟩, ⟨.polynomial 20, [3, 44, 35], ⟨245, true, (31099/100000)⟩⟩, ⟨.polynomial 21, [46, 44, 13], ⟨125, true, (348341/1000000)⟩⟩, ⟨.polynomial 22, [47, 42, 9], ⟨259, true, (344599/1000000)⟩⟩, ⟨.polynomial 23, [36, 16, 32], ⟨146, true, (28339/100000)⟩⟩, ⟨.polynomial 24, [17, 35, 32], ⟨469, true, (28339/100000)⟩⟩, ⟨.polynomial 1, [4, 45, 51, 50, 24], ⟨246, true, (31031/250000)⟩⟩]
def state4 : List Endpoint := [⟨246, true, (31031/250000)⟩, ⟨469, true, (28339/100000)⟩, ⟨146, true, (28339/100000)⟩, ⟨259, true, (344599/1000000)⟩, ⟨125, true, (348341/1000000)⟩, ⟨245, true, (31099/100000)⟩, ⟨14, true, (344513/1000000)⟩, ⟨38, true, (155697/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 2, [8, 44, 7, 45, 31], ⟨138, true, (190919/1000000)⟩⟩, ⟨.polynomial 25, [55, 20, 1, 40, 12], ⟨247, true, (125077/1000000)⟩⟩, ⟨.polynomial 5, [66, 23, 62, 56, 32], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 7, [55, 39, 0, 43, 28], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 8, [58, 62, 26, 67, 57, 18, 28], ⟨46, true, (20391/200000)⟩⟩, ⟨.polynomial 26, [7, 55, 24, 9, 44, 56, 33], ⟨167, true, (99897/1000000)⟩⟩, ⟨.polynomial 27, [25, 9, 43, 57, 7, 56, 34], ⟨679, true, (99369/1000000)⟩⟩, ⟨.polynomial 12, [70, 2, 7], ⟨24, true, (319079/1000000)⟩⟩]
def state5 : List Endpoint := [⟨24, true, (319079/1000000)⟩, ⟨679, true, (99369/1000000)⟩, ⟨167, true, (99897/1000000)⟩, ⟨46, true, (20391/200000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨247, true, (125077/1000000)⟩, ⟨138, true, (190919/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 14, [6, 58, 49], ⟨245, true, (311077/1000000)⟩⟩, ⟨.polynomial 28, [58, 57, 3], ⟨127, true, (285897/1000000)⟩⟩, ⟨.polynomial 29, [58, 56, 3], ⟨279, true, (285369/1000000)⟩⟩, ⟨.polynomial 30, [50, 30, 5], ⟨146, true, (290287/1000000)⟩⟩, ⟨.polynomial 31, [31, 49, 5], ⟨469, true, (289759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [30, 61, 72, 76, 20, 68, 28], ⟨368, true, (133751/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 61, 72, 77, 75, 12, 52], ⟨467, true, (49091/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [45, 54, 27, 76, 7, 69], ⟨247, true, (125123/1000000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (125123/1000000)⟩, ⟨467, true, (49091/500000)⟩, ⟨368, true, (133751/1000000)⟩, ⟨469, true, (289759/1000000)⟩, ⟨146, true, (290287/1000000)⟩, ⟨279, true, (285369/1000000)⟩, ⟨127, true, (285897/1000000)⟩, ⟨245, true, (311077/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [46, 55, 28, 77, 23, 60, 15], ⟨378, true, (132067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [44, 5, 66, 17, 20, 57, 53], ⟨569, true, (176327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [44, 5, 64, 18, 82, 24, 78], ⟨16, true, (59843/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [45, 56, 8, 3, 83, 25, 79], ⟨17, true, (174887/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [45, 2, 66, 71, 11, 72], ⟨246, true, (62067/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [46, 3, 67, 72, 48, 63, 17], ⟨146, false, (126531/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 16, 7, 61, 76, 1], ⟨247, true, (125949/1000000)⟩⟩, ⟨.polynomial 17, [85, 4, 66], ⟨13, true, (152843/500000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (152843/500000)⟩, ⟨247, true, (125949/1000000)⟩, ⟨146, false, (126531/200000)⟩, ⟨246, true, (62067/500000)⟩, ⟨17, true, (174887/1000000)⟩, ⟨16, true, (59843/500000)⟩, ⟨569, true, (176327/1000000)⟩, ⟨378, true, (132067/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨13, true, (152843/500000)⟩, ⟨247, true, (125949/1000000)⟩, ⟨146, false, (126531/200000)⟩, ⟨17, true, (174887/1000000)⟩, ⟨16, true, (59843/500000)⟩, ⟨569, true, (176327/1000000)⟩, ⟨378, true, (132067/1000000)⟩, ⟨467, true, (49091/500000)⟩, ⟨368, true, (133751/1000000)⟩, ⟨127, true, (285897/1000000)⟩, ⟨679, true, (99369/1000000)⟩, ⟨46, true, (20391/200000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨469, false, (1297/2000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 9, 10, 14, 17, 19, 20, 34, 40, 41, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 18, [53, 49, 8], ⟨38, true, (319751/1000000)⟩⟩, ⟨.polynomial 19, [53, 4, 32], ⟨14, true, (360887/1000000)⟩⟩, ⟨.polynomial 20, [3, 43, 35], ⟨245, true, (311949/1000000)⟩⟩, ⟨.polynomial 22, [45, 40, 8], ⟨259, true, (362327/1000000)⟩⟩, ⟨.polynomial 24, [11, 33, 14], ⟨469, true, (290551/1000000)⟩⟩, ⟨.polynomial 1, [2, 42, 48, 47, 24], ⟨246, true, (62121/500000)⟩⟩, ⟨.polynomial 2, [6, 41, 5, 42, 31], ⟨138, true, (195557/1000000)⟩⟩, ⟨.polynomial 25, [52, 14, 1, 38, 9], ⟨247, true, (25193/200000)⟩⟩]
def state8 : List Endpoint := [⟨247, true, (25193/200000)⟩, ⟨138, true, (195557/1000000)⟩, ⟨246, true, (62121/500000)⟩, ⟨469, true, (290551/1000000)⟩, ⟨259, true, (362327/1000000)⟩, ⟨245, true, (311949/1000000)⟩, ⟨14, true, (360887/1000000)⟩, ⟨38, true, (319751/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 5, [63, 20, 59, 53, 32], ⟨129, true, (1528/15625)⟩⟩, ⟨.polynomial 7, [52, 37, 0, 41, 28], ⟨149, true, (1528/15625)⟩⟩, ⟨.polynomial 32, [50, 62, 49, 8, 19, 21, 37], ⟨167, true, (5171/50000)⟩⟩, ⟨.polynomial 8, [56, 60, 27, 65, 55, 15, 29], ⟨46, true, (102367/1000000)⟩⟩, ⟨.polynomial 27, [19, 8, 41, 54, 7, 53, 34], ⟨679, true, (25813/250000)⟩⟩, ⟨.polynomial 14, [5, 54, 46], ⟨245, true, (62393/200000)⟩⟩, ⟨.polynomial 28, [54, 53, 3], ⟨127, true, (14471/50000)⟩⟩, ⟨.polynomial 29, [54, 52, 2], ⟨279, true, (72313/250000)⟩⟩]
def state9 : List Endpoint := [⟨279, true, (72313/250000)⟩, ⟨127, true, (14471/50000)⟩, ⟨245, true, (62393/200000)⟩, ⟨679, true, (25813/250000)⟩, ⟨46, true, (102367/1000000)⟩, ⟨167, true, (5171/50000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 30, [47, 23, 5], ⟨146, true, (147301/500000)⟩⟩, ⟨.polynomial 31, [24, 46, 4], ⟨469, true, (147217/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [33, 57, 68, 72, 17, 64, 24], ⟨368, true, (17017/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 57, 68, 73, 71, 11, 49], ⟨467, true, (49163/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [44, 51, 23, 72, 19, 55, 13], ⟨378, true, (16709/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [42, 4, 61, 15, 17, 53, 49], ⟨569, true, (45881/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [42, 4, 59, 16, 77, 20, 73], ⟨16, true, (7589/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 52, 7, 15, 78, 21, 74], ⟨17, true, (36281/200000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (36281/200000)⟩, ⟨16, true, (7589/62500)⟩, ⟨569, true, (45881/250000)⟩, ⟨378, true, (16709/125000)⟩, ⟨467, true, (49163/500000)⟩, ⟨368, true, (17017/125000)⟩, ⟨469, true, (147217/500000)⟩, ⟨146, true, (147301/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [43, 2, 61, 66, 10, 67], ⟨246, true, (31061/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [27, 14, 5, 56, 70, 0], ⟨247, true, (126123/1000000)⟩⟩, ⟨.polynomial 17, [79, 3, 60], ⟨13, true, (9607/31250)⟩⟩, ⟨.polynomial 18, [80, 76, 8], ⟨38, true, (40267/125000)⟩⟩, ⟨.polynomial 19, [80, 4, 59], ⟨14, true, (73481/200000)⟩⟩, ⟨.polynomial 20, [3, 70, 62], ⟨245, true, (312123/1000000)⟩⟩, ⟨.polynomial 22, [72, 67, 8], ⟨259, true, (92381/250000)⟩⟩, ⟨.polynomial 24, [11, 60, 18], ⟨469, true, (147289/500000)⟩⟩]
def state11 : List Endpoint := [⟨469, true, (147289/500000)⟩, ⟨259, true, (92381/250000)⟩, ⟨245, true, (312123/1000000)⟩, ⟨14, true, (73481/200000)⟩, ⟨38, true, (40267/125000)⟩, ⟨13, true, (9607/31250)⟩, ⟨247, true, (126123/1000000)⟩, ⟨246, true, (31061/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 1, [2, 69, 75, 74, 51], ⟨246, true, (15533/125000)⟩⟩, ⟨.polynomial 2, [6, 68, 5, 69, 58], ⟨138, true, (39391/200000)⟩⟩, ⟨.polynomial 25, [79, 14, 1, 65, 36], ⟨247, true, (63063/500000)⟩⟩, ⟨.polynomial 32, [75, 87, 74, 6, 20, 23, 62], ⟨167, true, (3281/31250)⟩⟩, ⟨.polynomial 8, [81, 85, 52, 90, 80, 13, 54], ⟨46, true, (102559/1000000)⟩⟩, ⟨.polynomial 27, [17, 6, 66, 79, 5, 78, 59], ⟨679, true, (1639/15625)⟩⟩, ⟨.polynomial 28, [78, 77, 2], ⟨127, true, (18187/62500)⟩⟩, ⟨.polynomial 29, [78, 76, 1], ⟨279, true, (18181/62500)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (18181/62500)⟩, ⟨127, true, (18187/62500)⟩, ⟨679, true, (1639/15625)⟩, ⟨46, true, (102559/1000000)⟩, ⟨167, true, (3281/31250)⟩, ⟨247, true, (63063/500000)⟩, ⟨138, true, (39391/200000)⟩, ⟨246, true, (15533/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨279, true, (18181/62500)⟩, ⟨127, true, (18187/62500)⟩, ⟨679, true, (1639/15625)⟩, ⟨46, true, (102559/1000000)⟩, ⟨167, true, (3281/31250)⟩, ⟨247, true, (63063/500000)⟩, ⟨138, true, (39391/200000)⟩, ⟨246, true, (15533/125000)⟩, ⟨259, true, (92381/250000)⟩, ⟨14, true, (73481/200000)⟩, ⟨38, true, (40267/125000)⟩, ⟨17, true, (36281/200000)⟩, ⟨378, true, (16709/125000)⟩, ⟨467, true, (49163/500000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 16, 19, 20, 30, 31, 42, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [35, 13, 4], ⟨146, true, (148159/500000)⟩⟩, ⟨.polynomial 31, [14, 34, 3], ⟨469, true, (148111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [21, 45, 56, 60, 12, 52, 14], ⟨368, true, (8549/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [33, 45, 56, 61, 59, 8, 37], ⟨467, true, (6147/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [32, 39, 15, 60, 14, 43, 10], ⟨378, true, (134139/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [30, 4, 49, 12, 13, 41, 37], ⟨569, true, (46621/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [30, 4, 47, 13, 65, 15, 61], ⟨16, true, (24423/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [31, 40, 7, 12, 66, 16, 62], ⟨17, true, (184071/1000000)⟩⟩]
def state13 : List Endpoint := [⟨17, true, (184071/1000000)⟩, ⟨16, true, (24423/200000)⟩, ⟨569, true, (46621/250000)⟩, ⟨378, true, (134139/1000000)⟩, ⟨467, true, (6147/62500)⟩, ⟨368, true, (8549/62500)⟩, ⟨469, true, (148111/500000)⟩, ⟨146, true, (148159/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [24, 12, 4, 43, 57, 15], ⟨247, true, (25231/200000)⟩⟩, ⟨.polynomial 17, [66, 2, 47], ⟨13, true, (61623/200000)⟩⟩, ⟨.polynomial 18, [67, 63, 7], ⟨38, true, (10087/31250)⟩⟩, ⟨.polynomial 19, [67, 3, 46], ⟨14, true, (370071/1000000)⟩⟩, ⟨.polynomial 20, [3, 57, 49], ⟨245, true, (62431/200000)⟩⟩, ⟨.polynomial 22, [59, 54, 7], ⟨259, true, (93121/250000)⟩⟩, ⟨.polynomial 24, [10, 47, 16], ⟨469, true, (37031/125000)⟩⟩, ⟨.polynomial 1, [2, 56, 62, 61, 38], ⟨246, true, (31067/250000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (31067/250000)⟩, ⟨469, true, (37031/125000)⟩, ⟨259, true, (93121/250000)⟩, ⟨245, true, (62431/200000)⟩, ⟨14, true, (370071/1000000)⟩, ⟨38, true, (10087/31250)⟩, ⟨13, true, (61623/200000)⟩, ⟨247, true, (25231/200000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 2, [6, 55, 5, 56, 45], ⟨138, true, (2467/12500)⟩⟩, ⟨.polynomial 32, [61, 73, 60, 5, 18, 20, 48], ⟨167, true, (21133/200000)⟩⟩, ⟨.polynomial 8, [67, 71, 38, 76, 66, 11, 40], ⟨46, true, (25659/250000)⟩⟩, ⟨.polynomial 27, [15, 5, 52, 65, 4, 64, 45], ⟨679, true, (105557/1000000)⟩⟩, ⟨.polynomial 28, [64, 63, 2], ⟨127, true, (58333/200000)⟩⟩, ⟨.polynomial 29, [64, 62, 1], ⟨279, true, (291557/1000000)⟩⟩, ⟨.polynomial 30, [57, 18, 4], ⟨146, true, (297017/1000000)⟩⟩, ⟨.polynomial 31, [19, 56, 3], ⟨469, true, (296909/1000000)⟩⟩]
def state15 : List Endpoint := [⟨469, true, (296909/1000000)⟩, ⟨146, true, (297017/1000000)⟩, ⟨279, true, (291557/1000000)⟩, ⟨127, true, (58333/200000)⟩, ⟨679, true, (105557/1000000)⟩, ⟨46, true, (25659/250000)⟩, ⟨167, true, (21133/200000)⟩, ⟨138, true, (2467/12500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [43, 67, 78, 82, 13, 74, 19], ⟨368, true, (34241/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [55, 67, 78, 83, 81, 16, 59], ⟨467, true, (98357/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [54, 61, 18, 82, 15, 65, 9], ⟨378, true, (134269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 4, 71, 11, 13, 63, 59], ⟨569, true, (46927/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [52, 4, 69, 12, 87, 16, 83], ⟨16, true, (61199/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 62, 7, 20, 88, 17, 84], ⟨17, true, (46291/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [46, 12, 4, 65, 79, 14], ⟨247, true, (126161/1000000)⟩⟩, ⟨.polynomial 17, [88, 2, 69], ⟨13, true, (154199/500000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (154199/500000)⟩, ⟨247, true, (126161/1000000)⟩, ⟨17, true, (46291/250000)⟩, ⟨16, true, (61199/500000)⟩, ⟨569, true, (46927/250000)⟩, ⟨378, true, (134269/1000000)⟩, ⟨467, true, (98357/1000000)⟩, ⟨368, true, (34241/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨13, true, (154199/500000)⟩, ⟨247, true, (126161/1000000)⟩, ⟨17, true, (46291/250000)⟩, ⟨16, true, (61199/500000)⟩, ⟨569, true, (46927/250000)⟩, ⟨378, true, (134269/1000000)⟩, ⟨467, true, (98357/1000000)⟩, ⟨368, true, (34241/250000)⟩, ⟨127, true, (58333/200000)⟩, ⟨679, true, (105557/1000000)⟩, ⟨46, true, (25659/250000)⟩, ⟨246, true, (31067/250000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨146, false, (126531/200000)⟩, ⟨469, false, (1297/2000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 16, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 18, [53, 49, 7], ⟨38, true, (80741/250000)⟩⟩, ⟨.polynomial 19, [53, 3, 33], ⟨14, true, (92791/250000)⟩⟩, ⟨.polynomial 22, [44, 39, 6], ⟨259, true, (93427/250000)⟩⟩, ⟨.polynomial 24, [9, 33, 12], ⟨469, true, (148457/500000)⟩⟩, ⟨.polynomial 2, [4, 39, 3, 40, 30], ⟨138, true, (98741/500000)⟩⟩, ⟨.polynomial 32, [45, 57, 44, 3, 13, 15, 33], ⟨167, true, (21189/200000)⟩⟩, ⟨.polynomial 8, [51, 55, 24, 60, 50, 9, 26], ⟨46, true, (102667/1000000)⟩⟩, ⟨.polynomial 27, [13, 4, 37, 49, 3, 48, 30], ⟨679, true, (3307/31250)⟩⟩]
def state17 : List Endpoint := [⟨679, true, (3307/31250)⟩, ⟨46, true, (102667/1000000)⟩, ⟨167, true, (21189/200000)⟩, ⟨138, true, (98741/500000)⟩, ⟨469, true, (148457/500000)⟩, ⟨259, true, (93427/250000)⟩, ⟨14, true, (92791/250000)⟩, ⟨38, true, (80741/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 28, [48, 47, 2], ⟨127, true, (58389/200000)⟩⟩, ⟨.polynomial 29, [48, 46, 1], ⟨279, true, (18239/62500)⟩⟩, ⟨.polynomial 30, [42, 16, 4], ⟨146, true, (148651/500000)⟩⟩, ⟨.polynomial 31, [17, 41, 3], ⟨469, true, (297181/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [29, 51, 62, 66, 11, 58, 17], ⟨368, true, (27403/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [40, 51, 62, 67, 65, 14, 44], ⟨467, true, (49179/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [39, 46, 16, 66, 13, 49, 9], ⟨378, true, (67153/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [37, 4, 55, 26, 12, 48, 44], ⟨569, true, (94107/500000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (94107/500000)⟩, ⟨378, true, (67153/500000)⟩, ⟨467, true, (49179/500000)⟩, ⟨368, true, (27403/200000)⟩, ⟨469, true, (297181/1000000)⟩, ⟨146, true, (148651/500000)⟩, ⟨279, true, (18239/62500)⟩, ⟨127, true, (58389/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [37, 4, 53, 27, 71, 14, 67], ⟨16, true, (61257/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [38, 47, 7, 18, 72, 15, 68], ⟨17, true, (185613/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [32, 12, 4, 50, 63, 29], ⟨247, true, (63081/500000)⟩⟩, ⟨.polynomial 17, [72, 2, 53], ⟨13, true, (154257/500000)⟩⟩, ⟨.polynomial 18, [73, 69, 7], ⟨38, true, (64603/200000)⟩⟩, ⟨.polynomial 19, [73, 3, 53], ⟨14, true, (371613/1000000)⟩⟩, ⟨.polynomial 22, [64, 59, 6], ⟨259, true, (187107/500000)⟩⟩, ⟨.polynomial 24, [9, 53, 15], ⟨469, true, (148591/500000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (148591/500000)⟩, ⟨259, true, (187107/500000)⟩, ⟨14, true, (371613/1000000)⟩, ⟨38, true, (64603/200000)⟩, ⟨13, true, (154257/500000)⟩, ⟨247, true, (63081/500000)⟩, ⟨17, true, (185613/1000000)⟩, ⟨16, true, (61257/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [4, 59, 3, 60, 50], ⟨138, true, (197521/1000000)⟩⟩, ⟨.polynomial 32, [65, 77, 64, 3, 16, 18, 53], ⟨167, true, (106061/1000000)⟩⟩, ⟨.polynomial 8, [71, 75, 44, 80, 70, 9, 46], ⟨46, true, (2567/25000)⟩⟩, ⟨.polynomial 27, [13, 4, 57, 69, 3, 68, 50], ⟨679, true, (105933/1000000)⟩⟩, ⟨.polynomial 33, [8, 59, 3, 80, 7, 60, 52], ⟨347, true, (51197/500000)⟩⟩, ⟨.polynomial 28, [69, 68, 3], ⟨127, true, (292061/1000000)⟩⟩, ⟨.polynomial 29, [69, 67, 2], ⟨279, true, (291933/1000000)⟩⟩, ⟨.polynomial 30, [63, 17, 5], ⟨146, true, (297419/1000000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (297419/1000000)⟩, ⟨279, true, (291933/1000000)⟩, ⟨127, true, (292061/1000000)⟩, ⟨347, true, (51197/500000)⟩, ⟨679, true, (105933/1000000)⟩, ⟨46, true, (2567/25000)⟩, ⟨167, true, (106061/1000000)⟩, ⟨138, true, (197521/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨146, true, (297419/1000000)⟩, ⟨279, true, (291933/1000000)⟩, ⟨127, true, (292061/1000000)⟩, ⟨347, true, (51197/500000)⟩, ⟨679, true, (105933/1000000)⟩, ⟨46, true, (2567/25000)⟩, ⟨167, true, (106061/1000000)⟩, ⟨138, true, (197521/1000000)⟩, ⟨259, true, (187107/500000)⟩, ⟨14, true, (371613/1000000)⟩, ⟨38, true, (64603/200000)⟩, ⟨247, true, (63081/500000)⟩, ⟨17, true, (185613/1000000)⟩, ⟨378, true, (67153/500000)⟩, ⟨467, true, (49179/500000)⟩, ⟨246, true, (31067/250000)⟩, ⟨149, true, (1528/15625)⟩, ⟨129, true, (1528/15625)⟩, ⟨469, false, (1297/2000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 17, 18, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 31, [14, 31, 4], ⟨469, true, (297291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [21, 39, 50, 54, 11, 46, 14], ⟨368, true, (137029/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [29, 34, 14, 53, 12, 37, 9], ⟨378, true, (134317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [28, 3, 42, 18, 11, 36, 33], ⟨569, true, (188423/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [28, 3, 41, 19, 58, 13, 54], ⟨16, true, (61281/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [29, 36, 6, 16, 59, 14, 55], ⟨17, true, (185797/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [25, 12, 44, 45, 28, 42, 9], ⟨346, true, (7473/50000)⟩⟩, ⟨.polynomial 17, [59, 2, 41], ⟨13, true, (154281/500000)⟩⟩]
def state21 : List Endpoint := [⟨13, true, (154281/500000)⟩, ⟨346, true, (7473/50000)⟩, ⟨17, true, (185797/1000000)⟩, ⟨16, true, (61281/500000)⟩, ⟨569, true, (188423/1000000)⟩, ⟨378, true, (134317/1000000)⟩, ⟨368, true, (137029/1000000)⟩, ⟨469, true, (297291/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 18, [60, 56, 6], ⟨38, true, (323029/1000000)⟩⟩, ⟨.polynomial 19, [60, 3, 41], ⟨14, true, (371797/1000000)⟩⟩, ⟨.polynomial 22, [51, 47, 6], ⟨259, true, (374423/1000000)⟩⟩, ⟨.polynomial 2, [3, 46, 2, 47, 39], ⟨138, true, (197533/1000000)⟩⟩, ⟨.polynomial 32, [51, 63, 50, 2, 14, 17, 41], ⟨167, true, (26527/250000)⟩⟩, ⟨.polynomial 8, [57, 61, 34, 66, 56, 8, 36], ⟨46, true, (51343/500000)⟩⟩, ⟨.polynomial 27, [28, 3, 45, 55, 13, 54, 40], ⟨679, true, (105977/1000000)⟩⟩, ⟨.polynomial 34, [31, 61, 32, 8, 57, 49, 40], ⟨369, true, (6293/62500)⟩⟩]
def state22 : List Endpoint := [⟨369, true, (6293/62500)⟩, ⟨679, true, (105977/1000000)⟩, ⟨46, true, (51343/500000)⟩, ⟨167, true, (26527/250000)⟩, ⟨138, true, (197533/1000000)⟩, ⟨259, true, (374423/1000000)⟩, ⟨14, true, (371797/1000000)⟩, ⟨38, true, (323029/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 35, [62, 53, 0], ⟨239, true, (8959/31250)⟩⟩, ⟨.polynomial 28, [56, 55, 4], ⟨127, true, (73027/250000)⟩⟩, ⟨.polynomial 29, [56, 55, 3], ⟨279, true, (291977/1000000)⟩⟩, ⟨.polynomial 30, [51, 33, 6], ⟨146, true, (148733/500000)⟩⟩, ⟨.polynomial 31, [34, 51, 5], ⟨469, true, (59467/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [41, 59, 70, 74, 12, 66, 18], ⟨368, true, (137033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [49, 54, 16, 73, 13, 57, 10], ⟨378, true, (134321/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [48, 3, 62, 38, 12, 56, 53], ⟨569, true, (188509/1000000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (188509/1000000)⟩, ⟨378, true, (134321/1000000)⟩, ⟨368, true, (137033/1000000)⟩, ⟨469, true, (59467/200000)⟩, ⟨146, true, (148733/500000)⟩, ⟨279, true, (291977/1000000)⟩, ⟨127, true, (73027/250000)⟩, ⟨239, true, (8959/31250)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨569, true, (188509/1000000)⟩, ⟨378, true, (134321/1000000)⟩, ⟨368, true, (137033/1000000)⟩, ⟨469, true, (59467/200000)⟩, ⟨279, true, (291977/1000000)⟩, ⟨127, true, (73027/250000)⟩, ⟨239, true, (8959/31250)⟩, ⟨679, true, (105977/1000000)⟩, ⟨46, true, (51343/500000)⟩, ⟨14, true, (371797/1000000)⟩, ⟨247, true, (63081/500000)⟩, ⟨467, true, (49179/500000)⟩, ⟨246, true, (31067/250000)⟩, ⟨469, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 5, 6, 7, 9, 10, 14, 35, 38, 39, 42, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [18, 3, 28, 12, 45, 9, 41], ⟨16, true, (122581/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [19, 24, 5, 11, 46, 10, 42], ⟨17, true, (11617/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [15, 9, 25, 13, 18, 39, 8], ⟨237, true, (124797/1000000)⟩⟩, ⟨.polynomial 18, [46, 42, 5], ⟨38, true, (323033/1000000)⟩⟩, ⟨.polynomial 19, [46, 2, 28], ⟨14, true, (11621/31250)⟩⟩, ⟨.polynomial 22, [37, 33, 5], ⟨259, true, (374509/1000000)⟩⟩, ⟨.polynomial 32, [36, 48, 35, 1, 11, 14, 27], ⟨167, true, (6633/62500)⟩⟩, ⟨.polynomial 8, [42, 46, 22, 51, 41, 6, 24], ⟨46, true, (3209/31250)⟩⟩]
def state24 : List Endpoint := [⟨46, true, (3209/31250)⟩, ⟨167, true, (6633/62500)⟩, ⟨259, true, (374509/1000000)⟩, ⟨14, true, (11621/31250)⟩, ⟨38, true, (323033/1000000)⟩, ⟨237, true, (124797/1000000)⟩, ⟨17, true, (11617/62500)⟩, ⟨16, true, (122581/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 27, [19, 2, 31, 40, 11, 39, 28], ⟨679, true, (21199/200000)⟩⟩, ⟨.polynomial 28, [39, 38, 2], ⟨127, true, (9129/31250)⟩⟩, ⟨.polynomial 29, [39, 38, 1], ⟨279, true, (58399/200000)⟩⟩, ⟨.polynomial 30, [35, 22, 4], ⟨146, true, (148743/500000)⟩⟩, ⟨.polynomial 31, [23, 35, 3], ⟨469, true, (297353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [27, 42, 53, 57, 9, 49, 14], ⟨368, true, (68517/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [33, 2, 44, 26, 8, 39, 36], ⟨569, true, (37709/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [33, 2, 43, 27, 60, 10, 56], ⟨16, true, (122589/1000000)⟩⟩]
def state25 : List Endpoint := [⟨16, true, (122589/1000000)⟩, ⟨569, true, (37709/200000)⟩, ⟨368, true, (68517/500000)⟩, ⟨469, true, (297353/1000000)⟩, ⟨146, true, (148743/500000)⟩, ⟨279, true, (58399/200000)⟩, ⟨127, true, (9129/31250)⟩, ⟨679, true, (21199/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [34, 39, 5, 26, 61, 11, 57], ⟨17, true, (185903/1000000)⟩⟩, ⟨.polynomial 17, [60, 1, 43], ⟨13, true, (308589/1000000)⟩⟩, ⟨.polynomial 18, [61, 57, 4], ⟨38, true, (161517/500000)⟩⟩, ⟨.polynomial 19, [61, 2, 43], ⟨14, true, (371903/1000000)⟩⟩, ⟨.polynomial 22, [52, 48, 5], ⟨259, true, (74909/200000)⟩⟩, ⟨.polynomial 32, [51, 63, 50, 1, 11, 13, 42], ⟨167, true, (13267/125000)⟩⟩, ⟨.polynomial 27, [33, 1, 45, 54, 9, 53, 42], ⟨679, true, (106003/1000000)⟩⟩, ⟨.polynomial 28, [53, 52, 1], ⟨127, true, (36517/125000)⟩⟩]
def state26 : List Endpoint := [⟨127, true, (36517/125000)⟩, ⟨679, true, (106003/1000000)⟩, ⟨167, true, (13267/125000)⟩, ⟨259, true, (74909/200000)⟩, ⟨14, true, (371903/1000000)⟩, ⟨38, true, (161517/500000)⟩, ⟨13, true, (308589/1000000)⟩, ⟨17, true, (185903/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨127, true, (36517/125000)⟩, ⟨679, true, (106003/1000000)⟩, ⟨167, true, (13267/125000)⟩, ⟨259, true, (74909/200000)⟩, ⟨14, true, (371903/1000000)⟩, ⟨38, true, (161517/500000)⟩, ⟨13, true, (308589/1000000)⟩, ⟨237, true, (124797/1000000)⟩, ⟨247, true, (63081/500000)⟩, ⟨467, true, (49179/500000)⟩, ⟨246, true, (31067/250000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 21, 34, 35, 36, 42, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 61, 62, 63, 65, 66, 67, 69, 70] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [20, 19, 1], ⟨279, true, (292003/1000000)⟩⟩, ⟨.polynomial 30, [16, 10, 3], ⟨146, true, (148747/500000)⟩⟩, ⟨.polynomial 31, [11, 16, 3], ⟨469, true, (297361/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [15, 1, 24, 13, 6, 19, 16], ⟨569, true, (2357/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [15, 1, 23, 14, 35, 8, 32], ⟨16, true, (3831/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [16, 19, 4, 13, 36, 9, 33], ⟨17, true, (46479/250000)⟩⟩]
def state27 : List Endpoint := [⟨17, true, (46479/250000)⟩, ⟨16, true, (3831/31250)⟩, ⟨569, true, (2357/12500)⟩, ⟨469, true, (297361/1000000)⟩, ⟨146, true, (148747/500000)⟩, ⟨279, true, (292003/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-308589/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-371903/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-74909/200000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-2357/12500),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-3831/31250),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-124797/1000000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-46479/250000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-36517/125000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-292003/1000000),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor22 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor23 : Polynomial := [(-1,[6]), (1,[1])]
def factor24 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
def factor27 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-161517/500000),[])]
def factor29 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5]),(-1,[3])]
def factor34 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4]),(-1,[3])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (308589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((308589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (371903/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((371903/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (74909/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((74909/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨569, true, (2357/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((2357/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (3831/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((3831/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (124797/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((124797/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (46479/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((46479/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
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
  · have he := hb (⟨127, true, (36517/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((36517/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (292003/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((292003/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (161517/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((161517/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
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
  · have he := p.projected_budgets.2.t6
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((38993/250000),(502731/1000000)), ((59797/200000),(549267/1000000)), ((587851/1000000),(5407/6250)), ((530659/1000000),(5407/6250)), ((101759/200000),(5407/6250)), ((286453/500000),(436809/500000)), ((59797/200000),(549267/1000000)), ((162547/1000000),(90079/200000)), ((502041/1000000),(220/251)), ((415509/1000000),(194593/250000)), ((97477/125000),1), ((4469/25000),(31657/55000)), ((12959/100000),(10683/31250)), ((733727/1000000),1)]

def box0 : Box := [((31/251),(31537/62500)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((30963/62500),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(553493/1000000)), ((708457/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(524423/1000000)⟩, ⟨0,5,true,(475577/1000000)⟩, ⟨1,0,false,(31537/62500)⟩, ⟨1,5,true,(30963/62500)⟩, ⟨2,1,false,(558181/1000000)⟩, ⟨2,2,true,(441819/1000000)⟩, ⟨3,12,false,(553493/1000000)⟩, ⟨3,13,true,(708457/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31537/62500)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((236653/500000),(220/251)), ((30963/62500),(220/251)), ((162807/1000000),(161721/250000)), ((31/251),(607583/1000000)), ((31/251),(220/251)), ((33147/200000),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(10039/20000)), ((708457/1000000),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(236653/500000)⟩, ⟨4,12,false,(10039/20000)⟩, ⟨5,10,true,(39161/62500)⟩, ⟨6,7,false,(796989/1000000)⟩, ⟨7,6,true,(162807/1000000)⟩, ⟨8,6,false,(161721/250000)⟩, ⟨8,7,false,(607583/1000000)⟩, ⟨9,9,true,(33147/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31537/62500)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((236653/500000),(220/251)), ((30963/62500),(220/251)), ((43301/200000),(161721/250000)), ((31/251),(91503/200000)), ((320143/1000000),(220/251)), ((74069/250000),(156699/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(10039/20000)), ((708457/1000000),1)]
def cutGroup2 : List Cut := [⟨10,8,true,(30863/125000)⟩, ⟨11,9,false,(156699/200000)⟩, ⟨12,7,false,(91503/200000)⟩, ⟨13,6,true,(82571/500000)⟩, ⟨14,6,true,(43301/200000)⟩, ⟨15,8,true,(265097/1000000)⟩, ⟨16,9,true,(74069/250000)⟩, ⟨17,8,true,(320143/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31537/62500)), ((43301/200000),(558181/1000000)), ((236653/500000),(220/251)), ((94959/200000),(220/251)), ((236653/500000),(220/251)), ((30963/62500),(220/251)), ((43301/200000),(558181/1000000)), ((31/251),(91503/200000)), ((419561/1000000),(220/251)), ((163281/500000),(156699/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(10039/20000)), ((708457/1000000),1)]
def cutGroup3 : List Cut := [⟨18,6,false,(305407/500000)⟩, ⟨19,8,true,(103877/250000)⟩, ⟨20,2,true,(236653/500000)⟩, ⟨21,8,true,(419561/1000000)⟩, ⟨22,9,true,(163281/500000)⟩, ⟨23,1,true,(43301/200000)⟩, ⟨23,6,false,(558181/1000000)⟩, ⟨24,3,true,(94959/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((140911/1000000),(31537/62500)), ((43301/200000),(558181/1000000)), ((21711/40000),(220/251)), ((94959/200000),(220/251)), ((236653/500000),(220/251)), ((21711/40000),(220/251)), ((43301/200000),(558181/1000000)), ((31/251),(91503/200000)), ((419561/1000000),(220/251)), ((17231/50000),(156699/200000)), ((39161/62500),1), ((42523/250000),(31657/55000)), ((12643/100000),(404997/1000000)), ((357129/500000),1)]
def cutGroup4 : List Cut := [⟨25,2,true,(21711/40000)⟩, ⟨25,5,true,(21711/40000)⟩, ⟨26,9,true,(17231/50000)⟩, ⟨27,0,true,(140911/1000000)⟩, ⟨28,11,true,(42523/250000)⟩, ⟨29,12,true,(12643/100000)⟩, ⟨3,12,false,(404997/1000000)⟩, ⟨3,13,true,(357129/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((140911/1000000),(31537/62500)), ((43301/200000),(558181/1000000)), ((21711/40000),(868347/1000000)), ((94959/200000),(220/251)), ((478089/1000000),(220/251)), ((21711/40000),(876011/1000000)), ((43301/200000),(558181/1000000)), ((157019/1000000),(91503/200000)), ((419561/1000000),(220/251)), ((17231/50000),(156687/200000)), ((92201/125000),1), ((42523/250000),(31657/55000)), ((12643/100000),(404997/1000000)), ((44677/62500),1)]
def cutGroup5 : List Cut := [⟨4,4,true,(478089/1000000)⟩, ⟨5,2,false,(868347/1000000)⟩, ⟨5,10,true,(92201/125000)⟩, ⟨30,5,false,(876011/1000000)⟩, ⟨30,13,true,(44677/62500)⟩, ⟨31,7,true,(8917/62500)⟩, ⟨11,9,false,(156687/200000)⟩, ⟨32,7,true,(157019/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((8917/62500),(31537/62500)), ((43301/200000),(558181/1000000)), ((21711/40000),(868257/1000000)), ((94959/200000),(876011/1000000)), ((478089/1000000),(868347/1000000)), ((21711/40000),(876011/1000000)), ((268861/1000000),(558181/1000000)), ((157019/1000000),(225609/500000)), ((21897/50000),(220/251)), ((74799/200000),(156687/200000)), ((92201/125000),1), ((42523/250000),(31657/55000)), ((12643/100000),(404997/1000000)), ((44677/62500),1)]
def cutGroup6 : List Cut := [⟨12,7,false,(225609/500000)⟩, ⟨14,6,true,(268861/1000000)⟩, ⟨16,9,true,(74799/200000)⟩, ⟨19,8,true,(21897/50000)⟩, ⟨33,3,false,(876011/1000000)⟩, ⟨20,4,false,(868347/1000000)⟩, ⟨34,0,true,(8917/62500)⟩, ⟨35,2,false,(868257/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((8917/62500),(31537/62500)), ((268861/1000000),(558181/1000000)), ((21711/40000),(868257/1000000)), ((101759/200000),(868257/1000000)), ((478089/1000000),(868257/1000000)), ((21711/40000),(437317/500000)), ((268861/1000000),(558181/1000000)), ((157019/1000000),(225609/500000)), ((471917/1000000),(220/251)), ((74799/200000),(156687/200000)), ((92201/125000),1), ((42523/250000),(31657/55000)), ((25411/200000),(404997/1000000)), ((44677/62500),1)]
def cutGroup7 : List Cut := [⟨36,4,false,(868257/1000000)⟩, ⟨37,3,false,(437317/500000)⟩, ⟨38,5,false,(437317/500000)⟩, ⟨39,12,true,(25411/200000)⟩, ⟨21,8,true,(471917/1000000)⟩, ⟨23,1,true,(268861/1000000)⟩, ⟨40,3,false,(868257/1000000)⟩, ⟨24,3,true,(101759/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((38789/250000),(502731/1000000)), ((268861/1000000),(549267/1000000)), ((278607/500000),(868257/1000000)), ((101759/200000),(868257/1000000)), ((478089/1000000),(868257/1000000)), ((561307/1000000),(437317/500000)), ((268861/1000000),(558181/1000000)), ((157019/1000000),(225609/500000)), ((471917/1000000),(220/251)), ((48301/125000),(156687/200000)), ((92201/125000),1), ((4469/25000),(31657/55000)), ((6463/50000),(404997/1000000)), ((44677/62500),1)]
def cutGroup8 : List Cut := [⟨25,2,true,(278607/500000)⟩, ⟨25,5,true,(561307/1000000)⟩, ⟨26,9,true,(48301/125000)⟩, ⟨27,0,true,(38789/250000)⟩, ⟨28,11,true,(4469/25000)⟩, ⟨1,0,false,(502731/1000000)⟩, ⟨29,12,true,(6463/50000)⟩, ⟨2,1,false,(549267/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((38789/250000),(502731/1000000)), ((268861/1000000),(549267/1000000)), ((587851/1000000),(5407/6250)), ((101759/200000),(868257/1000000)), ((97409/200000),(868257/1000000)), ((561307/1000000),(437077/500000)), ((268861/1000000),(558181/1000000)), ((157019/1000000),(225609/500000)), ((471917/1000000),(220/251)), ((48301/125000),(156687/200000)), ((97477/125000),1), ((4469/25000),(31657/55000)), ((6463/50000),(10683/31250)), ((733727/1000000),1)]
def cutGroup9 : List Cut := [⟨2,2,true,(587851/1000000)⟩, ⟨3,12,false,(10683/31250)⟩, ⟨3,13,true,(146129/200000)⟩, ⟨4,4,true,(97409/200000)⟩, ⟨5,2,false,(5407/6250)⟩, ⟨5,10,true,(97477/125000)⟩, ⟨30,5,false,(437077/500000)⟩, ⟨30,13,true,(733727/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((38993/250000),(502731/1000000)), ((268861/1000000),(549267/1000000)), ((587851/1000000),(5407/6250)), ((101759/200000),(868257/1000000)), ((97409/200000),(5407/6250)), ((561307/1000000),(436809/500000)), ((59797/200000),(558181/1000000)), ((162547/1000000),(90079/200000)), ((471917/1000000),(220/251)), ((103761/250000),(194593/250000)), ((97477/125000),1), ((4469/25000),(31657/55000)), ((6463/50000),(10683/31250)), ((733727/1000000),1)]
def cutGroup10 : List Cut := [⟨11,9,false,(194593/250000)⟩, ⟨32,7,true,(162547/1000000)⟩, ⟨12,7,false,(90079/200000)⟩, ⟨14,6,true,(59797/200000)⟩, ⟨16,9,true,(103761/250000)⟩, ⟨20,4,false,(5407/6250)⟩, ⟨34,0,true,(38993/250000)⟩, ⟨38,5,false,(436809/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((38993/250000),(502731/1000000)), ((59797/200000),(549267/1000000)), ((587851/1000000),(5407/6250)), ((530659/1000000),(5407/6250)), ((101759/200000),(5407/6250)), ((286453/500000),(436809/500000)), ((59797/200000),(549267/1000000)), ((162547/1000000),(90079/200000)), ((502041/1000000),(220/251)), ((103761/250000),(194593/250000)), ((97477/125000),1), ((4469/25000),(31657/55000)), ((12959/100000),(10683/31250)), ((733727/1000000),1)]
def cutGroup11 : List Cut := [⟨39,12,true,(12959/100000)⟩, ⟨21,8,true,(502041/1000000)⟩, ⟨23,1,true,(59797/200000)⟩, ⟨23,6,false,(549267/1000000)⟩, ⟨40,3,false,(5407/6250)⟩, ⟨40,4,true,(101759/200000)⟩, ⟨24,3,true,(530659/1000000)⟩, ⟨25,5,true,(286453/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,9,true,(415509/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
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
  have hkept8 := retain_endpoints hstate7 retainChecked8
  have hstate8 := replayWithCorners_sound hs hx hr hkept8 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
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
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  exact coordinate_bounds p hs hstate27


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,8) true, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-176934077331/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-72089809587/1000000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1086996657/50000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-37393579647/200000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((724901452673/11000000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-38955137199/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-37219661/12500000000))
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
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-99306117051/1000000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-7217735943/50000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-43048269873/687500000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((48677052627/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (1,6,8) true) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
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
          [(1,[2, 13]), (-1,[1, 13])] ((113227/200000))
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

def seeds : List Endpoint := [⟨349, false, (5053748477/6250000000)⟩, ⟨345, false, (1501693521/3125000000)⟩, ⟨289, false, (8783672503/11000000000)⟩, ⟨128, false, (862960617397/1100000000000)⟩, ⟨259, false, (73553/100000)⟩, ⟨249, false, (1059452503/1250000000)⟩, ⟨124, false, (87107722547/100000000000)⟩, ⟨245, false, (58967743521/100000000000)⟩, ⟨239, false, (113227/200000)⟩, ⟨123, false, (49458572643/100000000000)⟩, ⟨15, false, (1940155961/3125000000)⟩, ⟨14, false, (358823/500000)⟩, ⟨45, false, (130677825567/200000000000)⟩, ⟨13, false, (1940155961/3125000000)⟩, ⟨34, false, (5101506073/6250000000)⟩, ⟨28, false, (5970201053853/11000000000000)⟩, ⟨12, false, (197089632741/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13070573991/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (16212070481/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3352232971/6250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20959320393/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (376232127637/1000000000000)⟩, ⟨29, true, (2684264987/20000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8292737133/25000000000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,9) true (5053748477/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((5053748477/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (1501693521/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((1501693521/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (8783672503/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((8783672503/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (862960617397/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((862960617397/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (73553/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((73553/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (1059452503/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((1059452503/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (87107722547/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((87107722547/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (58967743521/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((58967743521/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (113227/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((113227/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (49458572643/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((49458572643/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (1940155961/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((1940155961/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (358823/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((358823/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (130677825567/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((130677825567/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (1940155961/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((1940155961/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (5101506073/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((5101506073/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (5970201053853/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((5970201053853/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (197089632741/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((197089632741/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (13070573991/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-13070573991/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (16212070481/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-16212070481/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (3352232971/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-3352232971/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (20959320393/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-20959320393/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (376232127637/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-376232127637/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (2684264987/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-2684264987/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (8292737133/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-8292737133/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(1,[46, 289]), (-1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
theorem clauses_hold (_p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [52, 47, 50, 48, 3], ⟨234, true, (7209/62500)⟩⟩, ⟨.polynomial 1, [50, 39, 47, 45, 5], ⟨246, true, (4921/40000)⟩⟩, ⟨.polynomial 2, [64, 38, 62, 39, 16], ⟨138, true, (215121/1000000)⟩⟩, ⟨.polynomial 3, [72, 30, 60, 51, 14], ⟨247, true, (126091/1000000)⟩⟩, ⟨.polynomial 4, [67, 34, 63, 40, 5], ⟨48, true, (15851/125000)⟩⟩, ⟨.polynomial 5, [68, 32, 62, 42, 16], ⟨347, true, (59131/500000)⟩⟩, ⟨.polynomial 6, [5, 26, 52, 42, 6], ⟨248, true, (18617/200000)⟩⟩, ⟨.polynomial 7, [55, 37, 0, 39, 14], ⟨148, true, (26017/200000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (26017/200000)⟩, ⟨248, true, (18617/200000)⟩, ⟨347, true, (59131/500000)⟩, ⟨48, true, (15851/125000)⟩, ⟨247, true, (126091/1000000)⟩, ⟨138, true, (215121/1000000)⟩, ⟨246, true, (4921/40000)⟩, ⟨234, true, (7209/62500)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [1, 37, 54, 38, 15], ⟨489, true, (124133/1000000)⟩⟩, ⟨.polynomial 9, [76, 35, 64, 57, 20], ⟨129, true, (101987/1000000)⟩⟩, ⟨.polynomial 10, [72, 29, 65, 45, 20], ⟨139, true, (7469/62500)⟩⟩, ⟨.polynomial 11, [57, 30, 1, 40, 15], ⟨149, true, (25161/250000)⟩⟩, ⟨.polynomial 12, [46, 58, 30, 11, 1, 10, 18], ⟨369, true, (103287/1000000)⟩⟩, ⟨.polynomial 13, [71, 56, 40, 81, 70, 58, 20], ⟨17, true, (40607/250000)⟩⟩, ⟨.polynomial 14, [42, 57, 39, 59, 41, 58, 21], ⟨167, true, (6239/50000)⟩⟩, ⟨.polynomial 15, [40, 57, 36, 59, 38, 58, 22], ⟨679, true, (102671/1000000)⟩⟩]
def state1 : List Endpoint := [⟨679, true, (102671/1000000)⟩, ⟨167, true, (6239/50000)⟩, ⟨17, true, (40607/250000)⟩, ⟨369, true, (103287/1000000)⟩, ⟨149, true, (25161/250000)⟩, ⟨139, true, (7469/62500)⟩, ⟨129, true, (101987/1000000)⟩, ⟨489, true, (124133/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [40, 80, 69, 62, 11, 54, 18], ⟨46, true, (111227/1000000)⟩⟩, ⟨.polynomial 17, [61, 6, 55, 52, 59, 51, 26], ⟨569, true, (172483/1000000)⟩⟩, ⟨.polynomial 18, [86, 45, 61, 76, 83, 50, 24], ⟨57, true, (53533/500000)⟩⟩, ⟨.polynomial 19, [85, 2, 17], ⟨24, true, (81813/250000)⟩⟩, ⟨.polynomial 20, [77, 1, 51], ⟨45, true, (146533/500000)⟩⟩, ⟨.polynomial 21, [78, 7, 48], ⟨14, true, (87107/250000)⟩⟩, ⟨.polynomial 22, [66, 60, 4], ⟨259, true, (358483/1000000)⟩⟩, ⟨.polynomial 23, [63, 61, 7], ⟨279, true, (288671/1000000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (288671/1000000)⟩, ⟨259, true, (358483/1000000)⟩, ⟨14, true, (87107/250000)⟩, ⟨45, true, (146533/500000)⟩, ⟨24, true, (81813/250000)⟩, ⟨57, true, (53533/500000)⟩, ⟨569, true, (172483/1000000)⟩, ⟨46, true, (111227/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [51, 49, 9], ⟨146, true, (15539/50000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [42, 23, 8, 91, 85, 75, 61], ⟨368, true, (126163/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [41, 65, 79, 92, 83, 22, 48], ⟨467, true, (9867/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [40, 61, 83, 88, 22, 63, 19], ⟨468, true, (103619/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [40, 59, 9, 85, 83, 16, 47], ⟨179, true, (23563/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [40, 56, 15, 86, 46, 45], ⟨27, false, (70281/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [41, 57, 16, 87, 10, 78], ⟨247, true, (16543/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [42, 58, 17, 88, 98, 37], ⟨127, false, (633259/1000000)⟩⟩]
def state3 : List Endpoint := [⟨127, false, (633259/1000000)⟩, ⟨247, true, (16543/125000)⟩, ⟨27, false, (70281/125000)⟩, ⟨179, true, (23563/250000)⟩, ⟨468, true, (103619/1000000)⟩, ⟨467, true, (9867/100000)⟩, ⟨368, true, (126163/1000000)⟩, ⟨146, true, (15539/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [43, 59, 18, 89, 96, 37, 22], ⟨279, false, (298641/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [44, 60, 19, 90, 93, 69, 30], ⟨378, true, (132929/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [43, 68, 75, 85, 10, 67, 5], ⟨679, true, (32507/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [43, 22, 73, 86, 102, 97, 90], ⟨16, true, (61777/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [43, 67, 79, 5, 26, 24, 55], ⟨179, true, (47811/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [43, 12, 78, 35, 14, 66, 56], ⟨569, true, (93859/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 59, 14, 7, 105, 16, 93], ⟨17, true, (44999/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [7, 24, 79, 80, 38, 76, 33], ⟨346, true, (88801/500000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (88801/500000)⟩, ⟨17, true, (44999/250000)⟩, ⟨569, true, (93859/500000)⟩, ⟨179, true, (47811/500000)⟩, ⟨16, true, (61777/500000)⟩, ⟨679, true, (32507/250000)⟩, ⟨378, true, (132929/1000000)⟩, ⟨279, false, (298641/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, true, (88801/500000)⟩, ⟨17, true, (44999/250000)⟩, ⟨569, true, (93859/500000)⟩, ⟨179, true, (47811/500000)⟩, ⟨16, true, (61777/500000)⟩, ⟨679, true, (32507/250000)⟩, ⟨378, true, (132929/1000000)⟩, ⟨279, false, (298641/500000)⟩, ⟨127, false, (633259/1000000)⟩, ⟨247, true, (16543/125000)⟩, ⟨27, false, (70281/125000)⟩, ⟨468, true, (103619/1000000)⟩, ⟨467, true, (9867/100000)⟩, ⟨368, true, (126163/1000000)⟩, ⟨45, true, (146533/500000)⟩, ⟨46, true, (111227/1000000)⟩, ⟨167, true, (6239/50000)⟩, ⟨149, true, (25161/250000)⟩, ⟨489, true, (124133/1000000)⟩, ⟨248, true, (18617/200000)⟩, ⟨349, false, (5053748477/6250000000)⟩, ⟨345, false, (1501693521/3125000000)⟩, ⟨289, false, (8783672503/11000000000)⟩, ⟨128, false, (862960617397/1100000000000)⟩, ⟨259, false, (73553/100000)⟩, ⟨249, false, (1059452503/1250000000)⟩, ⟨124, false, (87107722547/100000000000)⟩, ⟨245, false, (58967743521/100000000000)⟩, ⟨239, false, (113227/200000)⟩, ⟨123, false, (49458572643/100000000000)⟩, ⟨15, false, (1940155961/3125000000)⟩, ⟨14, false, (358823/500000)⟩, ⟨13, false, (1940155961/3125000000)⟩, ⟨34, false, (5101506073/6250000000)⟩, ⟨28, false, (5970201053853/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13070573991/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (16212070481/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3352232971/6250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20959320393/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (2684264987/20000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8292737133/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 19, 23, 25, 28, 31, 33, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 59, 61, 62, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 88, 90, 91, 92, 93, 94, 95, 97, 101, 104, 105, 106, 107, 108, 110] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [7, 5, 48, 50, 9, 55], ⟨246, true, (64333/500000)⟩⟩, ⟨.polynomial 25, [68, 16, 0], ⟨24, true, (332893/1000000)⟩⟩, ⟨.polynomial 26, [66, 17, 2], ⟨34, true, (381829/1000000)⟩⟩, ⟨.polynomial 27, [67, 7, 47], ⟨13, true, (154777/500000)⟩⟩, ⟨.polynomial 28, [68, 64, 17], ⟨38, true, (312163/1000000)⟩⟩, ⟨.polynomial 29, [68, 6, 43], ⟨14, true, (91499/250000)⟩⟩, ⟨.polynomial 30, [59, 54, 8], ⟨259, true, (186859/500000)⟩⟩, ⟨.polynomial 31, [57, 55, 12], ⟨279, true, (79007/250000)⟩⟩]
def state5 : List Endpoint := [⟨279, true, (79007/250000)⟩, ⟨259, true, (186859/500000)⟩, ⟨14, true, (91499/250000)⟩, ⟨38, true, (312163/1000000)⟩, ⟨13, true, (154777/500000)⟩, ⟨34, true, (381829/1000000)⟩, ⟨24, true, (332893/1000000)⟩, ⟨246, true, (64333/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [46, 20, 24], ⟨146, true, (6329/20000)⟩⟩, ⟨.polynomial 0, [68, 28, 66, 65, 32], ⟨234, true, (57687/500000)⟩⟩, ⟨.polynomial 2, [6, 56, 5, 57, 43], ⟨138, true, (240393/1000000)⟩⟩, ⟨.polynomial 3, [9, 49, 74, 67, 42], ⟨247, true, (5323/40000)⟩⟩, ⟨.polynomial 4, [9, 52, 26, 58, 33], ⟨48, true, (130613/1000000)⟩⟩, ⟨.polynomial 6, [3, 31, 68, 59, 33], ⟨248, true, (97531/1000000)⟩⟩, ⟨.polynomial 8, [0, 53, 69, 54, 41], ⟨489, true, (24967/200000)⟩⟩, ⟨.polynomial 9, [83, 32, 77, 71, 46], ⟨129, true, (51489/500000)⟩⟩]
def state6 : List Endpoint := [⟨129, true, (51489/500000)⟩, ⟨489, true, (24967/200000)⟩, ⟨248, true, (97531/1000000)⟩, ⟨48, true, (130613/1000000)⟩, ⟨247, true, (5323/40000)⟩, ⟨138, true, (240393/1000000)⟩, ⟨234, true, (57687/500000)⟩, ⟨146, true, (6329/20000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 10, [12, 51, 78, 61, 46], ⟨139, true, (1551/12500)⟩⟩, ⟨.polynomial 11, [72, 52, 1, 56, 41], ⟨149, true, (100769/1000000)⟩⟩, ⟨.polynomial 14, [9, 70, 30, 72, 56, 71, 45], ⟨167, true, (134717/1000000)⟩⟩, ⟨.polynomial 16, [30, 84, 79, 74, 6, 67, 41], ⟨46, true, (22691/200000)⟩⟩, ⟨.polynomial 17, [73, 3, 68, 65, 13, 64, 49], ⟨569, true, (95577/500000)⟩⟩, ⟨.polynomial 33, [3, 79, 5, 21, 76, 65, 47], ⟨369, true, (13231/125000)⟩⟩, ⟨.polynomial 18, [91, 60, 74, 16, 88, 64, 48], ⟨57, true, (58177/500000)⟩⟩, ⟨.polynomial 19, [90, 3, 22], ⟨24, true, (335121/1000000)⟩⟩]
def state7 : List Endpoint := [⟨24, true, (335121/1000000)⟩, ⟨57, true, (58177/500000)⟩, ⟨369, true, (13231/125000)⟩, ⟨569, true, (95577/500000)⟩, ⟨46, true, (22691/200000)⟩, ⟨167, true, (134717/1000000)⟩, ⟨149, true, (100769/1000000)⟩, ⟨139, true, (1551/12500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 34, [88, 4, 24], ⟨34, true, (384057/1000000)⟩⟩, ⟨.polynomial 20, [88, 2, 66], ⟨45, true, (151177/500000)⟩⟩, ⟨.polynomial 22, [79, 74, 5], ⟨259, true, (188577/500000)⟩⟩, ⟨.polynomial 24, [65, 39, 8], ⟨146, true, (326387/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [38, 78, 89, 95, 23, 85, 34], ⟨368, true, (27171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [63, 78, 89, 96, 92, 17, 66], ⟨467, true, (49933/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [61, 68, 31, 93, 6, 86], ⟨247, true, (33341/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [62, 69, 32, 94, 96, 56, 15], ⟨279, false, (597153/1000000)⟩⟩]
def state8 : List Endpoint := [⟨279, false, (597153/1000000)⟩, ⟨247, true, (33341/250000)⟩, ⟨467, true, (49933/500000)⟩, ⟨368, true, (27171/200000)⟩, ⟨146, true, (326387/1000000)⟩, ⟨259, true, (188577/500000)⟩, ⟨45, true, (151177/500000)⟩, ⟨34, true, (384057/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [63, 70, 33, 95, 7, 79], ⟨347, true, (29819/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [64, 71, 34, 96, 28, 79, 22], ⟨378, true, (70251/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 78, 85, 92, 26, 77, 37], ⟨679, true, (13543/100000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 13, 83, 93, 103, 31, 97], ⟨16, true, (128573/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [63, 77, 88, 5, 20, 18, 71], ⟨179, true, (47899/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 9, 88, 36, 10, 76, 72], ⟨569, true, (19947/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [63, 74, 30, 7, 106, 32, 100], ⟨17, true, (194791/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [47, 20, 89, 90, 29, 86, 6], ⟨346, true, (44443/250000)⟩⟩]
def state9 : List Endpoint := [⟨346, true, (44443/250000)⟩, ⟨17, true, (194791/1000000)⟩, ⟨569, true, (19947/100000)⟩, ⟨179, true, (47899/500000)⟩, ⟨16, true, (128573/1000000)⟩, ⟨679, true, (13543/100000)⟩, ⟨378, true, (70251/500000)⟩, ⟨347, true, (29819/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨346, true, (44443/250000)⟩, ⟨17, true, (194791/1000000)⟩, ⟨569, true, (19947/100000)⟩, ⟨179, true, (47899/500000)⟩, ⟨16, true, (128573/1000000)⟩, ⟨679, true, (13543/100000)⟩, ⟨378, true, (70251/500000)⟩, ⟨279, false, (597153/1000000)⟩, ⟨247, true, (33341/250000)⟩, ⟨467, true, (49933/500000)⟩, ⟨368, true, (27171/200000)⟩, ⟨45, true, (151177/500000)⟩, ⟨46, true, (22691/200000)⟩, ⟨167, true, (134717/1000000)⟩, ⟨149, true, (100769/1000000)⟩, ⟨489, true, (24967/200000)⟩, ⟨248, true, (97531/1000000)⟩, ⟨127, false, (633259/1000000)⟩, ⟨27, false, (70281/125000)⟩, ⟨349, false, (5053748477/6250000000)⟩, ⟨345, false, (1501693521/3125000000)⟩, ⟨289, false, (8783672503/11000000000)⟩, ⟨128, false, (862960617397/1100000000000)⟩, ⟨259, false, (73553/100000)⟩, ⟨249, false, (1059452503/1250000000)⟩, ⟨124, false, (87107722547/100000000000)⟩, ⟨245, false, (58967743521/100000000000)⟩, ⟨239, false, (113227/200000)⟩, ⟨123, false, (49458572643/100000000000)⟩, ⟨14, false, (358823/500000)⟩, ⟨13, false, (1940155961/3125000000)⟩, ⟨34, false, (5101506073/6250000000)⟩, ⟨28, false, (5970201053853/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13070573991/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3352232971/6250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20959320393/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (2684264987/20000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8292737133/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 20, 21, 22, 25, 26, 48, 50, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [7, 5, 45, 47, 8, 52], ⟨246, true, (32213/250000)⟩⟩, ⟨.polynomial 25, [65, 13, 0], ⟨24, true, (335307/1000000)⟩⟩, ⟨.polynomial 26, [63, 14, 2], ⟨34, true, (384227/1000000)⟩⟩, ⟨.polynomial 27, [64, 7, 45], ⟨13, true, (314573/1000000)⟩⟩, ⟨.polynomial 28, [65, 61, 14], ⟨38, true, (64371/200000)⟩⟩, ⟨.polynomial 29, [65, 6, 41], ⟨14, true, (380791/1000000)⟩⟩, ⟨.polynomial 30, [56, 51, 8], ⟨259, true, (38547/100000)⟩⟩, ⟨.polynomial 31, [54, 52, 12], ⟨279, true, (32143/100000)⟩⟩]
def state10 : List Endpoint := [⟨279, true, (32143/100000)⟩, ⟨259, true, (38547/100000)⟩, ⟨14, true, (380791/1000000)⟩, ⟨38, true, (64371/200000)⟩, ⟨13, true, (314573/1000000)⟩, ⟨34, true, (384227/1000000)⟩, ⟨24, true, (335307/1000000)⟩, ⟨246, true, (32213/250000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [44, 17, 21], ⟨146, true, (327583/1000000)⟩⟩, ⟨.polynomial 0, [65, 25, 63, 62, 31], ⟨234, true, (29239/250000)⟩⟩, ⟨.polynomial 2, [6, 53, 5, 54, 41], ⟨138, true, (123667/500000)⟩⟩, ⟨.polynomial 3, [9, 47, 71, 64, 40], ⟨247, true, (33347/250000)⟩⟩, ⟨.polynomial 4, [9, 50, 23, 55, 32], ⟨48, true, (1063/8000)⟩⟩, ⟨.polynomial 6, [3, 28, 65, 56, 32], ⟨248, true, (783/8000)⟩⟩, ⟨.polynomial 7, [67, 52, 0, 54, 40], ⟨148, true, (131147/1000000)⟩⟩, ⟨.polynomial 8, [1, 52, 67, 53, 41], ⟨489, true, (124889/1000000)⟩⟩]
def state11 : List Endpoint := [⟨489, true, (124889/1000000)⟩, ⟨148, true, (131147/1000000)⟩, ⟨248, true, (783/8000)⟩, ⟨48, true, (1063/8000)⟩, ⟨247, true, (33347/250000)⟩, ⟨138, true, (123667/500000)⟩, ⟨234, true, (29239/250000)⟩, ⟨146, true, (327583/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 9, [81, 30, 75, 69, 45], ⟨129, true, (51497/500000)⟩⟩, ⟨.polynomial 11, [69, 50, 0, 54, 40], ⟨149, true, (100771/1000000)⟩⟩, ⟨.polynomial 35, [71, 75, 3, 82, 4, 22, 40], ⟨46, true, (56929/500000)⟩⟩, ⟨.polynomial 14, [10, 68, 28, 70, 55, 69, 45], ⟨167, true, (137323/1000000)⟩⟩, ⟨.polynomial 33, [2, 75, 3, 20, 72, 62, 45], ⟨369, true, (6617/62500)⟩⟩, ⟨.polynomial 18, [87, 57, 70, 15, 84, 61, 46], ⟨57, true, (117933/1000000)⟩⟩, ⟨.polynomial 19, [86, 3, 21], ⟨24, true, (33571/100000)⟩⟩, ⟨.polynomial 34, [84, 4, 23], ⟨34, true, (38463/100000)⟩⟩]
def state12 : List Endpoint := [⟨34, true, (38463/100000)⟩, ⟨24, true, (33571/100000)⟩, ⟨57, true, (117933/1000000)⟩, ⟨369, true, (6617/62500)⟩, ⟨167, true, (137323/1000000)⟩, ⟨46, true, (56929/500000)⟩, ⟨149, true, (100771/1000000)⟩, ⟨129, true, (51497/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [84, 2, 63], ⟨45, true, (303933/1000000)⟩⟩, ⟨.polynomial 24, [61, 34, 5], ⟨146, true, (330189/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [44, 73, 84, 90, 21, 80, 32], ⟨368, true, (138711/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 73, 84, 91, 87, 15, 62], ⟨467, true, (1249/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [58, 70, 32, 89, 15, 71, 13], ⟨468, true, (104687/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [58, 65, 30, 89, 6, 82], ⟨247, true, (417/3125)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [59, 66, 31, 90, 92, 54, 13], ⟨279, false, (597151/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [60, 67, 32, 91, 7, 75], ⟨347, true, (119351/1000000)⟩⟩]
def state13 : List Endpoint := [⟨347, true, (119351/1000000)⟩, ⟨279, false, (597151/1000000)⟩, ⟨247, true, (417/3125)⟩, ⟨468, true, (104687/1000000)⟩, ⟨467, true, (1249/12500)⟩, ⟨368, true, (138711/1000000)⟩, ⟨146, true, (330189/1000000)⟩, ⟨45, true, (303933/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [61, 68, 33, 92, 27, 75, 21], ⟨378, true, (142657/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 75, 81, 88, 25, 74, 36], ⟨679, true, (136479/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [61, 13, 79, 89, 99, 30, 93], ⟨16, true, (64699/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [61, 74, 84, 5, 18, 17, 68], ⟨179, true, (95801/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [61, 10, 84, 35, 29, 73, 69], ⟨569, true, (203863/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [61, 71, 29, 7, 102, 31, 96], ⟨17, true, (101071/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [55, 18, 85, 86, 28, 82, 6], ⟨346, true, (1789/10000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [8, 5, 84, 86, 9, 91], ⟨246, true, (25773/200000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (25773/200000)⟩, ⟨346, true, (1789/10000)⟩, ⟨17, true, (101071/500000)⟩, ⟨569, true, (203863/1000000)⟩, ⟨179, true, (95801/1000000)⟩, ⟨16, true, (64699/500000)⟩, ⟨679, true, (136479/1000000)⟩, ⟨378, true, (142657/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨246, true, (25773/200000)⟩, ⟨346, true, (1789/10000)⟩, ⟨17, true, (101071/500000)⟩, ⟨569, true, (203863/1000000)⟩, ⟨179, true, (95801/1000000)⟩, ⟨16, true, (64699/500000)⟩, ⟨679, true, (136479/1000000)⟩, ⟨378, true, (142657/1000000)⟩, ⟨279, false, (597151/1000000)⟩, ⟨468, true, (104687/1000000)⟩, ⟨467, true, (1249/12500)⟩, ⟨368, true, (138711/1000000)⟩, ⟨45, true, (303933/1000000)⟩, ⟨167, true, (137323/1000000)⟩, ⟨46, true, (56929/500000)⟩, ⟨149, true, (100771/1000000)⟩, ⟨129, true, (51497/500000)⟩, ⟨489, true, (124889/1000000)⟩, ⟨248, true, (783/8000)⟩, ⟨127, false, (633259/1000000)⟩, ⟨27, false, (70281/125000)⟩, ⟨349, false, (5053748477/6250000000)⟩, ⟨345, false, (1501693521/3125000000)⟩, ⟨289, false, (8783672503/11000000000)⟩, ⟨128, false, (862960617397/1100000000000)⟩, ⟨249, false, (1059452503/1250000000)⟩, ⟨124, false, (87107722547/100000000000)⟩, ⟨245, false, (58967743521/100000000000)⟩, ⟨239, false, (113227/200000)⟩, ⟨123, false, (49458572643/100000000000)⟩, ⟨14, false, (358823/500000)⟩, ⟨13, false, (1940155961/3125000000)⟩, ⟨34, false, (5101506073/6250000000)⟩, ⟨28, false, (5970201053853/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13070573991/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3352232971/6250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20959320393/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (2684264987/20000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8292737133/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 20, 21, 22, 23, 24, 26, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 25, [65, 14, 0], ⟨24, true, (335723/1000000)⟩⟩, ⟨.polynomial 26, [63, 15, 2], ⟨34, true, (192879/500000)⟩⟩, ⟨.polynomial 27, [64, 7, 45], ⟨13, true, (157699/500000)⟩⟩, ⟨.polynomial 28, [65, 61, 14], ⟨38, true, (324711/1000000)⟩⟩, ⟨.polynomial 29, [65, 6, 41], ⟨14, true, (194071/500000)⟩⟩, ⟨.polynomial 30, [56, 51, 8], ⟨259, true, (389863/1000000)⟩⟩, ⟨.polynomial 31, [54, 52, 12], ⟨279, true, (322479/1000000)⟩⟩, ⟨.polynomial 32, [44, 17, 20], ⟨146, true, (330243/1000000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (330243/1000000)⟩, ⟨279, true, (322479/1000000)⟩, ⟨259, true, (389863/1000000)⟩, ⟨14, true, (194071/500000)⟩, ⟨38, true, (324711/1000000)⟩, ⟨13, true, (157699/500000)⟩, ⟨34, true, (192879/500000)⟩, ⟨24, true, (335723/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 0, [65, 26, 63, 62, 32], ⟨234, true, (58539/500000)⟩⟩, ⟨.polynomial 2, [6, 53, 5, 54, 41], ⟨138, true, (49861/200000)⟩⟩, ⟨.polynomial 3, [9, 47, 71, 64, 40], ⟨247, true, (66721/500000)⟩⟩, ⟨.polynomial 4, [9, 50, 23, 55, 33], ⟨48, true, (33369/250000)⟩⟩, ⟨.polynomial 6, [3, 29, 65, 56, 33], ⟨248, true, (48951/500000)⟩⟩, ⟨.polynomial 7, [67, 52, 0, 54, 40], ⟨148, true, (131153/1000000)⟩⟩, ⟨.polynomial 8, [1, 52, 67, 53, 41], ⟨489, true, (124893/1000000)⟩⟩, ⟨.polynomial 14, [7, 65, 25, 67, 52, 66, 42], ⟨167, true, (137781/1000000)⟩⟩]
def state16 : List Endpoint := [⟨167, true, (137781/1000000)⟩, ⟨489, true, (124893/1000000)⟩, ⟨148, true, (131153/1000000)⟩, ⟨248, true, (48951/500000)⟩, ⟨48, true, (33369/250000)⟩, ⟨247, true, (66721/500000)⟩, ⟨138, true, (49861/200000)⟩, ⟨234, true, (58539/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 16, [25, 79, 74, 69, 4, 62, 39], ⟨46, true, (7123/62500)⟩⟩, ⟨.polynomial 33, [32, 73, 33, 18, 70, 60, 43], ⟨369, true, (21201/200000)⟩⟩, ⟨.polynomial 18, [85, 55, 68, 13, 82, 59, 44], ⟨57, true, (59359/500000)⟩⟩, ⟨.polynomial 19, [84, 2, 19], ⟨24, true, (335833/1000000)⟩⟩, ⟨.polynomial 34, [82, 3, 21], ⟨34, true, (96467/250000)⟩⟩, ⟨.polynomial 20, [82, 2, 61], ⟨45, true, (152359/500000)⟩⟩, ⟨.polynomial 24, [59, 32, 6], ⟨146, true, (330701/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [43, 71, 82, 88, 19, 78, 30], ⟨368, true, (6977/50000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (6977/50000)⟩, ⟨146, true, (330701/1000000)⟩, ⟨45, true, (152359/500000)⟩, ⟨34, true, (96467/250000)⟩, ⟨24, true, (335833/1000000)⟩, ⟨57, true, (59359/500000)⟩, ⟨369, true, (21201/200000)⟩, ⟨46, true, (7123/62500)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 71, 82, 89, 85, 13, 60], ⟨467, true, (99929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [56, 68, 30, 87, 13, 69, 11], ⟨468, true, (52389/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [56, 63, 28, 87, 6, 80], ⟨247, true, (8341/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [57, 64, 29, 88, 6, 72], ⟨347, true, (119511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [58, 65, 30, 89, 24, 72, 18], ⟨378, true, (143283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [58, 72, 78, 85, 22, 71, 33], ⟨679, true, (136677/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [58, 12, 76, 86, 96, 27, 90], ⟨16, true, (129533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [57, 8, 80, 31, 25, 69, 65], ⟨569, true, (102851/500000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (102851/500000)⟩, ⟨16, true, (129533/1000000)⟩, ⟨679, true, (136677/1000000)⟩, ⟨378, true, (143283/1000000)⟩, ⟨347, true, (119511/1000000)⟩, ⟨247, true, (8341/62500)⟩, ⟨468, true, (52389/500000)⟩, ⟨467, true, (99929/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 67, 25, 5, 98, 27, 92], ⟨17, true, (41059/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [52, 17, 81, 82, 24, 78, 5], ⟨346, true, (17901/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [42, 4, 80, 82, 7, 87], ⟨246, true, (128867/1000000)⟩⟩, ⟨.polynomial 26, [97, 18, 1], ⟨34, true, (192989/500000)⟩⟩, ⟨.polynomial 27, [98, 5, 79], ⟨13, true, (315533/1000000)⟩⟩, ⟨.polynomial 28, [99, 95, 13], ⟨38, true, (16277/50000)⟩⟩, ⟨.polynomial 29, [99, 5, 75], ⟨14, true, (78259/200000)⟩⟩, ⟨.polynomial 30, [90, 85, 7], ⟨259, true, (195851/500000)⟩⟩]
def state19 : List Endpoint := [⟨259, true, (195851/500000)⟩, ⟨14, true, (78259/200000)⟩, ⟨38, true, (16277/50000)⟩, ⟨13, true, (315533/1000000)⟩, ⟨34, true, (192989/500000)⟩, ⟨246, true, (128867/1000000)⟩, ⟨346, true, (17901/100000)⟩, ⟨17, true, (41059/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨259, true, (195851/500000)⟩, ⟨14, true, (78259/200000)⟩, ⟨38, true, (16277/50000)⟩, ⟨13, true, (315533/1000000)⟩, ⟨34, true, (192989/500000)⟩, ⟨246, true, (128867/1000000)⟩, ⟨346, true, (17901/100000)⟩, ⟨17, true, (41059/200000)⟩, ⟨16, true, (129533/1000000)⟩, ⟨679, true, (136677/1000000)⟩, ⟨378, true, (143283/1000000)⟩, ⟨247, true, (8341/62500)⟩, ⟨468, true, (52389/500000)⟩, ⟨467, true, (99929/1000000)⟩, ⟨45, true, (152359/500000)⟩, ⟨167, true, (137781/1000000)⟩, ⟨489, true, (124893/1000000)⟩, ⟨248, true, (48951/500000)⟩, ⟨179, true, (95801/1000000)⟩, ⟨279, false, (597151/1000000)⟩, ⟨149, true, (100771/1000000)⟩, ⟨129, true, (51497/500000)⟩, ⟨127, false, (633259/1000000)⟩, ⟨27, false, (70281/125000)⟩, ⟨349, false, (5053748477/6250000000)⟩, ⟨345, false, (1501693521/3125000000)⟩, ⟨289, false, (8783672503/11000000000)⟩, ⟨128, false, (862960617397/1100000000000)⟩, ⟨249, false, (1059452503/1250000000)⟩, ⟨124, false, (87107722547/100000000000)⟩, ⟨245, false, (58967743521/100000000000)⟩, ⟨239, false, (113227/200000)⟩, ⟨123, false, (49458572643/100000000000)⟩, ⟨14, false, (358823/500000)⟩, ⟨13, false, (1940155961/3125000000)⟩, ⟨34, false, (5101506073/6250000000)⟩, ⟨28, false, (5970201053853/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13070573991/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3352232971/6250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20959320393/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (2684264987/20000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8292737133/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 18, 24, 25, 27, 44, 48, 55, 56, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [51, 49, 9], ⟨279, true, (322677/1000000)⟩⟩, ⟨.polynomial 32, [41, 14, 16], ⟨146, true, (33071/100000)⟩⟩, ⟨.polynomial 0, [62, 19, 60, 59, 29], ⟨234, true, (117087/1000000)⟩⟩, ⟨.polynomial 2, [6, 50, 5, 51, 38], ⟨138, true, (49973/200000)⟩⟩, ⟨.polynomial 4, [8, 46, 18, 51, 29], ⟨48, true, (133671/1000000)⟩⟩, ⟨.polynomial 6, [2, 21, 61, 52, 29], ⟨248, true, (6119/62500)⟩⟩, ⟨.polynomial 7, [63, 48, 0, 50, 36], ⟨148, true, (65577/500000)⟩⟩, ⟨.polynomial 14, [5, 60, 20, 62, 47, 61, 37], ⟨167, true, (137861/1000000)⟩⟩]
def state20 : List Endpoint := [⟨167, true, (137861/1000000)⟩, ⟨148, true, (65577/500000)⟩, ⟨248, true, (6119/62500)⟩, ⟨48, true, (133671/1000000)⟩, ⟨138, true, (49973/200000)⟩, ⟨234, true, (117087/1000000)⟩, ⟨146, true, (33071/100000)⟩, ⟨279, true, (322677/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 16, [20, 74, 69, 64, 3, 57, 34], ⟨46, true, (57003/500000)⟩⟩, ⟨.polynomial 33, [29, 68, 30, 15, 65, 55, 38], ⟨369, true, (53009/500000)⟩⟩, ⟨.polynomial 18, [80, 50, 63, 11, 77, 54, 39], ⟨57, true, (23811/200000)⟩⟩, ⟨.polynomial 19, [79, 2, 16], ⟨24, true, (335873/1000000)⟩⟩, ⟨.polynomial 34, [77, 3, 18], ⟨34, true, (12063/31250)⟩⟩, ⟨.polynomial 20, [77, 2, 56], ⟨45, true, (61011/200000)⟩⟩, ⟨.polynomial 24, [54, 27, 6], ⟨146, true, (33079/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [38, 66, 77, 83, 17, 73, 25], ⟨368, true, (139781/1000000)⟩⟩]
def state21 : List Endpoint := [⟨368, true, (139781/1000000)⟩, ⟨146, true, (33079/100000)⟩, ⟨45, true, (61011/200000)⟩, ⟨34, true, (12063/31250)⟩, ⟨24, true, (335873/1000000)⟩, ⟨57, true, (23811/200000)⟩, ⟨369, true, (53009/500000)⟩, ⟨46, true, (57003/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [52, 66, 77, 84, 80, 27, 55], ⟨467, true, (24983/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [51, 63, 25, 82, 12, 64, 10], ⟨468, true, (104807/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [51, 58, 25, 82, 6, 75], ⟨247, true, (133461/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [52, 59, 26, 83, 6, 67], ⟨347, true, (11953/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [53, 60, 27, 84, 22, 67, 16], ⟨378, true, (143463/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 67, 73, 80, 20, 66, 39], ⟨679, true, (68357/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [53, 12, 71, 81, 91, 25, 85], ⟨16, true, (25911/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 8, 75, 28, 23, 64, 60], ⟨569, true, (206431/1000000)⟩⟩]
def state22 : List Endpoint := [⟨569, true, (206431/1000000)⟩, ⟨16, true, (25911/200000)⟩, ⟨679, true, (68357/500000)⟩, ⟨378, true, (143463/1000000)⟩, ⟨347, true, (11953/100000)⟩, ⟨247, true, (133461/1000000)⟩, ⟨468, true, (104807/1000000)⟩, ⟨467, true, (24983/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 62, 23, 5, 93, 25, 87], ⟨17, true, (51641/250000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [47, 17, 76, 77, 22, 73, 5], ⟨346, true, (179019/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [45, 4, 75, 77, 7, 82], ⟨246, true, (32217/250000)⟩⟩, ⟨.polynomial 26, [92, 18, 1], ⟨34, true, (15441/40000)⟩⟩, ⟨.polynomial 27, [93, 5, 74], ⟨13, true, (63111/200000)⟩⟩, ⟨.polynomial 28, [94, 90, 13], ⟨38, true, (325781/1000000)⟩⟩, ⟨.polynomial 29, [94, 5, 70], ⟨14, true, (98141/250000)⟩⟩, ⟨.polynomial 30, [85, 80, 7], ⟨259, true, (392431/1000000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (392431/1000000)⟩, ⟨14, true, (98141/250000)⟩, ⟨38, true, (325781/1000000)⟩, ⟨13, true, (63111/200000)⟩, ⟨34, true, (15441/40000)⟩, ⟨246, true, (32217/250000)⟩, ⟨346, true, (179019/1000000)⟩, ⟨17, true, (51641/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨259, true, (392431/1000000)⟩, ⟨14, true, (98141/250000)⟩, ⟨38, true, (325781/1000000)⟩, ⟨13, true, (63111/200000)⟩, ⟨34, true, (15441/40000)⟩, ⟨246, true, (32217/250000)⟩, ⟨346, true, (179019/1000000)⟩, ⟨17, true, (51641/250000)⟩, ⟨16, true, (25911/200000)⟩, ⟨679, true, (68357/500000)⟩, ⟨378, true, (143463/1000000)⟩, ⟨247, true, (133461/1000000)⟩, ⟨468, true, (104807/1000000)⟩, ⟨467, true, (24983/250000)⟩, ⟨45, true, (61011/200000)⟩, ⟨167, true, (137861/1000000)⟩, ⟨148, true, (65577/500000)⟩, ⟨248, true, (6119/62500)⟩, ⟨179, true, (95801/1000000)⟩, ⟨149, true, (100771/1000000)⟩, ⟨129, true, (51497/500000)⟩, ⟨127, false, (633259/1000000)⟩, ⟨27, false, (70281/125000)⟩, ⟨345, false, (1501693521/3125000000)⟩, ⟨289, false, (8783672503/11000000000)⟩, ⟨128, false, (862960617397/1100000000000)⟩, ⟨249, false, (1059452503/1250000000)⟩, ⟨124, false, (87107722547/100000000000)⟩, ⟨245, false, (58967743521/100000000000)⟩, ⟨239, false, (113227/200000)⟩, ⟨123, false, (49458572643/100000000000)⟩, ⟨14, false, (358823/500000)⟩, ⟨13, false, (1940155961/3125000000)⟩, ⟨34, false, (5101506073/6250000000)⟩, ⟨28, false, (5970201053853/11000000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (13070573991/100000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3352232971/6250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20959320393/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (2684264987/20000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (8292737133/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 18, 24, 25, 26, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 31, [49, 47, 9], ⟨279, true, (161357/500000)⟩⟩, ⟨.polynomial 32, [39, 14, 16], ⟨146, true, (330793/1000000)⟩⟩, ⟨.polynomial 0, [60, 19, 58, 57, 27], ⟨234, true, (3659/31250)⟩⟩, ⟨.polynomial 2, [6, 48, 5, 49, 36], ⟨138, true, (125013/500000)⟩⟩, ⟨.polynomial 4, [8, 44, 18, 49, 27], ⟨48, true, (26749/200000)⟩⟩, ⟨.polynomial 14, [3, 56, 18, 58, 43, 57, 33], ⟨167, true, (34469/250000)⟩⟩, ⟨.polynomial 16, [18, 70, 65, 60, 1, 53, 30], ⟨46, true, (5701/50000)⟩⟩, ⟨.polynomial 33, [26, 64, 27, 13, 61, 51, 34], ⟨369, true, (106019/1000000)⟩⟩]
def state24 : List Endpoint := [⟨369, true, (106019/1000000)⟩, ⟨46, true, (5701/50000)⟩, ⟨167, true, (34469/250000)⟩, ⟨48, true, (26749/200000)⟩, ⟨138, true, (125013/500000)⟩, ⟨234, true, (3659/31250)⟩, ⟨146, true, (330793/1000000)⟩, ⟨279, true, (161357/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 18, [76, 46, 59, 9, 73, 50, 35], ⟨57, true, (11919/100000)⟩⟩, ⟨.polynomial 19, [75, 2, 14], ⟨24, true, (20993/62500)⟩⟩, ⟨.polynomial 34, [73, 3, 16], ⟨34, true, (386039/1000000)⟩⟩, ⟨.polynomial 20, [73, 2, 52], ⟨45, true, (30519/100000)⟩⟩, ⟨.polynomial 24, [50, 25, 6], ⟨146, true, (41351/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [35, 62, 73, 79, 15, 69, 23], ⟨368, true, (2797/20000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 62, 73, 80, 76, 25, 51], ⟨467, true, (99933/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [47, 59, 23, 78, 10, 60, 31], ⟨468, true, (52409/500000)⟩⟩]
def state25 : List Endpoint := [⟨468, true, (52409/500000)⟩, ⟨467, true, (99933/1000000)⟩, ⟨368, true, (2797/20000)⟩, ⟨146, true, (41351/125000)⟩, ⟨45, true, (30519/100000)⟩, ⟨34, true, (386039/1000000)⟩, ⟨24, true, (20993/62500)⟩, ⟨57, true, (11919/100000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [47, 54, 23, 78, 6, 71], ⟨247, true, (133463/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [48, 55, 24, 79, 6, 63], ⟨347, true, (119533/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [49, 56, 25, 80, 20, 63, 14], ⟨378, true, (28703/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [49, 63, 69, 76, 18, 62, 37], ⟨679, true, (136721/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [49, 12, 67, 77, 87, 23, 81], ⟨16, true, (129559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [48, 8, 71, 26, 21, 60, 56], ⟨569, true, (103357/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [48, 58, 21, 5, 89, 23, 83], ⟨17, true, (10353/50000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [44, 17, 72, 73, 20, 69, 5], ⟨346, true, (8951/50000)⟩⟩]
def state26 : List Endpoint := [⟨346, true, (8951/50000)⟩, ⟨17, true, (10353/50000)⟩, ⟨569, true, (103357/500000)⟩, ⟨16, true, (129559/1000000)⟩, ⟨679, true, (136721/1000000)⟩, ⟨378, true, (28703/200000)⟩, ⟨347, true, (119533/1000000)⟩, ⟨247, true, (133463/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨346, true, (8951/50000)⟩, ⟨17, true, (10353/50000)⟩, ⟨569, true, (103357/500000)⟩, ⟨16, true, (129559/1000000)⟩, ⟨679, true, (136721/1000000)⟩, ⟨378, true, (28703/200000)⟩, ⟨468, true, (52409/500000)⟩, ⟨467, true, (99933/1000000)⟩, ⟨368, true, (2797/20000)⟩, ⟨45, true, (30519/100000)⟩, ⟨46, true, (5701/50000)⟩, ⟨167, true, (34469/250000)⟩, ⟨246, true, (32217/250000)⟩, ⟨179, true, (95801/1000000)⟩, ⟨149, true, (100771/1000000)⟩, ⟨129, true, (51497/500000)⟩, ⟨27, false, (70281/125000)⟩, ⟨345, false, (1501693521/3125000000)⟩, ⟨289, false, (8783672503/11000000000)⟩, ⟨249, false, (1059452503/1250000000)⟩, ⟨124, false, (87107722547/100000000000)⟩, ⟨245, false, (58967743521/100000000000)⟩, ⟨239, false, (113227/200000)⟩, ⟨123, false, (49458572643/100000000000)⟩, ⟨14, false, (358823/500000)⟩, ⟨34, false, (5101506073/6250000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3352232971/6250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (20959320393/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨29, true, (2684264987/20000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 8, 9, 10, 12, 17, 18, 29, 42, 43, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 93] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 26, [51, 10, 0], ⟨34, true, (9651/25000)⟩⟩, ⟨.polynomial 27, [52, 4, 34], ⟨13, true, (315559/1000000)⟩⟩, ⟨.polynomial 28, [53, 49, 10], ⟨38, true, (6517/20000)⟩⟩, ⟨.polynomial 29, [53, 4, 32], ⟨14, true, (19653/50000)⟩⟩, ⟨.polynomial 30, [44, 40, 6], ⟨259, true, (196357/500000)⟩⟩, ⟨.polynomial 31, [42, 41, 9], ⟨279, true, (322721/1000000)⟩⟩, ⟨.polynomial 32, [35, 13, 17], ⟨146, true, (330809/1000000)⟩⟩, ⟨.polynomial 2, [5, 41, 4, 42, 32], ⟨138, true, (250071/1000000)⟩⟩]
def state27 : List Endpoint := [⟨138, true, (250071/1000000)⟩, ⟨146, true, (330809/1000000)⟩, ⟨279, true, (322721/1000000)⟩, ⟨259, true, (196357/500000)⟩, ⟨14, true, (19653/50000)⟩, ⟨38, true, (6517/20000)⟩, ⟨13, true, (315559/1000000)⟩, ⟨34, true, (9651/25000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 4, [7, 39, 17, 42, 25], ⟨48, true, (66887/500000)⟩⟩, ⟨.polynomial 14, [2, 48, 16, 50, 38, 49, 30], ⟨167, true, (3447/25000)⟩⟩, ⟨.polynomial 16, [16, 62, 57, 52, 1, 46, 28], ⟨46, true, (4561/40000)⟩⟩, ⟨.polynomial 33, [25, 56, 26, 11, 53, 44, 31], ⟨369, true, (5301/50000)⟩⟩, ⟨.polynomial 19, [65, 1, 24], ⟨24, true, (335893/1000000)⟩⟩, ⟨.polynomial 36, [58, 49, 1], ⟨239, true, (14601/50000)⟩⟩, ⟨.polynomial 24, [43, 21, 4], ⟨146, true, (330813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [31, 52, 63, 68, 12, 59, 20], ⟨368, true, (13987/100000)⟩⟩]
def state28 : List Endpoint := [⟨368, true, (13987/100000)⟩, ⟨146, true, (330813/1000000)⟩, ⟨239, true, (14601/50000)⟩, ⟨24, true, (335893/1000000)⟩, ⟨369, true, (5301/50000)⟩, ⟨46, true, (4561/40000)⟩, ⟨167, true, (3447/25000)⟩, ⟨48, true, (66887/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [40, 45, 17, 66, 3, 59], ⟨247, true, (16683/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [41, 46, 18, 67, 14, 51, 9], ⟨378, true, (14353/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [41, 51, 56, 63, 12, 50, 31], ⟨679, true, (68361/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 7, 55, 64, 73, 17, 68], ⟨16, true, (3239/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [40, 5, 58, 32, 15, 50, 46], ⟨569, true, (206823/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 48, 15, 4, 75, 17, 70], ⟨17, true, (51813/250000)⟩⟩, ⟨.polynomial 27, [73, 2, 55], ⟨13, true, (7889/25000)⟩⟩, ⟨.polynomial 28, [74, 70, 7], ⟨38, true, (32587/100000)⟩⟩]
def state29 : List Endpoint := [⟨38, true, (32587/100000)⟩, ⟨13, true, (7889/25000)⟩, ⟨17, true, (51813/250000)⟩, ⟨569, true, (206823/1000000)⟩, ⟨16, true, (3239/25000)⟩, ⟨679, true, (68361/500000)⟩, ⟨378, true, (14353/100000)⟩, ⟨247, true, (16683/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨38, true, (32587/100000)⟩, ⟨13, true, (7889/25000)⟩, ⟨17, true, (51813/250000)⟩, ⟨569, true, (206823/1000000)⟩, ⟨679, true, (68361/500000)⟩, ⟨378, true, (14353/100000)⟩, ⟨247, true, (16683/125000)⟩, ⟨146, true, (330813/1000000)⟩, ⟨239, true, (14601/50000)⟩, ⟨246, true, (32217/250000)⟩, ⟨27, false, (70281/125000)⟩, ⟨249, false, (1059452503/1250000000)⟩, ⟨124, false, (87107722547/100000000000)⟩, ⟨14, false, (358823/500000)⟩, ⟨34, false, (5101506073/6250000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (3352232971/6250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 5, 6, 7, 9, 10, 36, 40, 43, 44, 48, 49, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 64, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 29, [34, 2, 18], ⟨14, true, (98313/250000)⟩⟩, ⟨.polynomial 30, [27, 24, 4], ⟨259, true, (392823/1000000)⟩⟩, ⟨.polynomial 31, [26, 25, 6], ⟨279, true, (161361/500000)⟩⟩, ⟨.polynomial 2, [4, 24, 3, 25, 17], ⟨138, true, (50017/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [14, 28, 36, 40, 4, 32, 9], ⟨368, true, (34969/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [18, 23, 7, 39, 5, 26, 1], ⟨378, true, (71767/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [18, 13, 31, 15, 4, 25, 21], ⟨569, true, (41373/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [18, 23, 4, 13, 44, 6, 40], ⟨17, true, (8293/40000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (8293/40000)⟩, ⟨569, true, (41373/200000)⟩, ⟨378, true, (71767/500000)⟩, ⟨368, true, (34969/250000)⟩, ⟨138, true, (50017/200000)⟩, ⟨279, true, (161361/500000)⟩, ⟨259, true, (392823/1000000)⟩, ⟨14, true, (98313/250000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 28, [43, 39, 3], ⟨38, true, (81469/250000)⟩⟩, ⟨.polynomial 29, [43, 1, 27], ⟨14, true, (15733/40000)⟩⟩, ⟨.polynomial 30, [36, 33, 3], ⟨259, true, (78573/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [21, 35, 43, 47, 2, 39, 5], ⟨368, true, (69939/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [24, 19, 37, 21, 1, 31, 27], ⟨569, true, (206881/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [24, 29, 10, 19, 50, 3, 46], ⟨17, true, (207353/1000000)⟩⟩, ⟨.polynomial 28, [49, 45, 2], ⟨38, true, (162939/500000)⟩⟩, ⟨.polynomial 29, [49, 1, 33], ⟨14, true, (393353/1000000)⟩⟩]
def state31 : List Endpoint := [⟨14, true, (393353/1000000)⟩, ⟨38, true, (162939/500000)⟩, ⟨17, true, (207353/1000000)⟩, ⟨569, true, (206881/1000000)⟩, ⟨368, true, (69939/500000)⟩, ⟨259, true, (78573/200000)⟩, ⟨14, true, (15733/40000)⟩, ⟨38, true, (81469/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨14, true, (393353/1000000)⟩, ⟨38, true, (162939/500000)⟩, ⟨569, true, (206881/1000000)⟩, ⟨239, true, (14601/50000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 3, 24, 31, 33, 34, 36, 37, 39, 42, 43, 45, 46, 47, 49, 50, 51, 54] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 30, [10, 9, 2], ⟨259, true, (392881/1000000)⟩⟩]
def state32 : List Endpoint := [⟨259, true, (392881/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-162939/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-393353/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-14601/50000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-392881/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor22 : Polynomial := [(-1,[6]), (1,[1])]
def factor23 : Polynomial := [(1,[4]),(-1,[3])]
def factor24 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor26 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (162939/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((162939/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (393353/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((393353/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨239, true, (14601/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((14601/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨259, true, (392881/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((392881/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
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
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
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

def terminalBox : Box := [((35889/200000),(59673/125000)), ((340417/1000000),(265887/500000)), ((325247/500000),(848339/1000000)), ((70499/125000),(848339/1000000)), ((277643/500000),(848339/1000000)), ((150319/250000),(2718/3125)), ((340417/1000000),(265887/500000)), ((35889/200000),(422151/1000000)), ((543473/1000000),(848339/1000000)), ((472199/1000000),(767721/1000000)), ((428819/500000),1), ((119493/500000),(31657/55000)), ((134721/1000000),(12073/40000)), ((383689/500000),1)]

def box0 : Box := [((164271/1000000),(96053/200000)), ((59797/200000),(545759/1000000)), ((309173/500000),(5407/6250)), ((530659/1000000),(5407/6250)), ((101759/200000),(5407/6250)), ((286453/500000),(436809/500000)), ((59797/200000),(549267/1000000)), ((162547/1000000),(90079/200000)), ((502041/1000000),(220/251)), ((415509/1000000),(194593/250000)), ((97477/125000),1), ((50471/250000),(31657/55000)), ((65553/500000),(62441/200000)), ((733727/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(164271/1000000)⟩, ⟨1,11,true,(50471/250000)⟩, ⟨2,0,false,(96053/200000)⟩, ⟨3,12,true,(65553/500000)⟩, ⟨4,2,true,(118201/200000)⟩, ⟨5,1,false,(545759/1000000)⟩, ⟨5,2,true,(309173/500000)⟩, ⟨6,12,false,(62441/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((164271/1000000),(96053/200000)), ((59797/200000),(545759/1000000)), ((309173/500000),(859779/1000000)), ((530659/1000000),(5407/6250)), ((516261/1000000),(5407/6250)), ((286453/500000),(8733/10000)), ((59797/200000),(549267/1000000)), ((41459/250000),(90079/200000)), ((502041/1000000),(859779/1000000)), ((415509/1000000),(194593/250000)), ((203727/250000),1), ((50471/250000),(31657/55000)), ((65553/500000),(62441/200000)), ((74513/100000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(7381/10000)⟩, ⟨7,4,true,(516261/1000000)⟩, ⟨8,2,false,(859779/1000000)⟩, ⟨8,10,true,(203727/250000)⟩, ⟨9,5,false,(8733/10000)⟩, ⟨9,13,true,(74513/100000)⟩, ⟨10,7,true,(41459/250000)⟩, ⟨11,8,false,(859779/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((41459/250000),(96053/200000)), ((59797/200000),(545759/1000000)), ((309173/500000),(859779/1000000)), ((530659/1000000),(5407/6250)), ((516261/1000000),(859779/1000000)), ((286453/500000),(872371/1000000)), ((159091/500000),(549267/1000000)), ((83747/500000),(21981/50000)), ((502041/1000000),(859779/1000000)), ((110303/250000),(388097/500000)), ((203727/250000),1), ((50471/250000),(31657/55000)), ((65553/500000),(62441/200000)), ((74513/100000),1)]
def cutGroup2 : List Cut := [⟨12,9,false,(388097/500000)⟩, ⟨13,7,true,(83747/500000)⟩, ⟨14,7,false,(21981/50000)⟩, ⟨15,6,true,(159091/500000)⟩, ⟨16,9,true,(110303/250000)⟩, ⟨17,4,false,(859779/1000000)⟩, ⟨18,0,true,(41459/250000)⟩, ⟨19,5,false,(872371/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((41459/250000),(96053/200000)), ((159091/500000),(545759/1000000)), ((309173/500000),(859779/1000000)), ((341/625),(859779/1000000)), ((530659/1000000),(859779/1000000)), ((291799/500000),(872371/1000000)), ((159091/500000),(545759/1000000)), ((83747/500000),(21981/50000)), ((260619/500000),(859779/1000000)), ((110303/250000),(388097/500000)), ((203727/250000),1), ((50471/250000),(31657/55000)), ((32907/250000),(62441/200000)), ((74513/100000),1)]
def cutGroup3 : List Cut := [⟨20,12,true,(32907/250000)⟩, ⟨21,8,true,(260619/500000)⟩, ⟨22,1,true,(159091/500000)⟩, ⟨22,6,false,(545759/1000000)⟩, ⟨23,3,false,(859779/1000000)⟩, ⟨23,4,true,(530659/1000000)⟩, ⟨24,3,true,(341/625)⟩, ⟨25,5,true,(291799/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((85857/500000),(239509/500000)), ((159091/500000),(539961/1000000)), ((319/500),(859779/1000000)), ((341/625),(859779/1000000)), ((530659/1000000),(859779/1000000)), ((291799/500000),(872371/1000000)), ((159091/500000),(545759/1000000)), ((83747/500000),(21981/50000)), ((260619/500000),(859779/1000000)), ((110303/250000),(388097/500000)), ((203727/250000),1), ((230587/1000000),(31657/55000)), ((33183/250000),(152007/500000)), ((373743/500000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(85857/500000)⟩, ⟨1,11,true,(230587/1000000)⟩, ⟨2,0,false,(239509/500000)⟩, ⟨3,12,true,(33183/250000)⟩, ⟨5,1,false,(539961/1000000)⟩, ⟨5,2,true,(319/500)⟩, ⟨6,12,false,(152007/500000)⟩, ⟨6,13,true,(373743/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((85857/500000),(239509/500000)), ((159091/500000),(539961/1000000)), ((319/500),(26631/31250)), ((341/625),(859779/1000000)), ((530659/1000000),(859779/1000000)), ((291799/500000),(436043/500000)), ((159091/500000),(545759/1000000)), ((87077/500000),(218673/500000)), ((260619/500000),(26631/31250)), ((110303/250000),(12073/15625)), ((843253/1000000),1), ((230587/1000000),(31657/55000)), ((33183/250000),(152007/500000)), ((756049/1000000),1)]
def cutGroup5 : List Cut := [⟨8,2,false,(26631/31250)⟩, ⟨8,10,true,(843253/1000000)⟩, ⟨9,5,false,(436043/500000)⟩, ⟨9,13,true,(756049/1000000)⟩, ⟨10,7,true,(87077/500000)⟩, ⟨26,7,false,(218673/500000)⟩, ⟨11,8,false,(26631/31250)⟩, ⟨12,9,false,(12073/15625)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((87077/500000),(239509/500000)), ((82519/250000),(539961/1000000)), ((319/500),(26631/31250)), ((341/625),(859779/1000000)), ((530659/1000000),(26631/31250)), ((291799/500000),(870737/1000000)), ((82519/250000),(545759/1000000)), ((87077/500000),(218673/500000)), ((133283/250000),(26631/31250)), ((459597/1000000),(12073/15625)), ((843253/1000000),1), ((230587/1000000),(31657/55000)), ((33377/250000),(152007/500000)), ((756049/1000000),1)]
def cutGroup6 : List Cut := [⟨15,6,true,(82519/250000)⟩, ⟨16,9,true,(459597/1000000)⟩, ⟨17,4,false,(26631/31250)⟩, ⟨18,0,true,(87077/500000)⟩, ⟨19,5,false,(870737/1000000)⟩, ⟨20,12,true,(33377/250000)⟩, ⟨21,8,true,(133283/250000)⟩, ⟨22,1,true,(82519/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((178121/1000000),(59673/125000)), ((82519/250000),(539961/1000000)), ((319/500),(26631/31250)), ((277643/500000),(26631/31250)), ((341/625),(26631/31250)), ((59433/100000),(870737/1000000)), ((82519/250000),(539961/1000000)), ((87077/500000),(218673/500000)), ((133283/250000),(26631/31250)), ((459597/1000000),(12073/15625)), ((843253/1000000),1), ((119493/500000),(31657/55000)), ((33377/250000),(152007/500000)), ((756049/1000000),1)]
def cutGroup7 : List Cut := [⟨22,6,false,(539961/1000000)⟩, ⟨23,3,false,(26631/31250)⟩, ⟨23,4,true,(341/625)⟩, ⟨24,3,true,(277643/500000)⟩, ⟨25,5,true,(59433/100000)⟩, ⟨0,0,true,(178121/1000000)⟩, ⟨1,11,true,(119493/500000)⟩, ⟨2,0,false,(59673/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((178121/1000000),(59673/125000)), ((82519/250000),(265887/500000)), ((325247/500000),(848339/1000000)), ((277643/500000),(26631/31250)), ((341/625),(26631/31250)), ((59433/100000),(870459/1000000)), ((82519/250000),(539961/1000000)), ((87077/500000),(218673/500000)), ((133283/250000),(26631/31250)), ((459597/1000000),(12073/15625)), ((428819/500000),1), ((119493/500000),(31657/55000)), ((134273/1000000),(12073/40000)), ((2371/3125),1)]
def cutGroup8 : List Cut := [⟨3,12,true,(134273/1000000)⟩, ⟨5,1,false,(265887/500000)⟩, ⟨5,2,true,(325247/500000)⟩, ⟨6,12,false,(12073/40000)⟩, ⟨6,13,true,(2371/3125)⟩, ⟨8,2,false,(848339/1000000)⟩, ⟨8,10,true,(428819/500000)⟩, ⟨9,5,false,(870459/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((178121/1000000),(59673/125000)), ((82519/250000),(265887/500000)), ((325247/500000),(848339/1000000)), ((277643/500000),(26631/31250)), ((341/625),(848339/1000000)), ((59433/100000),(870459/1000000)), ((340417/1000000),(539961/1000000)), ((35889/200000),(422151/1000000)), ((133283/250000),(848339/1000000)), ((472199/1000000),(767721/1000000)), ((428819/500000),1), ((119493/500000),(31657/55000)), ((134273/1000000),(12073/40000)), ((383689/500000),1)]
def cutGroup9 : List Cut := [⟨9,13,true,(383689/500000)⟩, ⟨10,7,true,(35889/200000)⟩, ⟨26,7,false,(422151/1000000)⟩, ⟨11,8,false,(848339/1000000)⟩, ⟨12,9,false,(767721/1000000)⟩, ⟨15,6,true,(340417/1000000)⟩, ⟨16,9,true,(472199/1000000)⟩, ⟨17,4,false,(848339/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((35889/200000),(59673/125000)), ((340417/1000000),(265887/500000)), ((325247/500000),(848339/1000000)), ((277643/500000),(848339/1000000)), ((277643/500000),(848339/1000000)), ((59433/100000),(2718/3125)), ((340417/1000000),(265887/500000)), ((35889/200000),(422151/1000000)), ((543473/1000000),(848339/1000000)), ((472199/1000000),(767721/1000000)), ((428819/500000),1), ((119493/500000),(31657/55000)), ((134721/1000000),(12073/40000)), ((383689/500000),1)]
def cutGroup10 : List Cut := [⟨18,0,true,(35889/200000)⟩, ⟨19,5,false,(2718/3125)⟩, ⟨20,12,true,(134721/1000000)⟩, ⟨21,8,true,(543473/1000000)⟩, ⟨22,1,true,(340417/1000000)⟩, ⟨22,6,false,(265887/500000)⟩, ⟨23,3,false,(848339/1000000)⟩, ⟨23,4,true,(277643/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨24,3,true,(70499/125000)⟩, ⟨25,5,true,(150319/250000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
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
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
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
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  exact coordinate_bounds p hbox hs hstate32


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRpppmp
