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

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    signed_clause hs C17.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C17.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C18.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C18.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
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

def steps3 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [29, 14, 59, 72, 84, 82, 76], ⟨16, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [28, 50, 63, 23, 9, 51, 44], ⟨569, true, (158599/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [28, 47, 60, 4, 86, 12, 78], ⟨17, true, (158513/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [28, 1, 62, 68, 12, 70], ⟨246, true, (123529/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [29, 2, 63, 69, 31, 57, 20], ⟨146, false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,9, true⟩, [30, 3, 64, 70, 31, 55], ⟨469, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 48, 11, 54, 75, 2], ⟨247, true, (12499/100000)⟩⟩, ⟨.polynomial 17, [68, 12], ⟨124, true, (17431/25000)⟩⟩]
def state3 : List Endpoint := [⟨124, true, (17431/25000)⟩, ⟨247, true, (12499/100000)⟩, ⟨469, false, (1297/2000)⟩, ⟨146, false, (79083/125000)⟩, ⟨246, true, (123529/1000000)⟩, ⟨17, true, (158513/1000000)⟩, ⟨569, true, (158599/1000000)⟩, ⟨16, true, (28993/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨124, true, (17431/25000)⟩, ⟨247, true, (12499/100000)⟩, ⟨469, false, (1297/2000)⟩, ⟨146, false, (79083/125000)⟩, ⟨17, true, (158513/1000000)⟩, ⟨569, true, (158599/1000000)⟩, ⟨16, true, (28993/250000)⟩, ⟨378, true, (3929/31250)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨156, true, (162341/1000000)⟩, ⟨467, true, (9739/100000)⟩, ⟨368, true, (62697/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 24, 32, 33, 34, 35, 36, 39, 41, 44, 45, 47, 48, 50, 51, 53, 54, 56, 58, 59, 60, 61, 62, 64, 65, 67, 68, 69, 70, 72, 73, 76, 79, 80, 81, 82, 83, 84, 86, 89, 91, 92, 95] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 18, [39, 11], ⟨249, true, (17431/25000)⟩⟩, ⟨.polynomial 19, [52, 7, 35], ⟨13, true, (75493/250000)⟩⟩, ⟨.polynomial 20, [53, 49, 14], ⟨38, true, (155697/500000)⟩⟩, ⟨.polynomial 21, [53, 7, 32], ⟨14, true, (344513/1000000)⟩⟩, ⟨.polynomial 22, [5, 45, 36], ⟨245, true, (31099/100000)⟩⟩, ⟨.polynomial 23, [47, 45, 15], ⟨125, true, (348341/1000000)⟩⟩, ⟨.polynomial 24, [48, 43, 11], ⟨259, true, (344599/1000000)⟩⟩, ⟨.polynomial 25, [36, 18, 32], ⟨146, true, (28339/100000)⟩⟩]
def state4 : List Endpoint := [⟨146, true, (28339/100000)⟩, ⟨259, true, (344599/1000000)⟩, ⟨125, true, (348341/1000000)⟩, ⟨245, true, (31099/100000)⟩, ⟨14, true, (344513/1000000)⟩, ⟨38, true, (155697/500000)⟩, ⟨13, true, (75493/250000)⟩, ⟨249, true, (17431/25000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [19, 35, 32], ⟨469, true, (28339/100000)⟩⟩, ⟨.polynomial 1, [4, 46, 8, 51, 24], ⟨246, true, (31131/250000)⟩⟩, ⟨.polynomial 2, [8, 45, 7, 46, 31], ⟨138, true, (190919/1000000)⟩⟩, ⟨.polynomial 4, [11, 42, 54, 44, 29], ⟨148, true, (55311/500000)⟩⟩, ⟨.polynomial 27, [12, 23, 2, 41, 15], ⟨247, true, (25127/200000)⟩⟩, ⟨.polynomial 5, [66, 26, 62, 13, 33], ⟨129, true, (98183/1000000)⟩⟩, ⟨.polynomial 7, [13, 40, 0, 44, 29], ⟨149, true, (98241/1000000)⟩⟩, ⟨.polynomial 8, [15, 62, 3, 67, 58, 21, 29], ⟨46, true, (102363/1000000)⟩⟩]
def state5 : List Endpoint := [⟨46, true, (102363/1000000)⟩, ⟨149, true, (98241/1000000)⟩, ⟨129, true, (98183/1000000)⟩, ⟨247, true, (25127/200000)⟩, ⟨148, true, (55311/500000)⟩, ⟨138, true, (190919/1000000)⟩, ⟨246, true, (31131/250000)⟩, ⟨469, true, (28339/100000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [8, 57, 27, 10, 45, 58, 34], ⟨167, true, (99897/1000000)⟩⟩, ⟨.polynomial 29, [28, 10, 44, 59, 8, 58, 35], ⟨679, true, (99369/1000000)⟩⟩, ⟨.polynomial 14, [5, 59, 50], ⟨245, true, (62327/200000)⟩⟩, ⟨.polynomial 30, [59, 58, 2], ⟨127, true, (285897/1000000)⟩⟩, ⟨.polynomial 31, [59, 57, 2], ⟨279, true, (285369/1000000)⟩⟩, ⟨.polynomial 32, [50, 32, 4], ⟨146, true, (290287/1000000)⟩⟩, ⟨.polynomial 33, [33, 49, 4], ⟨469, true, (289759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [32, 62, 71, 75, 20, 67, 30], ⟨368, true, (133751/1000000)⟩⟩]
def state6 : List Endpoint := [⟨368, true, (133751/1000000)⟩, ⟨469, true, (289759/1000000)⟩, ⟨146, true, (290287/1000000)⟩, ⟨279, true, (285369/1000000)⟩, ⟨127, true, (285897/1000000)⟩, ⟨245, true, (62327/200000)⟩, ⟨679, true, (99369/1000000)⟩, ⟨167, true, (99897/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 62, 71, 76, 74, 11, 52], ⟨467, true, (98273/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [45, 54, 29, 75, 22, 60, 14], ⟨378, true, (132067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [43, 4, 66, 16, 19, 56, 52], ⟨569, true, (176327/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [43, 4, 64, 17, 80, 23, 76], ⟨16, true, (59843/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [44, 55, 7, 15, 81, 24, 77], ⟨17, true, (174887/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [44, 2, 66, 71, 10, 28], ⟨246, true, (31151/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [45, 3, 67, 72, 47, 63, 15], ⟨146, false, (632599/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 14, 6, 60, 31, 1], ⟨247, true, (126633/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (126633/1000000)⟩, ⟨146, false, (632599/1000000)⟩, ⟨246, true, (31151/250000)⟩, ⟨17, true, (174887/1000000)⟩, ⟨16, true, (59843/500000)⟩, ⟨569, true, (176327/1000000)⟩, ⟨378, true, (132067/1000000)⟩, ⟨467, true, (98273/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨247, true, (126633/1000000)⟩, ⟨146, false, (632599/1000000)⟩, ⟨17, true, (174887/1000000)⟩, ⟨16, true, (59843/500000)⟩, ⟨569, true, (176327/1000000)⟩, ⟨378, true, (132067/1000000)⟩, ⟨467, true, (98273/1000000)⟩, ⟨368, true, (133751/1000000)⟩, ⟨127, true, (285897/1000000)⟩, ⟨679, true, (99369/1000000)⟩, ⟨46, true, (102363/1000000)⟩, ⟨149, true, (98241/1000000)⟩, ⟨469, false, (1297/2000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 3, 4, 5, 6, 7, 8, 12, 14, 16, 17, 34, 40, 41, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 17, [38, 6], ⟨124, true, (698123/1000000)⟩⟩, ⟨.polynomial 18, [39, 7], ⟨249, true, (698123/1000000)⟩⟩, ⟨.polynomial 19, [52, 5, 35], ⟨13, true, (152843/500000)⟩⟩, ⟨.polynomial 20, [53, 49, 10], ⟨38, true, (319751/1000000)⟩⟩, ⟨.polynomial 21, [53, 6, 32], ⟨14, true, (360887/1000000)⟩⟩, ⟨.polynomial 22, [5, 45, 36], ⟨245, true, (312633/1000000)⟩⟩, ⟨.polynomial 24, [47, 42, 10], ⟨259, true, (362327/1000000)⟩⟩, ⟨.polynomial 26, [13, 33, 16], ⟨469, true, (145321/500000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (145321/500000)⟩, ⟨259, true, (362327/1000000)⟩, ⟨245, true, (312633/1000000)⟩, ⟨14, true, (360887/1000000)⟩, ⟨38, true, (319751/1000000)⟩, ⟨13, true, (152843/500000)⟩, ⟨249, true, (698123/1000000)⟩, ⟨124, true, (698123/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [2, 44, 6, 49, 24], ⟨246, true, (31209/250000)⟩⟩, ⟨.polynomial 2, [6, 43, 5, 44, 31], ⟨138, true, (195557/1000000)⟩⟩, ⟨.polynomial 4, [9, 40, 52, 42, 29], ⟨148, true, (110741/1000000)⟩⟩, ⟨.polynomial 27, [10, 17, 2, 39, 12], ⟨247, true, (31701/250000)⟩⟩, ⟨.polynomial 5, [64, 23, 60, 11, 33], ⟨129, true, (98357/1000000)⟩⟩, ⟨.polynomial 7, [11, 38, 0, 42, 29], ⟨149, true, (98371/1000000)⟩⟩, ⟨.polynomial 34, [53, 63, 52, 9, 22, 24, 38], ⟨167, true, (103589/1000000)⟩⟩, ⟨.polynomial 8, [14, 61, 4, 66, 57, 18, 30], ⟨46, true, (20577/200000)⟩⟩]
def state9 : List Endpoint := [⟨46, true, (20577/200000)⟩, ⟨167, true, (103589/1000000)⟩, ⟨149, true, (98371/1000000)⟩, ⟨129, true, (98357/1000000)⟩, ⟨247, true, (31701/250000)⟩, ⟨148, true, (110741/1000000)⟩, ⟨138, true, (195557/1000000)⟩, ⟨246, true, (31209/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [22, 9, 42, 57, 8, 56, 35], ⟨679, true, (6457/62500)⟩⟩, ⟨.polynomial 14, [5, 57, 48], ⟨245, true, (78201/250000)⟩⟩, ⟨.polynomial 30, [57, 56, 3], ⟨127, true, (289589/1000000)⟩⟩, ⟨.polynomial 31, [57, 55, 2], ⟨279, true, (9041/31250)⟩⟩, ⟨.polynomial 32, [48, 26, 5], ⟨146, true, (147431/500000)⟩⟩, ⟨.polynomial 33, [27, 47, 4], ⟨469, true, (58917/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [36, 60, 69, 73, 18, 65, 27], ⟨368, true, (17017/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 60, 69, 74, 72, 11, 50], ⟨467, true, (98461/1000000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (98461/1000000)⟩, ⟨368, true, (17017/125000)⟩, ⟨469, true, (58917/200000)⟩, ⟨146, true, (147431/500000)⟩, ⟨279, true, (9041/31250)⟩, ⟨127, true, (289589/1000000)⟩, ⟨245, true, (78201/250000)⟩, ⟨679, true, (6457/62500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [45, 52, 26, 73, 20, 58, 14], ⟨378, true, (16709/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [43, 4, 64, 16, 18, 54, 50], ⟨569, true, (45901/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [43, 4, 62, 17, 78, 21, 74], ⟨16, true, (7589/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [44, 53, 7, 15, 79, 22, 75], ⟨17, true, (181423/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [44, 2, 64, 69, 10, 26], ⟨246, true, (124857/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [45, 3, 65, 70, 47, 61, 15], ⟨146, false, (632583/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 15, 6, 58, 29, 1], ⟨247, true, (63509/500000)⟩⟩, ⟨.polynomial 17, [69, 7], ⟨124, true, (698311/1000000)⟩⟩]
def state11 : List Endpoint := [⟨124, true, (698311/1000000)⟩, ⟨247, true, (63509/500000)⟩, ⟨146, false, (632583/1000000)⟩, ⟨246, true, (124857/1000000)⟩, ⟨17, true, (181423/1000000)⟩, ⟨16, true, (7589/62500)⟩, ⟨569, true, (45901/250000)⟩, ⟨378, true, (16709/125000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [70, 8], ⟨249, true, (698311/1000000)⟩⟩, ⟨.polynomial 19, [83, 6, 66], ⟨13, true, (9607/31250)⟩⟩, ⟨.polynomial 20, [84, 80, 11], ⟨38, true, (40267/125000)⟩⟩, ⟨.polynomial 21, [84, 7, 63], ⟨14, true, (367423/1000000)⟩⟩, ⟨.polynomial 22, [5, 76, 67], ⟨245, true, (156509/500000)⟩⟩, ⟨.polynomial 24, [78, 73, 11], ⟨259, true, (92401/250000)⟩⟩, ⟨.polynomial 26, [14, 64, 21], ⟨469, true, (294773/1000000)⟩⟩, ⟨.polynomial 1, [2, 75, 6, 80, 55], ⟨246, true, (124907/1000000)⟩⟩]
def state12 : List Endpoint := [⟨246, true, (124907/1000000)⟩, ⟨469, true, (294773/1000000)⟩, ⟨259, true, (92401/250000)⟩, ⟨245, true, (156509/500000)⟩, ⟨14, true, (367423/1000000)⟩, ⟨38, true, (40267/125000)⟩, ⟨13, true, (9607/31250)⟩, ⟨249, true, (698311/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨246, true, (124907/1000000)⟩, ⟨469, true, (294773/1000000)⟩, ⟨259, true, (92401/250000)⟩, ⟨14, true, (367423/1000000)⟩, ⟨38, true, (40267/125000)⟩, ⟨13, true, (9607/31250)⟩, ⟨249, true, (698311/1000000)⟩, ⟨124, true, (698311/1000000)⟩, ⟨146, false, (632583/1000000)⟩, ⟨17, true, (181423/1000000)⟩, ⟨16, true, (7589/62500)⟩, ⟨378, true, (16709/125000)⟩, ⟨467, true, (98461/1000000)⟩, ⟨127, true, (289589/1000000)⟩, ⟨46, true, (20577/200000)⟩, ⟨149, true, (98371/1000000)⟩, ⟨469, false, (1297/2000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 4, 5, 6, 7, 8, 10, 12, 13, 15, 16, 21, 24, 26, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 2, [5, 38, 4, 39, 26], ⟨138, true, (39391/200000)⟩⟩, ⟨.polynomial 4, [8, 35, 47, 37, 24], ⟨148, true, (55383/500000)⟩⟩, ⟨.polynomial 27, [9, 14, 2, 34, 10], ⟨247, true, (63527/500000)⟩⟩, ⟨.polynomial 5, [59, 18, 55, 10, 28], ⟨129, true, (24599/250000)⟩⟩, ⟨.polynomial 7, [10, 33, 0, 37, 24], ⟨149, true, (98399/1000000)⟩⟩, ⟨.polynomial 34, [48, 58, 47, 8, 18, 19, 33], ⟨167, true, (105237/1000000)⟩⟩, ⟨.polynomial 8, [13, 56, 4, 61, 52, 16, 25], ⟨46, true, (51551/500000)⟩⟩, ⟨.polynomial 29, [19, 9, 37, 52, 8, 51, 30], ⟨679, true, (52503/500000)⟩⟩]
def state13 : List Endpoint := [⟨679, true, (52503/500000)⟩, ⟨46, true, (51551/500000)⟩, ⟨167, true, (105237/1000000)⟩, ⟨149, true, (98399/1000000)⟩, ⟨129, true, (24599/250000)⟩, ⟨247, true, (63527/500000)⟩, ⟨148, true, (55383/500000)⟩, ⟨138, true, (39391/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 14, [5, 52, 43], ⟨245, true, (156527/500000)⟩⟩, ⟨.polynomial 30, [52, 51, 3], ⟨127, true, (291237/1000000)⟩⟩, ⟨.polynomial 31, [52, 50, 2], ⟨279, true, (145503/500000)⟩⟩, ⟨.polynomial 32, [43, 23, 5], ⟨146, true, (148349/500000)⟩⟩, ⟨.polynomial 33, [24, 42, 4], ⟨469, true, (296467/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [31, 55, 64, 68, 17, 60, 24], ⟨368, true, (8549/62500)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [41, 55, 64, 69, 67, 11, 45], ⟨467, true, (49251/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [40, 47, 24, 68, 19, 53, 14], ⟨378, true, (134139/1000000)⟩⟩]
def state14 : List Endpoint := [⟨378, true, (134139/1000000)⟩, ⟨467, true, (49251/500000)⟩, ⟨368, true, (8549/62500)⟩, ⟨469, true, (296467/1000000)⟩, ⟨146, true, (148349/500000)⟩, ⟨279, true, (145503/500000)⟩, ⟨127, true, (291237/1000000)⟩, ⟨245, true, (156527/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [38, 4, 59, 16, 18, 49, 45], ⟨569, true, (186631/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [38, 4, 57, 17, 73, 20, 69], ⟨16, true, (122117/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 48, 7, 15, 74, 21, 70], ⟨17, true, (184111/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [39, 2, 59, 64, 10, 25], ⟨246, true, (124911/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [40, 3, 60, 65, 42, 56, 15], ⟨146, false, (31629/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 15, 6, 53, 28, 1], ⟨247, true, (127101/1000000)⟩⟩, ⟨.polynomial 17, [64, 7], ⟨124, true, (43647/62500)⟩⟩, ⟨.polynomial 18, [65, 8], ⟨249, true, (43647/62500)⟩⟩]
def state15 : List Endpoint := [⟨249, true, (43647/62500)⟩, ⟨124, true, (43647/62500)⟩, ⟨247, true, (127101/1000000)⟩, ⟨146, false, (31629/50000)⟩, ⟨246, true, (124911/1000000)⟩, ⟨17, true, (184111/1000000)⟩, ⟨16, true, (122117/1000000)⟩, ⟨569, true, (186631/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 19, [78, 6, 61], ⟨13, true, (308117/1000000)⟩⟩, ⟨.polynomial 20, [79, 75, 11], ⟨38, true, (10087/31250)⟩⟩, ⟨.polynomial 21, [79, 7, 58], ⟨14, true, (370111/1000000)⟩⟩, ⟨.polynomial 22, [5, 71, 62], ⟨245, true, (313101/1000000)⟩⟩, ⟨.polynomial 24, [73, 68, 11], ⟨259, true, (372631/1000000)⟩⟩, ⟨.polynomial 26, [14, 59, 21], ⟨469, true, (74127/250000)⟩⟩, ⟨.polynomial 1, [2, 70, 6, 75, 50], ⟨246, true, (62461/500000)⟩⟩, ⟨.polynomial 2, [6, 69, 5, 70, 57], ⟨138, true, (2467/12500)⟩⟩]
def state16 : List Endpoint := [⟨138, true, (2467/12500)⟩, ⟨246, true, (62461/500000)⟩, ⟨469, true, (74127/250000)⟩, ⟨259, true, (372631/1000000)⟩, ⟨245, true, (313101/1000000)⟩, ⟨14, true, (370111/1000000)⟩, ⟨38, true, (10087/31250)⟩, ⟨13, true, (308117/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨138, true, (2467/12500)⟩, ⟨246, true, (62461/500000)⟩, ⟨469, true, (74127/250000)⟩, ⟨259, true, (372631/1000000)⟩, ⟨14, true, (370111/1000000)⟩, ⟨38, true, (10087/31250)⟩, ⟨249, true, (43647/62500)⟩, ⟨124, true, (43647/62500)⟩, ⟨146, false, (31629/50000)⟩, ⟨17, true, (184111/1000000)⟩, ⟨16, true, (122117/1000000)⟩, ⟨378, true, (134139/1000000)⟩, ⟨467, true, (49251/500000)⟩, ⟨127, true, (291237/1000000)⟩, ⟨46, true, (51551/500000)⟩, ⟨149, true, (98399/1000000)⟩, ⟨469, false, (1297/2000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 8, 9, 11, 13, 14, 16, 17, 22, 25, 27, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 4, [7, 34, 46, 36, 23], ⟨148, true, (27693/250000)⟩⟩, ⟨.polynomial 27, [8, 13, 2, 33, 9], ⟨247, true, (127109/1000000)⟩⟩, ⟨.polynomial 5, [58, 17, 54, 9, 27], ⟨129, true, (19681/200000)⟩⟩, ⟨.polynomial 7, [9, 32, 0, 36, 23], ⟨149, true, (19681/200000)⟩⟩, ⟨.polynomial 34, [47, 57, 46, 8, 17, 18, 32], ⟨167, true, (6621/62500)⟩⟩, ⟨.polynomial 8, [12, 55, 4, 60, 51, 15, 24], ⟨46, true, (6449/62500)⟩⟩, ⟨.polynomial 29, [18, 9, 36, 51, 8, 50, 29], ⟨679, true, (52847/500000)⟩⟩, ⟨.polynomial 14, [5, 51, 42], ⟨245, true, (313109/1000000)⟩⟩]
def state17 : List Endpoint := [⟨245, true, (313109/1000000)⟩, ⟨679, true, (52847/500000)⟩, ⟨46, true, (6449/62500)⟩, ⟨167, true, (6621/62500)⟩, ⟨149, true, (19681/200000)⟩, ⟨129, true, (19681/200000)⟩, ⟨247, true, (127109/1000000)⟩, ⟨148, true, (27693/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [51, 50, 3], ⟨127, true, (9123/31250)⟩⟩, ⟨.polynomial 31, [51, 49, 2], ⟨279, true, (145847/500000)⟩⟩, ⟨.polynomial 32, [42, 22, 5], ⟨146, true, (148719/500000)⟩⟩, ⟨.polynomial 33, [23, 41, 4], ⟨469, true, (74299/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [30, 54, 63, 67, 17, 59, 23], ⟨368, true, (34241/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [40, 54, 63, 68, 66, 11, 44], ⟨467, true, (98511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [39, 46, 23, 67, 19, 52, 14], ⟨378, true, (134269/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [37, 4, 58, 16, 18, 48, 44], ⟨569, true, (46973/250000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (46973/250000)⟩, ⟨378, true, (134269/1000000)⟩, ⟨467, true, (98511/1000000)⟩, ⟨368, true, (34241/250000)⟩, ⟨469, true, (74299/250000)⟩, ⟨146, true, (148719/500000)⟩, ⟨279, true, (145847/500000)⟩, ⟨127, true, (9123/31250)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [37, 4, 56, 17, 72, 20, 68], ⟨16, true, (61201/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [38, 47, 7, 15, 73, 21, 69], ⟨17, true, (185221/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [38, 2, 58, 63, 10, 24], ⟨246, true, (124923/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [39, 3, 59, 64, 41, 55, 15], ⟨146, false, (632579/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 15, 6, 52, 27, 1], ⟨247, true, (127119/1000000)⟩⟩, ⟨.polynomial 17, [63, 7], ⟨124, true, (698361/1000000)⟩⟩, ⟨.polynomial 18, [64, 8], ⟨249, true, (698361/1000000)⟩⟩, ⟨.polynomial 19, [77, 6, 60], ⟨13, true, (154201/500000)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (154201/500000)⟩, ⟨249, true, (698361/1000000)⟩, ⟨124, true, (698361/1000000)⟩, ⟨247, true, (127119/1000000)⟩, ⟨146, false, (632579/1000000)⟩, ⟨246, true, (124923/1000000)⟩, ⟨17, true, (185221/1000000)⟩, ⟨16, true, (61201/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 20, [78, 74, 11], ⟨38, true, (80741/250000)⟩⟩, ⟨.polynomial 21, [78, 7, 57], ⟨14, true, (371221/1000000)⟩⟩, ⟨.polynomial 22, [5, 70, 61], ⟨245, true, (313119/1000000)⟩⟩, ⟨.polynomial 24, [72, 67, 11], ⟨259, true, (93473/250000)⟩⟩, ⟨.polynomial 26, [14, 58, 21], ⟨469, true, (59441/200000)⟩⟩, ⟨.polynomial 0, [78, 75, 76, 7, 48], ⟨234, true, (54147/500000)⟩⟩, ⟨.polynomial 1, [3, 70, 7, 75, 50], ⟨246, true, (4997/40000)⟩⟩, ⟨.polynomial 2, [7, 69, 6, 70, 57], ⟨138, true, (98741/500000)⟩⟩]
def state20 : List Endpoint := [⟨138, true, (98741/500000)⟩, ⟨246, true, (4997/40000)⟩, ⟨234, true, (54147/500000)⟩, ⟨469, true, (59441/200000)⟩, ⟨259, true, (93473/250000)⟩, ⟨245, true, (313119/1000000)⟩, ⟨14, true, (371221/1000000)⟩, ⟨38, true, (80741/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 4, [10, 66, 78, 68, 55], ⟨148, true, (110773/1000000)⟩⟩, ⟨.polynomial 27, [11, 19, 2, 65, 13], ⟨247, true, (127121/1000000)⟩⟩, ⟨.polynomial 5, [90, 30, 86, 12, 59], ⟨129, true, (49203/500000)⟩⟩, ⟨.polynomial 7, [12, 64, 0, 68, 55], ⟨149, true, (98407/1000000)⟩⟩, ⟨.polynomial 34, [79, 89, 78, 10, 27, 30, 64], ⟨167, true, (4249/40000)⟩⟩, ⟨.polynomial 8, [15, 87, 4, 92, 83, 20, 56], ⟨46, true, (6451/62500)⟩⟩, ⟨.polynomial 29, [24, 10, 68, 83, 9, 82, 61], ⟨679, true, (105973/1000000)⟩⟩, ⟨.polynomial 14, [5, 83, 74], ⟨245, true, (313121/1000000)⟩⟩]
def state21 : List Endpoint := [⟨245, true, (313121/1000000)⟩, ⟨679, true, (105973/1000000)⟩, ⟨46, true, (6451/62500)⟩, ⟨167, true, (4249/40000)⟩, ⟨149, true, (98407/1000000)⟩, ⟨129, true, (49203/500000)⟩, ⟨247, true, (127121/1000000)⟩, ⟨148, true, (110773/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨245, true, (313121/1000000)⟩, ⟨679, true, (105973/1000000)⟩, ⟨46, true, (6451/62500)⟩, ⟨167, true, (4249/40000)⟩, ⟨149, true, (98407/1000000)⟩, ⟨247, true, (127121/1000000)⟩, ⟨148, true, (110773/1000000)⟩, ⟨138, true, (98741/500000)⟩, ⟨246, true, (4997/40000)⟩, ⟨234, true, (54147/500000)⟩, ⟨259, true, (93473/250000)⟩, ⟨14, true, (371221/1000000)⟩, ⟨38, true, (80741/250000)⟩, ⟨249, true, (698361/1000000)⟩, ⟨124, true, (698361/1000000)⟩, ⟨146, false, (632579/1000000)⟩, ⟨17, true, (185221/1000000)⟩, ⟨378, true, (134269/1000000)⟩, ⟨467, true, (98511/1000000)⟩, ⟨469, false, (1297/2000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 20, 22, 25, 26, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 30, [43, 42, 3], ⟨127, true, (11689/40000)⟩⟩, ⟨.polynomial 31, [43, 41, 2], ⟨279, true, (291973/1000000)⟩⟩, ⟨.polynomial 32, [37, 20, 5], ⟨146, true, (37217/125000)⟩⟩, ⟨.polynomial 33, [21, 36, 4], ⟨469, true, (74371/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [25, 46, 55, 59, 16, 51, 21], ⟨368, true, (27403/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [35, 46, 55, 60, 58, 10, 39], ⟨467, true, (98513/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [34, 41, 22, 59, 18, 44, 13], ⟨378, true, (67153/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [32, 4, 50, 15, 17, 43, 39], ⟨569, true, (2944/15625)⟩⟩]
def state22 : List Endpoint := [⟨569, true, (2944/15625)⟩, ⟨378, true, (67153/500000)⟩, ⟨467, true, (98513/1000000)⟩, ⟨368, true, (27403/200000)⟩, ⟨469, true, (74371/250000)⟩, ⟨146, true, (37217/125000)⟩, ⟨279, true, (291973/1000000)⟩, ⟨127, true, (11689/40000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [32, 4, 48, 16, 64, 19, 60], ⟨16, true, (3063/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [33, 42, 7, 14, 65, 20, 61], ⟨17, true, (185679/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [33, 2, 50, 55, 10, 23], ⟨246, true, (62463/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [26, 14, 5, 46, 25, 0], ⟨247, true, (127123/1000000)⟩⟩, ⟨.polynomial 17, [54, 6], ⟨124, true, (698363/1000000)⟩⟩, ⟨.polynomial 18, [55, 7], ⟨249, true, (698363/1000000)⟩⟩, ⟨.polynomial 19, [68, 5, 51], ⟨13, true, (7713/25000)⟩⟩, ⟨.polynomial 20, [69, 65, 10], ⟨38, true, (64603/200000)⟩⟩]
def state23 : List Endpoint := [⟨38, true, (64603/200000)⟩, ⟨13, true, (7713/25000)⟩, ⟨249, true, (698363/1000000)⟩, ⟨124, true, (698363/1000000)⟩, ⟨247, true, (127123/1000000)⟩, ⟨246, true, (62463/500000)⟩, ⟨17, true, (185679/1000000)⟩, ⟨16, true, (3063/25000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 21, [69, 6, 51], ⟨14, true, (371679/1000000)⟩⟩, ⟨.polynomial 24, [62, 57, 9], ⟨259, true, (23401/62500)⟩⟩, ⟨.polynomial 26, [12, 51, 19], ⟨469, true, (148743/500000)⟩⟩, ⟨.polynomial 2, [4, 57, 3, 58, 48], ⟨138, true, (197521/1000000)⟩⟩, ⟨.polynomial 5, [76, 24, 72, 7, 48], ⟨129, true, (98407/1000000)⟩⟩, ⟨.polynomial 34, [64, 74, 63, 4, 20, 23, 52], ⟨167, true, (13293/125000)⟩⟩, ⟨.polynomial 8, [9, 72, 28, 77, 68, 13, 44], ⟨46, true, (10323/100000)⟩⟩, ⟨.polynomial 29, [17, 5, 56, 68, 4, 67, 49], ⟨679, true, (106087/1000000)⟩⟩]
def state24 : List Endpoint := [⟨679, true, (106087/1000000)⟩, ⟨46, true, (10323/100000)⟩, ⟨167, true, (13293/125000)⟩, ⟨129, true, (98407/1000000)⟩, ⟨138, true, (197521/1000000)⟩, ⟨469, true, (148743/500000)⟩, ⟨259, true, (23401/62500)⟩, ⟨14, true, (371679/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [67, 66, 2], ⟨127, true, (36543/125000)⟩⟩, ⟨.polynomial 31, [67, 65, 1], ⟨279, true, (292087/1000000)⟩⟩, ⟨.polynomial 32, [61, 20, 4], ⟨146, true, (297857/1000000)⟩⟩, ⟨.polynomial 33, [21, 60, 3], ⟨469, true, (186/625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [49, 70, 79, 83, 12, 75, 21], ⟨368, true, (137029/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [57, 64, 19, 82, 13, 67, 9], ⟨378, true, (134317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 3, 73, 19, 12, 66, 62], ⟨569, true, (23579/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [55, 3, 71, 20, 87, 14, 83], ⟨16, true, (122569/1000000)⟩⟩]
def state25 : List Endpoint := [⟨16, true, (122569/1000000)⟩, ⟨569, true, (23579/125000)⟩, ⟨378, true, (134317/1000000)⟩, ⟨368, true, (137029/1000000)⟩, ⟨469, true, (186/625)⟩, ⟨146, true, (297857/1000000)⟩, ⟨279, true, (292087/1000000)⟩, ⟨127, true, (36543/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨16, true, (122569/1000000)⟩, ⟨569, true, (23579/125000)⟩, ⟨378, true, (134317/1000000)⟩, ⟨368, true, (137029/1000000)⟩, ⟨469, true, (186/625)⟩, ⟨279, true, (292087/1000000)⟩, ⟨127, true, (36543/125000)⟩, ⟨46, true, (10323/100000)⟩, ⟨129, true, (98407/1000000)⟩, ⟨14, true, (371679/1000000)⟩, ⟨249, true, (698363/1000000)⟩, ⟨124, true, (698363/1000000)⟩, ⟨247, true, (127123/1000000)⟩, ⟨246, true, (62463/500000)⟩, ⟨467, true, (98513/1000000)⟩, ⟨149, true, (98407/1000000)⟩, ⟨148, true, (110773/1000000)⟩, ⟨234, true, (54147/500000)⟩, ⟨469, false, (1297/2000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 6, 7, 9, 11, 15, 18, 19, 20, 21, 26, 36, 38, 41, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [22, 30, 5, 12, 52, 9, 48], ⟨17, true, (46467/250000)⟩⟩, ⟨.polynomial 19, [51, 1, 35], ⟨13, true, (308569/1000000)⟩⟩, ⟨.polynomial 20, [52, 48, 5], ⟨38, true, (323029/1000000)⟩⟩, ⟨.polynomial 21, [52, 2, 35], ⟨14, true, (92967/250000)⟩⟩, ⟨.polynomial 24, [45, 41, 5], ⟨259, true, (46829/125000)⟩⟩, ⟨.polynomial 2, [3, 40, 2, 41, 32], ⟨138, true, (98767/500000)⟩⟩, ⟨.polynomial 34, [45, 55, 44, 2, 12, 13, 34], ⟨167, true, (106393/1000000)⟩⟩, ⟨.polynomial 8, [18, 53, 23, 58, 49, 7, 28], ⟨46, true, (20647/200000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (20647/200000)⟩, ⟨167, true, (106393/1000000)⟩, ⟨138, true, (98767/500000)⟩, ⟨259, true, (46829/125000)⟩, ⟨14, true, (92967/250000)⟩, ⟨38, true, (323029/1000000)⟩, ⟨13, true, (308569/1000000)⟩, ⟨17, true, (46467/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [22, 3, 38, 49, 12, 48, 32], ⟨679, true, (106133/1000000)⟩⟩, ⟨.polynomial 35, [7, 40, 3, 58, 6, 41, 34], ⟨347, true, (25601/250000)⟩⟩, ⟨.polynomial 30, [49, 48, 3], ⟨127, true, (292393/1000000)⟩⟩, ⟨.polynomial 31, [49, 48, 2], ⟨279, true, (292133/1000000)⟩⟩, ⟨.polynomial 32, [44, 26, 5], ⟨146, true, (148953/500000)⟩⟩, ⟨.polynomial 33, [27, 43, 4], ⟨469, true, (148823/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [34, 52, 61, 65, 11, 57, 16], ⟨368, true, (137033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [41, 47, 14, 64, 12, 50, 9], ⟨378, true, (134321/1000000)⟩⟩]
def state27 : List Endpoint := [⟨378, true, (134321/1000000)⟩, ⟨368, true, (137033/1000000)⟩, ⟨469, true, (148823/500000)⟩, ⟨146, true, (148953/500000)⟩, ⟨279, true, (292133/1000000)⟩, ⟨127, true, (292393/1000000)⟩, ⟨347, true, (25601/250000)⟩, ⟨679, true, (106133/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [39, 3, 55, 29, 11, 49, 45], ⟨569, true, (94361/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [39, 3, 54, 30, 69, 13, 65], ⟨16, true, (122589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 48, 6, 30, 70, 14, 66], ⟨17, true, (37189/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [38, 12, 57, 58, 36, 55, 9], ⟨346, true, (149549/1000000)⟩⟩, ⟨.polynomial 20, [70, 66, 5], ⟨38, true, (323033/1000000)⟩⟩, ⟨.polynomial 21, [70, 2, 53], ⟨14, true, (74389/200000)⟩⟩, ⟨.polynomial 24, [63, 59, 5], ⟨259, true, (187361/500000)⟩⟩, ⟨.polynomial 34, [62, 72, 61, 1, 12, 15, 51], ⟨167, true, (106413/1000000)⟩⟩]
def state28 : List Endpoint := [⟨167, true, (106413/1000000)⟩, ⟨259, true, (187361/500000)⟩, ⟨14, true, (74389/200000)⟩, ⟨38, true, (323033/1000000)⟩, ⟨346, true, (149549/1000000)⟩, ⟨17, true, (37189/200000)⟩, ⟨16, true, (122589/1000000)⟩, ⟨569, true, (94361/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 8, [35, 70, 40, 75, 66, 6, 45], ⟨46, true, (103237/1000000)⟩⟩, ⟨.polynomial 29, [39, 2, 55, 66, 11, 65, 49], ⟨679, true, (13269/125000)⟩⟩, ⟨.polynomial 36, [41, 70, 34, 6, 36, 60, 49], ⟨369, true, (101331/1000000)⟩⟩, ⟨.polynomial 37, [71, 64, 0], ⟨239, true, (287331/1000000)⟩⟩, ⟨.polynomial 30, [67, 66, 4], ⟨127, true, (292413/1000000)⟩⟩, ⟨.polynomial 31, [67, 66, 3], ⟨279, true, (36519/125000)⟩⟩, ⟨.polynomial 32, [62, 44, 6], ⟨146, true, (148963/500000)⟩⟩, ⟨.polynomial 33, [45, 61, 5], ⟨469, true, (59533/200000)⟩⟩]
def state29 : List Endpoint := [⟨469, true, (59533/200000)⟩, ⟨146, true, (148963/500000)⟩, ⟨279, true, (36519/125000)⟩, ⟨127, true, (292413/1000000)⟩, ⟨239, true, (287331/1000000)⟩, ⟨369, true, (101331/1000000)⟩, ⟨679, true, (13269/125000)⟩, ⟨46, true, (103237/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨469, true, (59533/200000)⟩, ⟨146, true, (148963/500000)⟩, ⟨279, true, (36519/125000)⟩, ⟨127, true, (292413/1000000)⟩, ⟨239, true, (287331/1000000)⟩, ⟨679, true, (13269/125000)⟩, ⟨46, true, (103237/1000000)⟩, ⟨259, true, (187361/500000)⟩, ⟨14, true, (74389/200000)⟩, ⟨38, true, (323033/1000000)⟩, ⟨378, true, (134321/1000000)⟩, ⟨249, true, (698363/1000000)⟩, ⟨247, true, (127123/1000000)⟩, ⟨246, true, (62463/500000)⟩, ⟨467, true, (98513/1000000)⟩, ⟨234, true, (54147/500000)⟩, ⟨469, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 16, 42, 44, 45, 46, 49, 50, 52, 54, 55, 56, 60, 61, 62, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [17, 29, 37, 41, 9, 33, 10], ⟨368, true, (68517/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [20, 2, 31, 14, 8, 26, 23], ⟨569, true, (188759/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [20, 2, 30, 15, 44, 10, 40], ⟨16, true, (122597/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [21, 26, 5, 15, 45, 11, 41], ⟨17, true, (185977/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [20, 9, 27, 18, 19, 38, 8], ⟨237, true, (3907/31250)⟩⟩, ⟨.polynomial 19, [45, 2, 31], ⟨13, true, (308597/1000000)⟩⟩, ⟨.polynomial 20, [46, 42, 5], ⟨38, true, (161517/500000)⟩⟩, ⟨.polynomial 21, [46, 3, 31], ⟨14, true, (371977/1000000)⟩⟩]
def state30 : List Endpoint := [⟨14, true, (371977/1000000)⟩, ⟨38, true, (161517/500000)⟩, ⟨13, true, (308597/1000000)⟩, ⟨237, true, (3907/31250)⟩, ⟨17, true, (185977/1000000)⟩, ⟨16, true, (122597/1000000)⟩, ⟨569, true, (188759/1000000)⟩, ⟨368, true, (68517/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 24, [40, 36, 6], ⟨259, true, (374759/1000000)⟩⟩, ⟨.polynomial 34, [39, 48, 38, 1, 12, 15, 30], ⟨167, true, (106421/1000000)⟩⟩, ⟨.polynomial 29, [24, 1, 33, 42, 10, 41, 30], ⟨679, true, (1327/12500)⟩⟩, ⟨.polynomial 30, [41, 40, 1], ⟨127, true, (292421/1000000)⟩⟩, ⟨.polynomial 31, [41, 40, 1], ⟨279, true, (913/3125)⟩⟩, ⟨.polynomial 32, [37, 27, 3], ⟨146, true, (148967/500000)⟩⟩, ⟨.polynomial 33, [28, 37, 3], ⟨469, true, (297673/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [34, 1, 45, 28, 6, 40, 37], ⟨569, true, (94387/500000)⟩⟩]
def state31 : List Endpoint := [⟨569, true, (94387/500000)⟩, ⟨469, true, (297673/1000000)⟩, ⟨146, true, (148967/500000)⟩, ⟨279, true, (913/3125)⟩, ⟨127, true, (292421/1000000)⟩, ⟨679, true, (1327/12500)⟩, ⟨167, true, (106421/1000000)⟩, ⟨259, true, (374759/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [34, 1, 44, 29, 58, 8, 54], ⟨16, true, (613/5000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [35, 40, 4, 29, 59, 9, 55], ⟨17, true, (18599/100000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (18599/100000)⟩, ⟨16, true, (613/5000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-308597/1000000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-371977/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-698363/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-374759/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-94387/500000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-613/5000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-3907/31250),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-18599/100000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-292421/1000000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-913/3125),[])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor22 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation23
def factor23 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-161517/500000),[])]
def factor26 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
def factor33 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor34 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (308597/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((308597/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (371977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((371977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨249, true, (698363/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((698363/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (374759/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((374759/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨569, true, (94387/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((94387/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (613/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((613/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨237, true, (3907/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((3907/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (18599/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((18599/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨127, true, (292421/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((292421/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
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
  · have he := hb (⟨279, true, (913/3125)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((913/3125):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨38, true, (161517/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((161517/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((124889/1000000),(251709/500000)), ((123963/1000000),(551147/1000000)), ((33173/62500),(108567/125000)), ((424639/1000000),(108567/125000)), ((119751/250000),(108567/125000)), ((267393/500000),(875111/1000000)), ((216879/1000000),(602983/1000000)), ((124889/1000000),(227219/500000)), ((83987/200000),(220/251)), ((5491/15625),(780037/1000000)), ((725127/1000000),1), ((32489/200000),(31657/55000)), ((123963/1000000),(495101/1000000)), ((363927/500000),1)]

def box0 : Box := [((31/251),(252259/500000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((247741/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(543213/1000000)), ((179583/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(524413/1000000)⟩, ⟨0,5,true,(475587/1000000)⟩, ⟨1,0,false,(252259/500000)⟩, ⟨1,5,true,(247741/500000)⟩, ⟨2,1,false,(558181/1000000)⟩, ⟨2,2,true,(441819/1000000)⟩, ⟨3,12,false,(543213/1000000)⟩, ⟨3,13,true,(179583/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(252259/500000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((474771/1000000),(220/251)), ((247741/500000),(220/251)), ((162817/1000000),(161721/250000)), ((31/251),(607573/1000000)), ((31/251),(220/251)), ((166037/1000000),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(62717/125000)), ((179583/250000),1)]
def cutGroup1 : List Cut := [⟨4,4,true,(474771/1000000)⟩, ⟨4,12,false,(62717/125000)⟩, ⟨5,10,true,(39161/62500)⟩, ⟨6,7,false,(784717/1000000)⟩, ⟨7,6,true,(162817/1000000)⟩, ⟨8,6,false,(161721/250000)⟩, ⟨8,7,false,(607573/1000000)⟩, ⟨9,9,true,(166037/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(252259/500000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((474771/1000000),(220/251)), ((247741/500000),(220/251)), ((43301/200000),(161721/250000)), ((31/251),(457489/1000000)), ((320643/1000000),(220/251)), ((296463/1000000),(156699/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(62717/125000)), ((179583/250000),1)]
def cutGroup2 : List Cut := [⟨10,8,true,(123501/500000)⟩, ⟨11,9,false,(156699/200000)⟩, ⟨12,7,false,(457489/1000000)⟩, ⟨13,6,true,(82573/500000)⟩, ⟨14,6,true,(43301/200000)⟩, ⟨15,8,true,(66429/250000)⟩, ⟨16,9,true,(296463/1000000)⟩, ⟨17,8,true,(320643/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(252259/500000)), ((31/251),(558181/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((474771/1000000),(220/251)), ((529671/1000000),(220/251)), ((43301/200000),(305403/500000)), ((31/251),(457489/1000000)), ((419561/1000000),(220/251)), ((17231/50000),(156699/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(62717/125000)), ((179583/250000),1)]
def cutGroup3 : List Cut := [⟨18,6,false,(305403/500000)⟩, ⟨19,8,true,(83133/200000)⟩, ⟨20,2,true,(474771/1000000)⟩, ⟨21,8,true,(419561/1000000)⟩, ⟨22,9,true,(163281/500000)⟩, ⟨23,2,true,(529671/1000000)⟩, ⟨23,5,true,(529671/1000000)⟩, ⟨24,9,true,(17231/50000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((24921/200000),(252259/500000)), ((31/251),(558181/1000000)), ((529671/1000000),(43493/50000)), ((23343/55000),(220/251)), ((474771/1000000),(43493/50000)), ((529671/1000000),(220/251)), ((43301/200000),(60999/100000)), ((24921/200000),(18197/40000)), ((419561/1000000),(220/251)), ((17231/50000),(156699/200000)), ((722641/1000000),1), ((80941/500000),(31657/55000)), ((31/251),(62717/125000)), ((179583/250000),1)]
def cutGroup4 : List Cut := [⟨25,11,true,(80941/500000)⟩, ⟨5,2,false,(43493/50000)⟩, ⟨5,10,true,(722641/1000000)⟩, ⟨26,7,true,(24921/200000)⟩, ⟨12,7,false,(18197/40000)⟩, ⟨18,6,false,(60999/100000)⟩, ⟨20,4,false,(43493/50000)⟩, ⟨27,0,true,(24921/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((24921/200000),(252259/500000)), ((123869/1000000),(558181/1000000)), ((530543/1000000),(43493/50000)), ((212297/500000),(43493/50000)), ((474771/1000000),(43493/50000)), ((266959/500000),(175079/200000)), ((43301/200000),(60999/100000)), ((24921/200000),(18197/40000)), ((419561/1000000),(220/251)), ((17231/50000),(156699/200000)), ((722641/1000000),1), ((80941/500000),(31657/55000)), ((123869/1000000),(62717/125000)), ((179583/250000),1)]
def cutGroup5 : List Cut := [⟨28,3,false,(175079/200000)⟩, ⟨29,5,false,(175079/200000)⟩, ⟨30,12,true,(123869/1000000)⟩, ⟨31,1,true,(123869/1000000)⟩, ⟨32,3,false,(43493/50000)⟩, ⟨33,3,true,(212297/500000)⟩, ⟨23,2,true,(530543/1000000)⟩, ⟨23,5,true,(266959/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62333/500000),(251709/500000)), ((123879/1000000),(551147/1000000)), ((530543/1000000),(43493/50000)), ((212297/500000),(43493/50000)), ((474771/1000000),(43493/50000)), ((266959/500000),(175079/200000)), ((43301/200000),(60999/100000)), ((24921/200000),(18197/40000)), ((419561/1000000),(220/251)), ((86423/250000),(156699/200000)), ((722641/1000000),1), ((32489/200000),(31657/55000)), ((123879/1000000),(62717/125000)), ((363927/500000),1)]
def cutGroup6 : List Cut := [⟨24,9,true,(86423/250000)⟩, ⟨34,0,true,(62333/500000)⟩, ⟨35,1,true,(123879/1000000)⟩, ⟨25,11,true,(32489/200000)⟩, ⟨1,0,false,(251709/500000)⟩, ⟨36,12,true,(123879/1000000)⟩, ⟨2,1,false,(551147/1000000)⟩, ⟨3,13,true,(363927/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62333/500000),(251709/500000)), ((123879/1000000),(551147/1000000)), ((530543/1000000),(108567/125000)), ((212297/500000),(43493/50000)), ((119751/250000),(43493/50000)), ((266959/500000),(218833/250000)), ((43301/200000),(60999/100000)), ((124889/1000000),(227219/500000)), ((419561/1000000),(220/251)), ((86423/250000),(780037/1000000)), ((725127/1000000),1), ((32489/200000),(31657/55000)), ((123879/1000000),(495101/1000000)), ((363927/500000),1)]
def cutGroup7 : List Cut := [⟨4,4,true,(119751/250000)⟩, ⟨4,12,false,(495101/1000000)⟩, ⟨5,2,false,(108567/125000)⟩, ⟨5,10,true,(725127/1000000)⟩, ⟨37,5,false,(218833/250000)⟩, ⟨26,7,true,(124889/1000000)⟩, ⟨11,9,false,(780037/1000000)⟩, ⟨12,7,false,(227219/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((124889/1000000),(251709/500000)), ((123963/1000000),(551147/1000000)), ((530543/1000000),(108567/125000)), ((212297/500000),(43493/50000)), ((119751/250000),(108567/125000)), ((266959/500000),(875111/1000000)), ((216879/1000000),(602983/1000000)), ((124889/1000000),(227219/500000)), ((83987/200000),(220/251)), ((86423/250000),(780037/1000000)), ((725127/1000000),1), ((32489/200000),(31657/55000)), ((123963/1000000),(495101/1000000)), ((363927/500000),1)]
def cutGroup8 : List Cut := [⟨14,6,true,(216879/1000000)⟩, ⟨18,6,false,(602983/1000000)⟩, ⟨20,4,false,(108567/125000)⟩, ⟨27,0,true,(124889/1000000)⟩, ⟨29,5,false,(875111/1000000)⟩, ⟨30,12,true,(123963/1000000)⟩, ⟨31,1,true,(123963/1000000)⟩, ⟨21,8,true,(83987/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨32,3,false,(108567/125000)⟩, ⟨33,3,true,(424639/1000000)⟩, ⟨23,2,true,(33173/62500)⟩, ⟨23,5,true,(267393/500000)⟩, ⟨24,9,true,(5491/15625)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
  exact coordinate_bounds p hs hstate32


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-39695288523/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((16194796607/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((71158322673/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-19715304699/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-13931231499/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,1,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-23569120773/250000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((140725991589/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (5,6,8) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: tb7
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht7 (by rfl)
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

def seeds : List Endpoint := [⟨139, false, (66882819009/100000000000)⟩, ⟨345, false, (16068465547/31250000000)⟩, ⟨128, false, (9217785104377/11000000000000)⟩, ⟨259, false, (744573/1000000)⟩, ⟨125, false, (828897605179/1000000000000)⟩, ⟨249, false, (876037/1000000)⟩, ⟨124, false, (34971837731/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (744573/1000000)⟩, ⟨123, false, (651584022603/1000000000000)⟩, ⟨18, false, (375111/500000)⟩, ⟨15, false, (40724675937/62500000000)⟩, ⟨14, false, (375111/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (389190225867/687500000000)⟩, ⟨35, false, (108567/125000)⟩, ⟨34, false, (51283507953/62500000000)⟩, ⟨28, false, (2987549795447/5500000000000)⟩, ⟨12, false, (206741302317/500000000000)⟩, ⟨24, false, (69/100)⟩, ⟨169, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2574396683217/11000000000000)⟩, ⟨156, true, (69691080249/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1280384513/10000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (121367188549/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54889920651/125000000000)⟩, ⟨345, true, (16433/125000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (2674360442211/11000000000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (63088633831/125000000000)⟩, ⟨34, true, (70996677/250000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (66882819009/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((66882819009/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (16068465547/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((16068465547/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (9217785104377/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((9217785104377/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (744573/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((744573/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (828897605179/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((828897605179/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (876037/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((876037/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (34971837731/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((34971837731/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (744573/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((744573/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (651584022603/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((651584022603/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (375111/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((375111/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (40724675937/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((40724675937/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (375111/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((375111/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (389190225867/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((389190225867/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (108567/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((108567/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (51283507953/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((51283507953/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (2987549795447/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((2987549795447/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (206741302317/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((206741302317/500000000000))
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
    floor_seed hs (5,1,8) true (2574396683217/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-2574396683217/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (69691080249/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-69691080249/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (1280384513/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-1280384513/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (121367188549/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-121367188549/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (54889920651/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-54889920651/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (16433/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-16433/125000))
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
    floor_seed hs (0,5,8) false (2674360442211/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-2674360442211/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (63088633831/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-63088633831/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (70996677/250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-70996677/250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,8⟩
def clause : Clause := [[(1,[35, 138]), (-1,[13, 358]), (-1,[38, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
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
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (0,7,4,8,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨0,3,4,1,8⟩
def clause : Clause := [[(1,[34, 18]), (-1,[13, 48]), (-1,[38, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 0 8 2 4 1 9
def clause : Clause := [[(1,[124, 89]), (-1,[149, 28]), (-1,[129, 48]), (-1,[249, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 8 2 6 7 9
def clause : Clause := [[(-1,[267, 89]), (1,[679, 28]), (-1,[279, 68]), (-1,[269, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [46, 43, 23], ⟨125, true, (162691/500000)⟩⟩, ⟨.polynomial 1, [66, 55, 64, 59, 15], ⟨56, true, (15357/125000)⟩⟩, ⟨.polynomial 2, [55, 50, 53, 51, 4], ⟨234, true, (6749/62500)⟩⟩, ⟨.polynomial 3, [53, 43, 50, 49, 6], ⟨246, true, (121531/1000000)⟩⟩, ⟨.polynomial 4, [69, 40, 66, 42, 20], ⟨358, true, (6369/62500)⟩⟩, ⟨.polynomial 5, [69, 0, 67, 40, 20], ⟨138, true, (188681/1000000)⟩⟩, ⟨.polynomial 6, [78, 34, 65, 55, 18], ⟨247, true, (15077/125000)⟩⟩, ⟨.polynomial 7, [73, 38, 68, 43, 8], ⟨48, true, (4073/40000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (4073/40000)⟩, ⟨247, true, (15077/125000)⟩, ⟨138, true, (188681/1000000)⟩, ⟨358, true, (6369/62500)⟩, ⟨246, true, (121531/1000000)⟩, ⟨234, true, (6749/62500)⟩, ⟨56, true, (15357/125000)⟩, ⟨125, true, (162691/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [57, 39, 56, 41, 15], ⟨148, true, (27699/250000)⟩⟩, ⟨.polynomial 9, [79, 36, 65, 58, 21], ⟨129, true, (97559/1000000)⟩⟩, ⟨.polynomial 10, [74, 31, 66, 45, 10], ⟨15, true, (53149/500000)⟩⟩, ⟨.polynomial 10, [75, 32, 67, 46, 22], ⟨139, true, (10911/100000)⟩⟩, ⟨.polynomial 11, [59, 33, 2, 42, 15], ⟨149, true, (24717/250000)⟩⟩, ⟨.polynomial 12, [62, 67, 4, 82, 61, 70, 15], ⟨46, true, (49819/500000)⟩⟩, ⟨.polynomial 13, [48, 61, 34, 11, 2, 10, 20], ⟨369, true, (50237/500000)⟩⟩, ⟨.polynomial 14, [75, 60, 43, 86, 74, 14, 22], ⟨17, true, (14883/125000)⟩⟩]
def state1 : List Endpoint := [⟨17, true, (14883/125000)⟩, ⟨369, true, (50237/500000)⟩, ⟨46, true, (49819/500000)⟩, ⟨149, true, (24717/250000)⟩, ⟨139, true, (10911/100000)⟩, ⟨15, true, (53149/500000)⟩, ⟨129, true, (97559/1000000)⟩, ⟨148, true, (27699/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [45, 61, 42, 15, 44, 62, 23], ⟨167, true, (46997/500000)⟩⟩, ⟨.polynomial 16, [63, 5, 57, 52, 61, 51, 26], ⟨569, true, (24937/200000)⟩⟩, ⟨.polynomial 17, [89, 46, 63, 78, 86, 51, 24], ⟨57, true, (50107/500000)⟩⟩, ⟨.polynomial 18, [88, 5, 15], ⟨24, true, (314169/1000000)⟩⟩, ⟨.polynomial 19, [89, 18, 66], ⟨25, true, (38607/125000)⟩⟩, ⟨.polynomial 20, [80, 2, 53], ⟨45, true, (143107/500000)⟩⟩, ⟨.polynomial 21, [81, 6, 50], ⟨14, true, (38133/125000)⟩⟩, ⟨.polynomial 22, [16, 68, 55], ⟨245, true, (38327/125000)⟩⟩]
def state2 : List Endpoint := [⟨245, true, (38327/125000)⟩, ⟨14, true, (38133/125000)⟩, ⟨45, true, (143107/500000)⟩, ⟨25, true, (38607/125000)⟩, ⟨24, true, (314169/1000000)⟩, ⟨57, true, (50107/500000)⟩, ⟨569, true, (24937/200000)⟩, ⟨167, true, (46997/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [70, 64, 6], ⟨259, true, (62137/200000)⟩⟩, ⟨.polynomial 24, [53, 51, 8], ⟨146, true, (139997/500000)⟩⟩, ⟨.polynomial 25, [94, 43], ⟨78, true, (130857/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [46, 23, 13, 96, 89, 78, 63], ⟨368, true, (393/3125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 69, 82, 97, 87, 21, 53], ⟨467, true, (1527/15625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [43, 1, 83, 92, 18, 64, 51], ⟨156, true, (94787/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [42, 58, 14, 89, 49, 48], ⟨27, false, (142547/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [43, 59, 15, 90, 11, 80], ⟨247, true, (4999/40000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (4999/40000)⟩, ⟨27, false, (142547/250000)⟩, ⟨156, true, (94787/500000)⟩, ⟨467, true, (1527/15625)⟩, ⟨368, true, (393/3125)⟩, ⟨78, true, (130857/1000000)⟩, ⟨146, true, (139997/500000)⟩, ⟨259, true, (62137/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [44, 60, 16, 91, 102, 38], ⟨127, false, (646007/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [45, 61, 17, 92, 95, 69, 27], ⟨378, true, (63959/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [42, 19, 74, 86, 104, 98, 90], ⟨16, true, (14529/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 9, 78, 31, 10, 65, 56], ⟨569, true, (162713/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [41, 60, 75, 4, 106, 13, 92], ⟨17, true, (80269/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [41, 7, 80, 83, 34, 75, 74], ⟨346, true, (14777/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [41, 2, 78, 84, 14, 85], ⟨246, true, (6249/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [42, 3, 79, 85, 45, 72, 26], ⟨146, false, (627549/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, false, (627549/1000000)⟩, ⟨246, true, (6249/50000)⟩, ⟨346, true, (14777/100000)⟩, ⟨17, true, (80269/500000)⟩, ⟨569, true, (162713/1000000)⟩, ⟨16, true, (14529/125000)⟩, ⟨378, true, (63959/500000)⟩, ⟨127, false, (646007/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨146, false, (627549/1000000)⟩, ⟨246, true, (6249/50000)⟩, ⟨346, true, (14777/100000)⟩, ⟨17, true, (80269/500000)⟩, ⟨569, true, (162713/1000000)⟩, ⟨16, true, (14529/125000)⟩, ⟨378, true, (63959/500000)⟩, ⟨127, false, (646007/1000000)⟩, ⟨27, false, (142547/250000)⟩, ⟨156, true, (94787/500000)⟩, ⟨467, true, (1527/15625)⟩, ⟨368, true, (393/3125)⟩, ⟨78, true, (130857/1000000)⟩, ⟨45, true, (143107/500000)⟩, ⟨25, true, (38607/125000)⟩, ⟨167, true, (46997/500000)⟩, ⟨46, true, (49819/500000)⟩, ⟨149, true, (24717/250000)⟩, ⟨48, true, (4073/40000)⟩, ⟨345, false, (16068465547/31250000000)⟩, ⟨128, false, (9217785104377/11000000000000)⟩, ⟨259, false, (744573/1000000)⟩, ⟨249, false, (876037/1000000)⟩, ⟨124, false, (34971837731/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (375111/500000)⟩, ⟨14, false, (375111/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (389190225867/687500000000)⟩, ⟨35, false, (108567/125000)⟩, ⟨34, false, (51283507953/62500000000)⟩, ⟨28, false, (2987549795447/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2574396683217/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1280384513/10000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (121367188549/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54889920651/125000000000)⟩, ⟨345, true, (16433/125000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (63088633831/125000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 18, 19, 23, 26, 27, 32, 41, 42, 43, 45, 46, 47, 50, 52, 53, 54, 55, 56, 57, 61, 62, 64, 65, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 99, 103, 105, 107, 108, 109, 110, 113] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 15, 10, 36, 54, 1], ⟨247, true, (126597/1000000)⟩⟩, ⟨.polynomial 26, [50, 11], ⟨124, true, (348789/500000)⟩⟩, ⟨.polynomial 27, [51, 12], ⟨249, true, (348789/500000)⟩⟩, ⟨.polynomial 28, [65, 19, 5], ⟨34, true, (42551/125000)⟩⟩, ⟨.polynomial 29, [66, 9, 45], ⟨13, true, (37779/125000)⟩⟩, ⟨.polynomial 30, [67, 63, 16], ⟨38, true, (3897/12500)⟩⟩, ⟨.polynomial 31, [67, 9, 42], ⟨14, true, (173269/500000)⟩⟩, ⟨.polynomial 32, [6, 58, 46], ⟨245, true, (312597/1000000)⟩⟩]
def state5 : List Endpoint := [⟨245, true, (312597/1000000)⟩, ⟨14, true, (173269/500000)⟩, ⟨38, true, (3897/12500)⟩, ⟨13, true, (37779/125000)⟩, ⟨34, true, (42551/125000)⟩, ⟨249, true, (348789/500000)⟩, ⟨124, true, (348789/500000)⟩, ⟨247, true, (126597/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 0, [60, 58, 17], ⟨125, true, (187787/500000)⟩⟩, ⟨.polynomial 33, [61, 56, 13], ⟨259, true, (348713/1000000)⟩⟩, ⟨.polynomial 34, [46, 20, 25], ⟨146, true, (142361/500000)⟩⟩, ⟨.polynomial 35, [6, 29, 5, 4, 41], ⟨18, true, (169171/1000000)⟩⟩, ⟨.polynomial 2, [69, 65, 67, 10, 32], ⟨234, true, (108381/1000000)⟩⟩, ⟨.polynomial 3, [5, 60, 10, 65, 34], ⟨246, true, (63087/500000)⟩⟩, ⟨.polynomial 4, [77, 57, 8, 59, 44], ⟨358, true, (107153/1000000)⟩⟩, ⟨.polynomial 5, [10, 0, 9, 57, 44], ⟨138, true, (42309/200000)⟩⟩]
def state6 : List Endpoint := [⟨138, true, (42309/200000)⟩, ⟨358, true, (107153/1000000)⟩, ⟨246, true, (63087/500000)⟩, ⟨234, true, (108381/1000000)⟩, ⟨18, true, (169171/1000000)⟩, ⟨146, true, (142361/500000)⟩, ⟨259, true, (348713/1000000)⟩, ⟨125, true, (187787/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 7, [12, 54, 29, 59, 35], ⟨48, true, (22667/200000)⟩⟩, ⟨.polynomial 8, [15, 55, 70, 57, 41], ⟨148, true, (55639/500000)⟩⟩, ⟨.polynomial 36, [16, 28, 4, 54, 18], ⟨247, true, (31833/250000)⟩⟩, ⟨.polynomial 9, [86, 36, 79, 17, 45], ⟨129, true, (9873/100000)⟩⟩, ⟨.polynomial 11, [17, 52, 0, 57, 41], ⟨149, true, (99461/1000000)⟩⟩, ⟨.polynomial 12, [19, 79, 3, 87, 74, 26, 41], ⟨46, true, (102667/1000000)⟩⟩, ⟨.polynomial 37, [1, 86, 2, 5, 19, 10, 45], ⟨89, true, (89757/500000)⟩⟩, ⟨.polynomial 38, [72, 0, 69, 81, 70, 35, 54], ⟨679, true, (50453/500000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (50453/500000)⟩, ⟨89, true, (89757/500000)⟩, ⟨46, true, (102667/1000000)⟩, ⟨149, true, (99461/1000000)⟩, ⟨129, true, (9873/100000)⟩, ⟨247, true, (31833/250000)⟩, ⟨148, true, (55639/500000)⟩, ⟨48, true, (22667/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [13, 75, 34, 15, 60, 76, 48], ⟨167, true, (13013/125000)⟩⟩, ⟨.polynomial 17, [39, 61, 76, 18, 90, 65, 48], ⟨57, true, (110573/1000000)⟩⟩, ⟨.polynomial 39, [21, 61, 10, 87, 20, 62, 51], ⟨347, true, (1599/15625)⟩⟩, ⟨.polynomial 20, [88, 1, 66], ⟨45, true, (296573/1000000)⟩⟩, ⟨.polynomial 22, [9, 79, 67], ⟨245, true, (78333/250000)⟩⟩, ⟨.polynomial 40, [78, 76, 5], ⟨279, true, (143453/500000)⟩⟩, ⟨.polynomial 24, [66, 40, 5], ⟨146, true, (18427/62500)⟩⟩, ⟨.polynomial 41, [41, 65, 7], ⟨469, true, (145817/500000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (145817/500000)⟩, ⟨146, true, (18427/62500)⟩, ⟨279, true, (143453/500000)⟩, ⟨245, true, (78333/250000)⟩, ⟨45, true, (296573/1000000)⟩, ⟨347, true, (1599/15625)⟩, ⟨57, true, (110573/1000000)⟩, ⟨167, true, (13013/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨469, true, (145817/500000)⟩, ⟨146, true, (18427/62500)⟩, ⟨279, true, (143453/500000)⟩, ⟨245, true, (78333/250000)⟩, ⟨45, true, (296573/1000000)⟩, ⟨347, true, (1599/15625)⟩, ⟨167, true, (13013/125000)⟩, ⟨46, true, (102667/1000000)⟩, ⟨149, true, (99461/1000000)⟩, ⟨247, true, (31833/250000)⟩, ⟨48, true, (22667/200000)⟩, ⟨138, true, (42309/200000)⟩, ⟨246, true, (63087/500000)⟩, ⟨234, true, (108381/1000000)⟩, ⟨259, true, (348713/1000000)⟩, ⟨14, true, (173269/500000)⟩, ⟨38, true, (3897/12500)⟩, ⟨249, true, (348789/500000)⟩, ⟨124, true, (348789/500000)⟩, ⟨17, true, (80269/500000)⟩, ⟨378, true, (63959/500000)⟩, ⟨127, false, (646007/1000000)⟩, ⟨27, false, (142547/250000)⟩, ⟨78, true, (130857/1000000)⟩, ⟨345, false, (16068465547/31250000000)⟩, ⟨259, false, (744573/1000000)⟩, ⟨249, false, (876037/1000000)⟩, ⟨124, false, (34971837731/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (375111/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (389190225867/687500000000)⟩, ⟨35, false, (108567/125000)⟩, ⟨34, false, (51283507953/62500000000)⟩, ⟨28, false, (2987549795447/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2574396683217/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1280384513/10000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (121367188549/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (54889920651/125000000000)⟩, ⟨345, true, (16433/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (63088633831/125000000000)⟩, ⟨28, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 10, 11, 13, 15, 16, 18, 19, 22, 25, 26, 29, 30, 35, 38, 39, 40, 44, 51, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 42, [15, 30], ⟨15, true, (56401/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [23, 52, 60, 66, 17, 56, 21], ⟨368, true, (43/320)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [36, 52, 60, 67, 63, 11, 40], ⟨467, true, (49439/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [34, 1, 61, 65, 2, 48, 39], ⟨156, true, (193941/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [33, 43, 23, 65, 20, 50, 15], ⟨378, true, (134813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [32, 6, 57, 17, 19, 45, 40], ⟨569, true, (5601/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [32, 6, 55, 18, 72, 21, 66], ⟨16, true, (23983/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [33, 44, 9, 16, 73, 22, 67], ⟨17, true, (88017/500000)⟩⟩]
def state9 : List Endpoint := [⟨17, true, (88017/500000)⟩, ⟨16, true, (23983/200000)⟩, ⟨569, true, (5601/31250)⟩, ⟨378, true, (134813/1000000)⟩, ⟨156, true, (193941/1000000)⟩, ⟨467, true, (49439/500000)⟩, ⟨368, true, (43/320)⟩, ⟨15, true, (56401/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [33, 2, 57, 62, 11, 25], ⟨246, true, (63133/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [34, 3, 58, 63, 36, 52, 17], ⟨146, false, (25099/40000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [31, 16, 61, 62, 23, 57, 15], ⟨346, true, (151793/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 17, 8, 50, 29, 2], ⟨247, true, (128639/1000000)⟩⟩, ⟨.polynomial 26, [63, 9], ⟨124, true, (87341/125000)⟩⟩, ⟨.polynomial 27, [64, 10], ⟨249, true, (87341/125000)⟩⟩, ⟨.polynomial 28, [76, 21, 3], ⟨34, true, (17373/50000)⟩⟩, ⟨.polynomial 29, [77, 8, 59], ⟨13, true, (61183/200000)⟩⟩]
def state10 : List Endpoint := [⟨13, true, (61183/200000)⟩, ⟨34, true, (17373/50000)⟩, ⟨249, true, (87341/125000)⟩, ⟨124, true, (87341/125000)⟩, ⟨247, true, (128639/1000000)⟩, ⟨346, true, (151793/1000000)⟩, ⟨146, false, (25099/40000)⟩, ⟨246, true, (63133/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [78, 74, 14], ⟨38, true, (2563/8000)⟩⟩, ⟨.polynomial 31, [78, 9, 56], ⟨14, true, (181017/500000)⟩⟩, ⟨.polynomial 32, [6, 71, 60], ⟨245, true, (314639/1000000)⟩⟩, ⟨.polynomial 0, [73, 71, 15], ⟨125, true, (379941/1000000)⟩⟩, ⟨.polynomial 33, [74, 69, 14], ⟨259, true, (22827/62500)⟩⟩, ⟨.polynomial 34, [60, 18, 27], ⟨146, true, (147991/500000)⟩⟩, ⟨.polynomial 35, [6, 32, 5, 4, 55], ⟨18, true, (22951/125000)⟩⟩, ⟨.polynomial 3, [4, 72, 9, 77, 48], ⟨246, true, (126573/1000000)⟩⟩]
def state11 : List Endpoint := [⟨246, true, (126573/1000000)⟩, ⟨18, true, (22951/125000)⟩, ⟨146, true, (147991/500000)⟩, ⟨259, true, (22827/62500)⟩, ⟨125, true, (379941/1000000)⟩, ⟨245, true, (314639/1000000)⟩, ⟨14, true, (181017/500000)⟩, ⟨38, true, (2563/8000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 4, [87, 70, 7, 72, 57], ⟨358, true, (108533/1000000)⟩⟩, ⟨.polynomial 5, [9, 0, 8, 70, 57], ⟨138, true, (217301/1000000)⟩⟩, ⟨.polynomial 7, [11, 67, 30, 72, 50], ⟨48, true, (29121/250000)⟩⟩, ⟨.polynomial 36, [14, 24, 3, 66, 17], ⟨247, true, (25773/200000)⟩⟩, ⟨.polynomial 9, [94, 36, 88, 15, 57], ⟨129, true, (49473/500000)⟩⟩, ⟨.polynomial 11, [15, 64, 0, 69, 54], ⟨149, true, (6227/62500)⟩⟩, ⟨.polynomial 37, [0, 94, 1, 3, 16, 7, 57], ⟨89, true, (95857/500000)⟩⟩, ⟨.polynomial 38, [82, 0, 33, 89, 80, 54, 65], ⟨679, true, (26087/250000)⟩⟩]
def state12 : List Endpoint := [⟨679, true, (26087/250000)⟩, ⟨89, true, (95857/500000)⟩, ⟨149, true, (6227/62500)⟩, ⟨129, true, (49473/500000)⟩, ⟨247, true, (25773/200000)⟩, ⟨48, true, (29121/250000)⟩, ⟨138, true, (217301/1000000)⟩, ⟨358, true, (108533/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨679, true, (26087/250000)⟩, ⟨149, true, (6227/62500)⟩, ⟨247, true, (25773/200000)⟩, ⟨138, true, (217301/1000000)⟩, ⟨246, true, (126573/1000000)⟩, ⟨146, true, (147991/500000)⟩, ⟨259, true, (22827/62500)⟩, ⟨125, true, (379941/1000000)⟩, ⟨14, true, (181017/500000)⟩, ⟨38, true, (2563/8000)⟩, ⟨249, true, (87341/125000)⟩, ⟨124, true, (87341/125000)⟩, ⟨17, true, (88017/500000)⟩, ⟨378, true, (134813/1000000)⟩, ⟨467, true, (49439/500000)⟩, ⟨27, false, (142547/250000)⟩, ⟨259, false, (744573/1000000)⟩, ⟨249, false, (876037/1000000)⟩, ⟨124, false, (34971837731/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (375111/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (389190225867/687500000000)⟩, ⟨35, false, (108567/125000)⟩, ⟨34, false, (51283507953/62500000000)⟩, ⟨28, false, (2987549795447/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2574396683217/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1280384513/10000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (121367188549/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (16433/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (63088633831/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 2, 4, 6, 8, 10, 11, 12, 14, 15, 18, 19, 24, 27, 29, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 15, [5, 42, 14, 7, 30, 43, 19], ⟨167, true, (53437/500000)⟩⟩, ⟨.polynomial 22, [3, 43, 33], ⟨245, true, (62973/200000)⟩⟩, ⟨.polynomial 40, [42, 40, 2], ⟨279, true, (72587/250000)⟩⟩, ⟨.polynomial 24, [33, 17, 2], ⟨146, true, (4668/15625)⟩⟩, ⟨.polynomial 41, [18, 32, 4], ⟨469, true, (148113/500000)⟩⟩, ⟨.polynomial 42, [13, 26], ⟨15, true, (58923/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [21, 46, 54, 59, 15, 50, 19], ⟨368, true, (27381/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [32, 46, 54, 60, 57, 9, 36], ⟨467, true, (4957/50000)⟩⟩]
def state13 : List Endpoint := [⟨467, true, (4957/50000)⟩, ⟨368, true, (27381/200000)⟩, ⟨15, true, (58923/500000)⟩, ⟨469, true, (148113/500000)⟩, ⟨146, true, (4668/15625)⟩, ⟨279, true, (72587/250000)⟩, ⟨245, true, (62973/200000)⟩, ⟨167, true, (53437/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [30, 1, 55, 59, 2, 43, 35], ⟨156, true, (12333/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [29, 39, 21, 59, 18, 45, 12], ⟨378, true, (68297/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [28, 6, 51, 14, 16, 41, 36], ⟨569, true, (186023/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [28, 6, 49, 15, 65, 19, 60], ⟨16, true, (3039/25000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [29, 40, 9, 14, 66, 20, 61], ⟨17, true, (91083/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [29, 2, 51, 56, 11, 23], ⟨246, true, (126601/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [30, 3, 52, 57, 32, 47, 15], ⟨146, false, (313727/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 14, 7, 45, 26, 1], ⟨247, true, (64583/500000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (64583/500000)⟩, ⟨146, false, (313727/500000)⟩, ⟨246, true, (126601/1000000)⟩, ⟨17, true, (91083/500000)⟩, ⟨16, true, (3039/25000)⟩, ⟨569, true, (186023/1000000)⟩, ⟨378, true, (68297/500000)⟩, ⟨156, true, (12333/62500)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 26, [56, 8], ⟨124, true, (69899/100000)⟩⟩, ⟨.polynomial 27, [57, 9], ⟨249, true, (69899/100000)⟩⟩, ⟨.polynomial 29, [69, 6, 52], ⟨13, true, (7689/25000)⟩⟩, ⟨.polynomial 30, [70, 66, 12], ⟨38, true, (64581/200000)⟩⟩, ⟨.polynomial 31, [70, 7, 50], ⟨14, true, (184083/500000)⟩⟩, ⟨.polynomial 32, [5, 63, 53], ⟨245, true, (157583/500000)⟩⟩, ⟨.polynomial 0, [65, 63, 13], ⟨125, true, (11979/31250)⟩⟩, ⟨.polynomial 33, [66, 61, 12], ⟨259, true, (372023/1000000)⟩⟩]
def state15 : List Endpoint := [⟨259, true, (372023/1000000)⟩, ⟨125, true, (11979/31250)⟩, ⟨245, true, (157583/500000)⟩, ⟨14, true, (184083/500000)⟩, ⟨38, true, (64581/200000)⟩, ⟨13, true, (7689/25000)⟩, ⟨249, true, (69899/100000)⟩, ⟨124, true, (69899/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 34, [54, 16, 23], ⟨146, true, (149507/500000)⟩⟩, ⟨.polynomial 43, [17, 53, 25], ⟨469, true, (37061/125000)⟩⟩, ⟨.polynomial 3, [4, 64, 8, 69, 42], ⟨246, true, (126671/1000000)⟩⟩, ⟨.polynomial 4, [79, 63, 7, 64, 51], ⟨358, true, (54469/500000)⟩⟩, ⟨.polynomial 5, [9, 0, 8, 63, 51], ⟨138, true, (27383/125000)⟩⟩, ⟨.polynomial 36, [12, 21, 2, 59, 14], ⟨247, true, (129217/1000000)⟩⟩, ⟨.polynomial 9, [84, 31, 79, 13, 50], ⟨129, true, (98999/1000000)⟩⟩, ⟨.polynomial 11, [13, 57, 0, 62, 47], ⟨149, true, (99671/1000000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (99671/1000000)⟩, ⟨129, true, (98999/1000000)⟩, ⟨247, true, (129217/1000000)⟩, ⟨138, true, (27383/125000)⟩, ⟨358, true, (54469/500000)⟩, ⟨246, true, (126671/1000000)⟩, ⟨469, true, (37061/125000)⟩, ⟨146, true, (149507/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨149, true, (99671/1000000)⟩, ⟨247, true, (129217/1000000)⟩, ⟨138, true, (27383/125000)⟩, ⟨246, true, (126671/1000000)⟩, ⟨469, true, (37061/125000)⟩, ⟨146, true, (149507/500000)⟩, ⟨259, true, (372023/1000000)⟩, ⟨125, true, (11979/31250)⟩, ⟨14, true, (184083/500000)⟩, ⟨38, true, (64581/200000)⟩, ⟨249, true, (69899/100000)⟩, ⟨124, true, (69899/100000)⟩, ⟨17, true, (91083/500000)⟩, ⟨378, true, (68297/500000)⟩, ⟨467, true, (4957/50000)⟩, ⟨27, false, (142547/250000)⟩, ⟨259, false, (744573/1000000)⟩, ⟨249, false, (876037/1000000)⟩, ⟨124, false, (34971837731/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (375111/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (389190225867/687500000000)⟩, ⟨35, false, (108567/125000)⟩, ⟨34, false, (51283507953/62500000000)⟩, ⟨28, false, (2987549795447/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2574396683217/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1280384513/10000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (121367188549/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (16433/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (63088633831/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 2, 3, 5, 6, 7, 8, 9, 11, 12, 14, 15, 19, 22, 24, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [5, 42, 14, 7, 30, 43, 19], ⟨167, true, (107913/1000000)⟩⟩, ⟨.polynomial 44, [15, 7, 29, 44, 5, 43, 20], ⟨679, true, (26487/250000)⟩⟩, ⟨.polynomial 22, [3, 44, 34], ⟨245, true, (315217/1000000)⟩⟩, ⟨.polynomial 40, [43, 41, 1], ⟨279, true, (72987/250000)⟩⟩, ⟨.polynomial 24, [34, 18, 3], ⟨146, true, (300053/1000000)⟩⟩, ⟨.polynomial 41, [19, 33, 3], ⟨469, true, (37261/125000)⟩⟩, ⟨.polynomial 42, [14, 27], ⟨15, true, (59921/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [22, 47, 55, 60, 16, 51, 20], ⟨368, true, (17201/125000)⟩⟩]
def state17 : List Endpoint := [⟨368, true, (17201/125000)⟩, ⟨15, true, (59921/500000)⟩, ⟨469, true, (37261/125000)⟩, ⟨146, true, (300053/1000000)⟩, ⟨279, true, (72987/250000)⟩, ⟨245, true, (315217/1000000)⟩, ⟨679, true, (26487/250000)⟩, ⟨167, true, (107913/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [33, 47, 55, 61, 58, 9, 37], ⟨467, true, (62/625)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [31, 1, 56, 60, 2, 44, 36], ⟨156, true, (49667/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [30, 40, 22, 60, 19, 46, 12], ⟨378, true, (137127/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [29, 6, 52, 14, 17, 42, 37], ⟨569, true, (94379/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [29, 6, 50, 15, 66, 20, 61], ⟨16, true, (122211/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [30, 41, 9, 14, 67, 21, 62], ⟨17, true, (184701/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [30, 2, 52, 57, 11, 24], ⟨246, true, (63339/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [31, 3, 53, 58, 33, 48, 15], ⟨146, false, (627449/1000000)⟩⟩]
def state18 : List Endpoint := [⟨146, false, (627449/1000000)⟩, ⟨246, true, (63339/500000)⟩, ⟨17, true, (184701/1000000)⟩, ⟨16, true, (122211/1000000)⟩, ⟨569, true, (94379/500000)⟩, ⟨378, true, (137127/1000000)⟩, ⟨156, true, (49667/250000)⟩, ⟨467, true, (62/625)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 15, 7, 46, 27, 1], ⟨247, true, (64643/500000)⟩⟩, ⟨.polynomial 26, [57, 8], ⟨124, true, (13981/20000)⟩⟩, ⟨.polynomial 27, [58, 9], ⟨249, true, (13981/20000)⟩⟩, ⟨.polynomial 29, [70, 6, 53], ⟨13, true, (308211/1000000)⟩⟩, ⟨.polynomial 30, [71, 67, 12], ⟨38, true, (40451/125000)⟩⟩, ⟨.polynomial 31, [71, 7, 51], ⟨14, true, (370701/1000000)⟩⟩, ⟨.polynomial 32, [5, 64, 54], ⟨245, true, (157643/500000)⟩⟩, ⟨.polynomial 0, [66, 64, 13], ⟨125, true, (96167/250000)⟩⟩]
def state19 : List Endpoint := [⟨125, true, (96167/250000)⟩, ⟨245, true, (157643/500000)⟩, ⟨14, true, (370701/1000000)⟩, ⟨38, true, (40451/125000)⟩, ⟨13, true, (308211/1000000)⟩, ⟨249, true, (13981/20000)⟩, ⟨124, true, (13981/20000)⟩, ⟨247, true, (64643/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 33, [67, 62, 12], ⟨259, true, (187379/500000)⟩⟩, ⟨.polynomial 34, [55, 16, 24], ⟨146, true, (300113/1000000)⟩⟩, ⟨.polynomial 43, [17, 54, 24], ⟨469, true, (74537/250000)⟩⟩, ⟨.polynomial 3, [4, 65, 8, 70, 43], ⟨246, true, (63347/500000)⟩⟩, ⟨.polynomial 4, [80, 64, 7, 65, 52], ⟨358, true, (109051/1000000)⟩⟩, ⟨.polynomial 5, [9, 0, 8, 64, 52], ⟨138, true, (219579/1000000)⟩⟩, ⟨.polynomial 36, [12, 21, 2, 60, 14], ⟨247, true, (64649/500000)⟩⟩, ⟨.polynomial 9, [85, 31, 80, 13, 51], ⟨129, true, (24753/250000)⟩⟩]
def state20 : List Endpoint := [⟨129, true, (24753/250000)⟩, ⟨247, true, (64649/500000)⟩, ⟨138, true, (219579/1000000)⟩, ⟨358, true, (109051/1000000)⟩, ⟨246, true, (63347/500000)⟩, ⟨469, true, (74537/250000)⟩, ⟨146, true, (300113/1000000)⟩, ⟨259, true, (187379/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨129, true, (24753/250000)⟩, ⟨247, true, (64649/500000)⟩, ⟨138, true, (219579/1000000)⟩, ⟨246, true, (63347/500000)⟩, ⟨469, true, (74537/250000)⟩, ⟨146, true, (300113/1000000)⟩, ⟨259, true, (187379/500000)⟩, ⟨125, true, (96167/250000)⟩, ⟨14, true, (370701/1000000)⟩, ⟨38, true, (40451/125000)⟩, ⟨249, true, (13981/20000)⟩, ⟨124, true, (13981/20000)⟩, ⟨17, true, (184701/1000000)⟩, ⟨378, true, (137127/1000000)⟩, ⟨467, true, (62/625)⟩, ⟨27, false, (142547/250000)⟩, ⟨259, false, (744573/1000000)⟩, ⟨249, false, (876037/1000000)⟩, ⟨124, false, (34971837731/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (375111/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (389190225867/687500000000)⟩, ⟨35, false, (108567/125000)⟩, ⟨34, false, (51283507953/62500000000)⟩, ⟨28, false, (2987549795447/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2574396683217/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1280384513/10000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (121367188549/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (16433/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (63088633831/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 13, 14, 18, 21, 23, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 11, [10, 26, 0, 31, 16], ⟨149, true, (623/6250)⟩⟩, ⟨.polynomial 15, [6, 43, 15, 8, 31, 44, 20], ⟨167, true, (108287/1000000)⟩⟩, ⟨.polynomial 44, [16, 8, 30, 45, 6, 44, 21], ⟨679, true, (53299/500000)⟩⟩, ⟨.polynomial 22, [4, 45, 35], ⟨245, true, (157649/500000)⟩⟩, ⟨.polynomial 40, [44, 42, 1], ⟨279, true, (146299/500000)⟩⟩, ⟨.polynomial 24, [35, 19, 3], ⟨146, true, (300487/1000000)⟩⟩, ⟨.polynomial 41, [20, 34, 3], ⟨469, true, (149399/500000)⟩⟩, ⟨.polynomial 42, [15, 28], ⟨15, true, (30167/250000)⟩⟩]
def state21 : List Endpoint := [⟨15, true, (30167/250000)⟩, ⟨469, true, (149399/500000)⟩, ⟨146, true, (300487/1000000)⟩, ⟨279, true, (146299/500000)⟩, ⟨245, true, (157649/500000)⟩, ⟨679, true, (53299/500000)⟩, ⟨167, true, (108287/1000000)⟩, ⟨149, true, (623/6250)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [23, 48, 56, 61, 17, 52, 21], ⟨368, true, (13781/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [34, 48, 56, 62, 59, 10, 38], ⟨467, true, (49607/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [32, 1, 57, 61, 2, 45, 37], ⟨156, true, (199223/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [31, 41, 23, 61, 20, 47, 13], ⟨378, true, (68639/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [30, 6, 53, 15, 18, 43, 38], ⟨569, true, (189837/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [30, 6, 51, 16, 67, 21, 62], ⟨16, true, (1531/12500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [31, 42, 9, 15, 68, 22, 63], ⟨17, true, (23219/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [31, 2, 53, 58, 11, 25], ⟨246, true, (25339/200000)⟩⟩]
def state22 : List Endpoint := [⟨246, true, (25339/200000)⟩, ⟨17, true, (23219/125000)⟩, ⟨16, true, (1531/12500)⟩, ⟨569, true, (189837/1000000)⟩, ⟨378, true, (68639/500000)⟩, ⟨156, true, (199223/1000000)⟩, ⟨467, true, (49607/500000)⟩, ⟨368, true, (13781/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [32, 3, 54, 59, 34, 49, 15], ⟨146, false, (78431/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 15, 7, 47, 28, 1], ⟨247, true, (64657/500000)⟩⟩, ⟨.polynomial 26, [58, 8], ⟨124, true, (87383/125000)⟩⟩, ⟨.polynomial 27, [59, 9], ⟨249, true, (87383/125000)⟩⟩, ⟨.polynomial 29, [71, 6, 54], ⟨13, true, (964/3125)⟩⟩, ⟨.polynomial 30, [72, 68, 12], ⟨38, true, (32381/100000)⟩⟩, ⟨.polynomial 31, [72, 7, 52], ⟨14, true, (46469/125000)⟩⟩, ⟨.polynomial 32, [5, 65, 55], ⟨245, true, (157657/500000)⟩⟩]
def state23 : List Endpoint := [⟨245, true, (157657/500000)⟩, ⟨14, true, (46469/125000)⟩, ⟨38, true, (32381/100000)⟩, ⟨13, true, (964/3125)⟩, ⟨249, true, (87383/125000)⟩, ⟨124, true, (87383/125000)⟩, ⟨247, true, (64657/500000)⟩, ⟨146, false, (78431/125000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 0, [67, 65, 13], ⟨125, true, (385223/1000000)⟩⟩, ⟨.polynomial 33, [68, 63, 12], ⟨259, true, (375837/1000000)⟩⟩, ⟨.polynomial 34, [56, 16, 24], ⟨146, true, (300501/1000000)⟩⟩, ⟨.polynomial 43, [17, 55, 24], ⟨469, true, (74703/250000)⟩⟩, ⟨.polynomial 3, [4, 66, 8, 71, 44], ⟨246, true, (126699/1000000)⟩⟩, ⟨.polynomial 4, [81, 65, 7, 66, 53], ⟨358, true, (109083/1000000)⟩⟩, ⟨.polynomial 5, [9, 0, 8, 65, 53], ⟨138, true, (219737/1000000)⟩⟩, ⟨.polynomial 36, [12, 21, 2, 61, 14], ⟨247, true, (129317/1000000)⟩⟩]
def state24 : List Endpoint := [⟨247, true, (129317/1000000)⟩, ⟨138, true, (219737/1000000)⟩, ⟨358, true, (109083/1000000)⟩, ⟨246, true, (126699/1000000)⟩, ⟨469, true, (74703/250000)⟩, ⟨146, true, (300501/1000000)⟩, ⟨259, true, (375837/1000000)⟩, ⟨125, true, (385223/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 9, [86, 31, 81, 13, 52], ⟨129, true, (49507/500000)⟩⟩, ⟨.polynomial 11, [13, 59, 0, 64, 49], ⟨149, true, (49841/500000)⟩⟩, ⟨.polynomial 15, [7, 76, 24, 9, 64, 77, 53], ⟨167, true, (108427/1000000)⟩⟩, ⟨.polynomial 44, [25, 9, 63, 78, 7, 77, 54], ⟨679, true, (2137/20000)⟩⟩, ⟨.polynomial 22, [4, 78, 68], ⟨245, true, (315317/1000000)⟩⟩, ⟨.polynomial 40, [77, 75, 1], ⟨279, true, (5857/20000)⟩⟩, ⟨.polynomial 24, [68, 28, 3], ⟨146, true, (300641/1000000)⟩⟩, ⟨.polynomial 41, [29, 67, 3], ⟨469, true, (37383/125000)⟩⟩]
def state25 : List Endpoint := [⟨469, true, (37383/125000)⟩, ⟨146, true, (300641/1000000)⟩, ⟨279, true, (5857/20000)⟩, ⟨245, true, (315317/1000000)⟩, ⟨679, true, (2137/20000)⟩, ⟨167, true, (108427/1000000)⟩, ⟨149, true, (49841/500000)⟩, ⟨129, true, (49507/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨469, true, (37383/125000)⟩, ⟨146, true, (300641/1000000)⟩, ⟨279, true, (5857/20000)⟩, ⟨245, true, (315317/1000000)⟩, ⟨679, true, (2137/20000)⟩, ⟨167, true, (108427/1000000)⟩, ⟨149, true, (49841/500000)⟩, ⟨247, true, (129317/1000000)⟩, ⟨138, true, (219737/1000000)⟩, ⟨246, true, (126699/1000000)⟩, ⟨259, true, (375837/1000000)⟩, ⟨14, true, (46469/125000)⟩, ⟨38, true, (32381/100000)⟩, ⟨249, true, (87383/125000)⟩, ⟨146, false, (78431/125000)⟩, ⟨17, true, (23219/125000)⟩, ⟨378, true, (68639/500000)⟩, ⟨27, false, (142547/250000)⟩, ⟨259, false, (744573/1000000)⟩, ⟨249, false, (876037/1000000)⟩, ⟨124, false, (34971837731/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (375111/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (389190225867/687500000000)⟩, ⟨35, false, (108567/125000)⟩, ⟨34, false, (51283507953/62500000000)⟩, ⟨28, false, (2987549795447/5500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2574396683217/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1280384513/10000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (121367188549/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (16433/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (63088633831/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 14, 17, 18, 20, 23, 25, 28, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 42, [11, 23], ⟨15, true, (12101/100000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [18, 43, 51, 56, 13, 47, 17], ⟨368, true, (137867/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [29, 43, 51, 57, 54, 9, 33], ⟨467, true, (99217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [27, 1, 52, 56, 2, 40, 32], ⟨156, true, (49863/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [26, 36, 19, 56, 16, 42, 12], ⟨378, true, (68661/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [25, 6, 48, 14, 15, 38, 33], ⟨569, true, (95129/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [25, 6, 46, 15, 62, 17, 57], ⟨16, true, (3831/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [26, 37, 9, 14, 63, 18, 58], ⟨17, true, (186183/1000000)⟩⟩]
def state26 : List Endpoint := [⟨17, true, (186183/1000000)⟩, ⟨16, true, (3831/31250)⟩, ⟨569, true, (95129/500000)⟩, ⟨378, true, (68661/500000)⟩, ⟨156, true, (49863/250000)⟩, ⟨467, true, (99217/1000000)⟩, ⟨368, true, (137867/1000000)⟩, ⟨15, true, (12101/100000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [26, 2, 48, 53, 11, 21], ⟨246, true, (1267/10000)⟩⟩, ⟨.polynomial 26, [51, 6], ⟨124, true, (699067/1000000)⟩⟩, ⟨.polynomial 27, [52, 7], ⟨249, true, (699067/1000000)⟩⟩, ⟨.polynomial 29, [64, 4, 47], ⟨13, true, (19287/62500)⟩⟩, ⟨.polynomial 30, [65, 61, 10], ⟨38, true, (323867/1000000)⟩⟩, ⟨.polynomial 31, [65, 5, 45], ⟨14, true, (372183/1000000)⟩⟩, ⟨.polynomial 0, [59, 57, 10], ⟨125, true, (96363/250000)⟩⟩, ⟨.polynomial 33, [60, 55, 9], ⟨259, true, (188129/500000)⟩⟩]
def state27 : List Endpoint := [⟨259, true, (188129/500000)⟩, ⟨125, true, (96363/250000)⟩, ⟨14, true, (372183/1000000)⟩, ⟨38, true, (323867/1000000)⟩, ⟨13, true, (19287/62500)⟩, ⟨249, true, (699067/1000000)⟩, ⟨124, true, (699067/1000000)⟩, ⟨246, true, (1267/10000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 34, [48, 13, 21], ⟨146, true, (75161/250000)⟩⟩, ⟨.polynomial 43, [14, 47, 21], ⟨469, true, (299067/1000000)⟩⟩, ⟨.polynomial 4, [72, 56, 5, 57, 44], ⟨358, true, (109093/1000000)⟩⟩, ⟨.polynomial 5, [7, 0, 6, 56, 44], ⟨138, true, (109893/500000)⟩⟩, ⟨.polynomial 36, [10, 17, 11, 52, 34], ⟨247, true, (129321/1000000)⟩⟩, ⟨.polynomial 9, [77, 27, 72, 11, 43], ⟨129, true, (19803/200000)⟩⟩, ⟨.polynomial 11, [11, 50, 0, 55, 40], ⟨149, true, (99683/1000000)⟩⟩, ⟨.polynomial 15, [6, 67, 20, 8, 55, 68, 44], ⟨167, true, (108481/1000000)⟩⟩]
def state28 : List Endpoint := [⟨167, true, (108481/1000000)⟩, ⟨149, true, (99683/1000000)⟩, ⟨129, true, (19803/200000)⟩, ⟨247, true, (129321/1000000)⟩, ⟨138, true, (109893/500000)⟩, ⟨358, true, (109093/1000000)⟩, ⟨469, true, (299067/1000000)⟩, ⟨146, true, (75161/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 44, [21, 8, 54, 69, 6, 68, 45], ⟨679, true, (53473/500000)⟩⟩, ⟨.polynomial 40, [67, 65, 0], ⟨279, true, (146473/500000)⟩⟩, ⟨.polynomial 24, [58, 23, 2], ⟨146, true, (150349/500000)⟩⟩, ⟨.polynomial 41, [24, 57, 2], ⟨469, true, (299163/1000000)⟩⟩, ⟨.polynomial 42, [14, 51], ⟨15, true, (2423/20000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [46, 71, 79, 84, 16, 75, 24], ⟨368, true, (34471/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [57, 71, 79, 85, 82, 9, 61], ⟨467, true, (49609/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [55, 1, 80, 84, 2, 68, 60], ⟨156, true, (99773/500000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (99773/500000)⟩, ⟨467, true, (49609/500000)⟩, ⟨368, true, (34471/250000)⟩, ⟨15, true, (2423/20000)⟩, ⟨469, true, (299163/1000000)⟩, ⟨146, true, (150349/500000)⟩, ⟨279, true, (146473/500000)⟩, ⟨679, true, (53473/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨156, true, (99773/500000)⟩, ⟨467, true, (49609/500000)⟩, ⟨368, true, (34471/250000)⟩, ⟨469, true, (299163/1000000)⟩, ⟨146, true, (150349/500000)⟩, ⟨279, true, (146473/500000)⟩, ⟨679, true, (53473/500000)⟩, ⟨167, true, (108481/1000000)⟩, ⟨149, true, (99683/1000000)⟩, ⟨247, true, (129321/1000000)⟩, ⟨138, true, (109893/500000)⟩, ⟨259, true, (188129/500000)⟩, ⟨14, true, (372183/1000000)⟩, ⟨38, true, (323867/1000000)⟩, ⟨124, true, (699067/1000000)⟩, ⟨246, true, (1267/10000)⟩, ⟨17, true, (186183/1000000)⟩, ⟨27, false, (142547/250000)⟩, ⟨259, false, (744573/1000000)⟩, ⟨249, false, (876037/1000000)⟩, ⟨124, false, (34971837731/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (375111/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (389190225867/687500000000)⟩, ⟨35, false, (108567/125000)⟩, ⟨34, false, (51283507953/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2574396683217/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (1280384513/10000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (121367188549/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (16433/125000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (63088633831/125000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 12, 16, 18, 19, 22, 23, 24, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [22, 30, 16, 49, 13, 36, 10], ⟨378, true, (27467/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [21, 5, 41, 16, 12, 32, 28], ⟨569, true, (190421/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [21, 5, 40, 17, 55, 14, 50], ⟨16, true, (61319/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [22, 32, 8, 12, 56, 15, 51], ⟨17, true, (93179/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [22, 2, 42, 46, 24, 37, 12], ⟨146, false, (627447/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 12, 6, 35, 19, 20], ⟨247, true, (64661/500000)⟩⟩, ⟨.polynomial 27, [45, 7], ⟨249, true, (174767/250000)⟩⟩, ⟨.polynomial 29, [57, 4, 41], ⟨13, true, (154319/500000)⟩⟩]
def state30 : List Endpoint := [⟨13, true, (154319/500000)⟩, ⟨249, true, (174767/250000)⟩, ⟨247, true, (64661/500000)⟩, ⟨146, false, (627447/1000000)⟩, ⟨17, true, (93179/500000)⟩, ⟨16, true, (61319/500000)⟩, ⟨569, true, (190421/1000000)⟩, ⟨378, true, (27467/200000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 30, [58, 54, 10], ⟨38, true, (80971/250000)⟩⟩, ⟨.polynomial 31, [58, 5, 39], ⟨14, true, (186179/500000)⟩⟩, ⟨.polynomial 32, [4, 51, 42], ⟨245, true, (157661/500000)⟩⟩, ⟨.polynomial 0, [53, 51, 11], ⟨125, true, (192773/500000)⟩⟩, ⟨.polynomial 33, [54, 50, 10], ⟨259, true, (376421/1000000)⟩⟩, ⟨.polynomial 34, [43, 14, 20], ⟨146, true, (300699/1000000)⟩⟩, ⟨.polynomial 43, [15, 43, 20], ⟨469, true, (74791/250000)⟩⟩, ⟨.polynomial 3, [4, 53, 8, 57, 33], ⟨246, true, (126701/1000000)⟩⟩]
def state31 : List Endpoint := [⟨246, true, (126701/1000000)⟩, ⟨469, true, (74791/250000)⟩, ⟨146, true, (300699/1000000)⟩, ⟨259, true, (376421/1000000)⟩, ⟨125, true, (192773/500000)⟩, ⟨245, true, (157661/500000)⟩, ⟨14, true, (186179/500000)⟩, ⟨38, true, (80971/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 4, [67, 52, 7, 53, 42], ⟨358, true, (21819/200000)⟩⟩, ⟨.polynomial 5, [9, 0, 8, 52, 42], ⟨138, true, (109901/500000)⟩⟩, ⟨.polynomial 15, [4, 59, 19, 6, 48, 60, 39], ⟨167, true, (108503/1000000)⟩⟩, ⟨.polynomial 44, [20, 6, 48, 61, 4, 60, 40], ⟨679, true, (13373/125000)⟩⟩, ⟨.polynomial 40, [59, 58, 0], ⟨279, true, (36623/125000)⟩⟩, ⟨.polynomial 24, [51, 22, 2], ⟨146, true, (300721/1000000)⟩⟩, ⟨.polynomial 41, [23, 51, 2], ⟨469, true, (149601/500000)⟩⟩, ⟨.polynomial 42, [13, 46], ⟨15, true, (121207/1000000)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (121207/1000000)⟩, ⟨469, true, (149601/500000)⟩, ⟨146, true, (300721/1000000)⟩, ⟨279, true, (36623/125000)⟩, ⟨679, true, (13373/125000)⟩, ⟨167, true, (108503/1000000)⟩, ⟨138, true, (109901/500000)⟩, ⟨358, true, (21819/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨15, true, (121207/1000000)⟩, ⟨469, true, (149601/500000)⟩, ⟨146, true, (300721/1000000)⟩, ⟨279, true, (36623/125000)⟩, ⟨138, true, (109901/500000)⟩, ⟨246, true, (126701/1000000)⟩, ⟨259, true, (376421/1000000)⟩, ⟨14, true, (186179/500000)⟩, ⟨38, true, (80971/250000)⟩, ⟨249, true, (174767/250000)⟩, ⟨247, true, (64661/500000)⟩, ⟨17, true, (93179/500000)⟩, ⟨378, true, (27467/200000)⟩, ⟨467, true, (49609/500000)⟩, ⟨27, false, (142547/250000)⟩, ⟨249, false, (876037/1000000)⟩, ⟨124, false, (34971837731/40000000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (375111/500000)⟩, ⟨38, false, (389190225867/687500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2574396683217/11000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨135, true, (121367188549/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 6, 8, 11, 14, 15, 17, 18, 20, 23, 25, 41, 43, 44, 45, 46, 48, 51, 52, 53, 54, 55, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [14, 28, 36, 40, 8, 32, 12], ⟨368, true, (137889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [20, 0, 36, 40, 1, 26, 22], ⟨156, true, (39917/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [20, 25, 13, 40, 10, 28, 6], ⟨378, true, (137339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [19, 5, 32, 8, 9, 27, 23], ⟨569, true, (47621/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [19, 26, 7, 14, 45, 11, 41], ⟨17, true, (186429/1000000)⟩⟩, ⟨.polynomial 30, [44, 40, 4], ⟨38, true, (323889/1000000)⟩⟩, ⟨.polynomial 31, [44, 1, 29], ⟨14, true, (372429/1000000)⟩⟩, ⟨.polynomial 0, [38, 36, 5], ⟨125, true, (77117/200000)⟩⟩]
def state33 : List Endpoint := [⟨125, true, (77117/200000)⟩, ⟨14, true, (372429/1000000)⟩, ⟨38, true, (323889/1000000)⟩, ⟨17, true, (186429/1000000)⟩, ⟨569, true, (47621/250000)⟩, ⟨378, true, (137339/1000000)⟩, ⟨156, true, (39917/200000)⟩, ⟨368, true, (137889/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [39, 35, 4], ⟨259, true, (94121/250000)⟩⟩, ⟨.polynomial 15, [11, 39, 22, 1, 32, 40, 26], ⟨167, true, (108511/1000000)⟩⟩, ⟨.polynomial 44, [23, 1, 32, 41, 11, 40, 27], ⟨679, true, (53499/500000)⟩⟩, ⟨.polynomial 40, [39, 38, 0], ⟨279, true, (146499/500000)⟩⟩, ⟨.polynomial 24, [35, 25, 2], ⟨146, true, (300729/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [27, 41, 49, 53, 7, 45, 10], ⟨368, true, (13789/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [30, 1, 43, 19, 5, 38, 34], ⟨569, true, (190509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [30, 37, 3, 25, 56, 8, 52], ⟨17, true, (186457/1000000)⟩⟩]
def state34 : List Endpoint := [⟨17, true, (186457/1000000)⟩, ⟨569, true, (190509/1000000)⟩, ⟨368, true, (13789/100000)⟩, ⟨146, true, (300729/1000000)⟩, ⟨279, true, (146499/500000)⟩, ⟨679, true, (53499/500000)⟩, ⟨167, true, (108511/1000000)⟩, ⟨259, true, (94121/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨17, true, (186457/1000000)⟩, ⟨569, true, (190509/1000000)⟩, ⟨368, true, (13789/100000)⟩, ⟨249, true, (174767/250000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 25, 36, 39, 42, 43, 47, 49, 50, 51, 54, 55, 58] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 30, [13, 11, 2], ⟨38, true, (32389/100000)⟩⟩, ⟨.polynomial 31, [13, 1, 6], ⟨14, true, (372457/1000000)⟩⟩, ⟨.polynomial 33, [10, 9, 3], ⟨259, true, (376509/1000000)⟩⟩]
def state35 : List Endpoint := [⟨259, true, (376509/1000000)⟩, ⟨14, true, (372457/1000000)⟩, ⟨38, true, (32389/100000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-32389/100000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-372457/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-174767/250000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-376509/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
def factor20 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (2,4,5,6) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [((551/1000),[]), (-1,[3, 4]), (1,[1, 3]), (1,[4, 7]), (-1,[1, 7]), (-1,[6])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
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
  · have he := hb (⟨38, true, (32389/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((32389/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (372457/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((372457/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (174767/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((174767/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (376509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((376509/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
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
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (2,4,5,6) [7] false (by decide +kernel)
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

def terminalBox : Box := [((125103/1000000),(502457/1000000)), ((31007/250000),(274303/500000)), ((265469/500000),(216853/250000)), ((212331/500000),(216853/250000)), ((483003/1000000),(216853/250000)), ((535519/1000000),(874897/1000000)), ((54257/250000),(299849/500000)), ((125103/1000000),(453337/1000000)), ((105021/250000),(220/251)), ((88399/250000),(389399/500000)), ((727931/1000000),1), ((41519/250000),(31657/55000)), ((31007/250000),(98197/200000)), ((91591/125000),1)]

def box0 : Box := [((124903/1000000),(251327/500000)), ((123963/1000000),(13743/25000)), ((33173/62500),(433889/500000)), ((424639/1000000),(108567/125000)), ((3859/8000),(108567/125000)), ((267393/500000),(875111/1000000)), ((216879/1000000),(602983/1000000)), ((124889/1000000),(227219/500000)), ((83987/200000),(220/251)), ((5491/15625),(780037/1000000)), ((725127/1000000),1), ((20647/125000),(31657/55000)), ((123963/1000000),(492027/1000000)), ((182821/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(124903/1000000)⟩, ⟨1,11,true,(20647/125000)⟩, ⟨2,0,false,(251327/500000)⟩, ⟨3,1,false,(13743/25000)⟩, ⟨4,13,true,(182821/250000)⟩, ⟨5,4,true,(3859/8000)⟩, ⟨5,12,false,(492027/1000000)⟩, ⟨6,2,false,(433889/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((124903/1000000),(251327/500000)), ((123963/1000000),(13743/25000)), ((33173/62500),(433889/500000)), ((424639/1000000),(108567/125000)), ((3859/8000),(433889/500000)), ((267393/500000),(875097/1000000)), ((216963/1000000),(120269/200000)), ((125031/1000000),(453629/1000000)), ((83987/200000),(220/251)), ((5491/15625),(389671/500000)), ((363541/500000),1), ((20647/125000),(31657/55000)), ((123963/1000000),(492027/1000000)), ((182821/250000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(363541/500000)⟩, ⟨7,5,false,(875097/1000000)⟩, ⟨8,7,true,(125031/1000000)⟩, ⟨9,9,false,(389671/500000)⟩, ⟨10,7,false,(453629/1000000)⟩, ⟨11,6,true,(216963/1000000)⟩, ⟨12,6,false,(120269/200000)⟩, ⟨13,4,false,(433889/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((125031/1000000),(251327/500000)), ((12401/100000),(13743/25000)), ((530881/1000000),(433889/500000)), ((212331/500000),(433889/500000)), ((3859/8000),(433889/500000)), ((267393/500000),(874969/1000000)), ((216963/1000000),(120269/200000)), ((125031/1000000),(453629/1000000)), ((420019/1000000),(220/251)), ((5491/15625),(389671/500000)), ((363541/500000),1), ((20647/125000),(31657/55000)), ((12401/100000),(492027/1000000)), ((182821/250000),1)]
def cutGroup2 : List Cut := [⟨14,0,true,(125031/1000000)⟩, ⟨15,5,false,(874969/1000000)⟩, ⟨16,12,true,(12401/100000)⟩, ⟨17,1,true,(12401/100000)⟩, ⟨18,8,true,(420019/1000000)⟩, ⟨19,3,false,(433889/500000)⟩, ⟨20,3,true,(212331/500000)⟩, ⟨21,2,true,(530881/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125031/1000000),(31407/62500)), ((12401/100000),(54891/100000)), ((530881/1000000),(433889/500000)), ((212331/500000),(433889/500000)), ((30177/62500),(433889/500000)), ((535281/1000000),(874969/1000000)), ((216963/1000000),(601021/1000000)), ((125031/1000000),(453629/1000000)), ((420019/1000000),(220/251)), ((44083/125000),(389671/500000)), ((363541/500000),1), ((165923/1000000),(31657/55000)), ((12401/100000),(492027/1000000)), ((146467/200000),1)]
def cutGroup3 : List Cut := [⟨21,5,true,(535281/1000000)⟩, ⟨22,9,true,(44083/125000)⟩, ⟨23,6,false,(601021/1000000)⟩, ⟨1,11,true,(165923/1000000)⟩, ⟨2,0,false,(31407/62500)⟩, ⟨3,1,false,(54891/100000)⟩, ⟨4,13,true,(146467/200000)⟩, ⟨5,4,true,(30177/62500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125031/1000000),(31407/62500)), ((12401/100000),(54891/100000)), ((530881/1000000),(433747/500000)), ((212331/500000),(433889/500000)), ((30177/62500),(433889/500000)), ((535281/1000000),(874969/1000000)), ((21701/100000),(300247/500000)), ((62543/500000),(453429/1000000)), ((420019/1000000),(220/251)), ((44083/125000),(778949/1000000)), ((181937/250000),1), ((165923/1000000),(31657/55000)), ((12401/100000),(491269/1000000)), ((146467/200000),1)]
def cutGroup4 : List Cut := [⟨5,12,false,(491269/1000000)⟩, ⟨6,2,false,(433747/500000)⟩, ⟨6,10,true,(181937/250000)⟩, ⟨8,7,true,(62543/500000)⟩, ⟨9,9,false,(778949/1000000)⟩, ⟨10,7,false,(453429/1000000)⟩, ⟨11,6,true,(21701/100000)⟩, ⟨12,6,false,(300247/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((62543/500000),(31407/62500)), ((31007/250000),(54891/100000)), ((21237/40000),(433747/500000)), ((212331/500000),(433747/500000)), ((30177/62500),(433747/500000)), ((535281/1000000),(437457/500000)), ((21701/100000),(300247/500000)), ((62543/500000),(453429/1000000)), ((210033/500000),(220/251)), ((44083/125000),(778949/1000000)), ((181937/250000),1), ((165923/1000000),(31657/55000)), ((31007/250000),(491269/1000000)), ((146467/200000),1)]
def cutGroup5 : List Cut := [⟨13,4,false,(433747/500000)⟩, ⟨14,0,true,(62543/500000)⟩, ⟨15,5,false,(437457/500000)⟩, ⟨16,12,true,(31007/250000)⟩, ⟨17,1,true,(31007/250000)⟩, ⟨18,8,true,(210033/500000)⟩, ⟨19,3,false,(433747/500000)⟩, ⟨21,2,true,(21237/40000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62543/500000),(502457/1000000)), ((31007/250000),(274303/500000)), ((21237/40000),(433747/500000)), ((212331/500000),(433747/500000)), ((483003/1000000),(433747/500000)), ((267733/500000),(437457/500000)), ((21701/100000),(600057/1000000)), ((62543/500000),(453429/1000000)), ((210033/500000),(220/251)), ((70669/200000),(778949/1000000)), ((181937/250000),1), ((41519/250000),(31657/55000)), ((31007/250000),(491269/1000000)), ((91591/125000),1)]
def cutGroup6 : List Cut := [⟨21,5,true,(267733/500000)⟩, ⟨22,9,true,(70669/200000)⟩, ⟨23,6,false,(600057/1000000)⟩, ⟨1,11,true,(41519/250000)⟩, ⟨2,0,false,(502457/1000000)⟩, ⟨3,1,false,(274303/500000)⟩, ⟨4,13,true,(91591/125000)⟩, ⟨5,4,true,(483003/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62543/500000),(502457/1000000)), ((31007/250000),(274303/500000)), ((21237/40000),(216853/250000)), ((212331/500000),(433747/500000)), ((483003/1000000),(216853/250000)), ((267733/500000),(437457/500000)), ((54257/250000),(600057/1000000)), ((125103/1000000),(453337/1000000)), ((210033/500000),(220/251)), ((70669/200000),(389399/500000)), ((727931/1000000),1), ((41519/250000),(31657/55000)), ((31007/250000),(98197/200000)), ((91591/125000),1)]
def cutGroup7 : List Cut := [⟨5,12,false,(98197/200000)⟩, ⟨6,2,false,(216853/250000)⟩, ⟨6,10,true,(727931/1000000)⟩, ⟨8,7,true,(125103/1000000)⟩, ⟨9,9,false,(389399/500000)⟩, ⟨10,7,false,(453337/1000000)⟩, ⟨11,6,true,(54257/250000)⟩, ⟨13,4,false,(216853/250000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨14,0,true,(125103/1000000)⟩, ⟨15,5,false,(874897/1000000)⟩, ⟨18,8,true,(105021/250000)⟩, ⟨19,3,false,(216853/250000)⟩, ⟨21,2,true,(265469/500000)⟩, ⟨21,5,true,(535519/1000000)⟩, ⟨22,9,true,(88399/250000)⟩, ⟨23,6,false,(299849/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state35, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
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
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  exact coordinate_bounds p hbox hs hstate35


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRpppmp
