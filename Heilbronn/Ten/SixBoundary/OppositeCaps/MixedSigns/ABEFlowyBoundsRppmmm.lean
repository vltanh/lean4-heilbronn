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

/-! The scalar contradiction of the AB/EF route BoundsRppmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmmm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,8,1) true, Bracket.fact (4,6,1) false, Bracket.fact (6,8,9) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,1) false) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb15 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (6,8,1) true) :: tb8
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨37, false, (48400/63001)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨489, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (48400/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((48400/63001))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 6 9 2 3 4 1
def clause : Clause := [[(-1,[234, 169]), (-1,[134, 269]), (1,[124, 369]), (-1,[123, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C16

namespace C17
def terms : SignedPoly := earSupportTerms (1,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C17

namespace C18
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨2,4,1,8,9⟩
def clause : Clause := [[(1,[124, 289]), (-1,[248, 129]), (-1,[249, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.supportPent (2,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 1 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [49, 46, 48, 47, 3], ⟨234, true, (107811/1000000)⟩⟩, ⟨.polynomial 1, [48, 39, 46, 42, 3], ⟨246, true, (157213/1000000)⟩⟩, ⟨.polynomial 2, [51, 37, 50, 38, 10], ⟨138, true, (99119/1000000)⟩⟩, ⟨.polynomial 3, [50, 25, 43, 34, 7], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 4, [45, 61, 42, 65, 44, 64, 22], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 5, [66, 47, 32, 74, 64, 49, 12], ⟨17, true, (112813/1000000)⟩⟩, ⟨.polynomial 6, [66, 3, 58, 42, 64, 39, 20], ⟨468, true, (56543/500000)⟩⟩, ⟨.polynomial 7, [73, 3, 44, 68, 72, 34, 13], ⟨79, true, (96751/1000000)⟩⟩]
def state0 : List Endpoint := [⟨79, true, (96751/1000000)⟩, ⟨468, true, (56543/500000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨246, true, (157213/1000000)⟩, ⟨234, true, (107811/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [55, 28, 4, 50, 48, 38, 13], ⟨157, true, (57877/500000)⟩⟩, ⟨.polynomial 9, [8, 4, 45, 47, 58, 34, 15], ⟨369, true, (73859/500000)⟩⟩, ⟨.polynomial 10, [77, 70, 8], ⟨24, true, (343213/1000000)⟩⟩, ⟨.polynomial 11, [70, 5, 38], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 12, [72, 64, 5], ⟨48, true, (149543/500000)⟩⟩, ⟨.polynomial 13, [72, 5, 37], ⟨49, true, (282751/1000000)⟩⟩, ⟨.polynomial 14, [55, 52, 9], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 15, [2, 33], ⟨248, true, (24339/250000)⟩⟩]
def state1 : List Endpoint := [⟨248, true, (24339/250000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨49, true, (282751/1000000)⟩, ⟨48, true, (149543/500000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨24, true, (343213/1000000)⟩, ⟨369, true, (73859/500000)⟩, ⟨157, true, (57877/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [4, 27], ⟨15, true, (97267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [35, 15, 77, 84, 71, 2, 13], ⟨169, true, (62051/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [31, 50, 71, 81, 1, 52, 9], ⟨156, true, (34777/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [31, 9, 70, 82, 6, 54, 42], ⟨468, true, (12927/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [30, 47, 14, 79, 38, 37], ⟨27, false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,3, true⟩, [31, 48, 15, 80, 36, 35], ⟨37, false, (178379/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [32, 49, 16, 81, 11, 69], ⟨247, true, (16013/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [32, 42, 75, 78, 93, 72, 71], ⟨236, true, (28993/250000)⟩⟩]
def state2 : List Endpoint := [⟨236, true, (28993/250000)⟩, ⟨247, true, (16013/125000)⟩, ⟨37, false, (178379/250000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨468, true, (12927/100000)⟩, ⟨156, true, (34777/250000)⟩, ⟨169, true, (62051/500000)⟩, ⟨15, true, (97267/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [31, 54, 66, 1, 89, 10, 80], ⟨79, true, (35911/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [32, 55, 67, 2, 10, 21, 47], ⟨179, true, (62051/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [33, 56, 68, 3, 64, 51, 47], ⟨679, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [29, 9, 65, 68, 33, 23], ⟨146, false, (143549/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [30, 10, 66, 69, 33, 28], ⟨469, false, (343127/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [31, 11, 67, 70, 71, 20, 49], ⟨567, true, (24169/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 3, 54, 56, 18, 85, 84], ⟨17, true, (128409/1000000)⟩⟩, ⟨.polynomial 17, [78, 32], ⟨128, true, (289059/1000000)⟩⟩]
def state3 : List Endpoint := [⟨128, true, (289059/1000000)⟩, ⟨17, true, (128409/1000000)⟩, ⟨567, true, (24169/250000)⟩, ⟨469, false, (343127/500000)⟩, ⟨146, false, (143549/250000)⟩, ⟨679, true, (118069/1000000)⟩, ⟨179, true, (62051/500000)⟩, ⟨79, true, (35911/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨128, true, (289059/1000000)⟩, ⟨17, true, (128409/1000000)⟩, ⟨567, true, (24169/250000)⟩, ⟨469, false, (343127/500000)⟩, ⟨146, false, (143549/250000)⟩, ⟨679, true, (118069/1000000)⟩, ⟨179, true, (62051/500000)⟩, ⟨79, true, (35911/250000)⟩, ⟨236, true, (28993/250000)⟩, ⟨37, false, (178379/250000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨468, true, (12927/100000)⟩, ⟨156, true, (34777/250000)⟩, ⟨169, true, (62051/500000)⟩, ⟨248, true, (24339/250000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 32, 34, 35, 36, 37, 38, 39, 41, 43, 46, 47, 48, 50, 51, 52, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 73, 74, 75, 79, 80, 82, 84, 85, 86, 87, 88, 91, 92, 94, 95, 96, 99, 100, 102] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 18, [47, 16], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 19, [56, 2, 34], ⟨14, true, (314409/1000000)⟩⟩, ⟨.polynomial 20, [58, 52, 13], ⟨48, true, (31527/100000)⟩⟩, ⟨.polynomial 21, [58, 10, 34], ⟨49, true, (82411/250000)⟩⟩, ⟨.polynomial 22, [12, 48, 43], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 23, [51, 49, 17], ⟨125, true, (81277/250000)⟩⟩, ⟨.polynomial 24, [50, 48, 19], ⟨129, true, (155051/500000)⟩⟩, ⟨.polynomial 25, [43, 39, 9], ⟨456, true, (70669/250000)⟩⟩]
def state4 : List Endpoint := [⟨456, true, (70669/250000)⟩, ⟨129, true, (155051/500000)⟩, ⟨125, true, (81277/250000)⟩, ⟨123, true, (75493/250000)⟩, ⟨49, true, (82411/250000)⟩, ⟨48, true, (31527/100000)⟩, ⟨14, true, (314409/1000000)⟩, ⟨249, true, (24029/62500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 26, [40, 39, 13], ⟨469, true, (304069/1000000)⟩⟩, ⟨.polynomial 1, [56, 51, 8, 53, 25], ⟨246, true, (174253/1000000)⟩⟩, ⟨.polynomial 27, [24, 3, 9, 10, 30], ⟨289, true, (40309/250000)⟩⟩, ⟨.polynomial 28, [58, 43, 1, 44, 15], ⟨247, true, (140627/1000000)⟩⟩, ⟨.polynomial 3, [59, 42, 5, 49, 30], ⟨149, true, (3829/31250)⟩⟩, ⟨.polynomial 29, [12, 43, 6, 48, 28], ⟨259, true, (3507/31250)⟩⟩, ⟨.polynomial 4, [58, 10, 56, 12, 7, 70, 41], ⟨169, true, (128603/1000000)⟩⟩, ⟨.polynomial 30, [49, 60, 47, 9, 48, 61, 36], ⟨167, true, (46979/500000)⟩⟩]
def state5 : List Endpoint := [⟨167, true, (46979/500000)⟩, ⟨169, true, (128603/1000000)⟩, ⟨259, true, (3507/31250)⟩, ⟨149, true, (3829/31250)⟩, ⟨247, true, (140627/1000000)⟩, ⟨289, true, (40309/250000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨469, true, (304069/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [72, 5, 66, 15, 13, 58, 42], ⟨468, true, (139111/1000000)⟩⟩, ⟨.polynomial 8, [64, 46, 4, 62, 10, 53, 36], ⟨157, true, (5977/50000)⟩⟩, ⟨.polynomial 12, [74, 68, 1], ⟨48, true, (325111/1000000)⟩⟩, ⟨.polynomial 32, [63, 62, 3], ⟨127, true, (139979/500000)⟩⟩, ⟨.polynomial 14, [64, 62, 5], ⟨129, true, (314603/1000000)⟩⟩, ⟨.polynomial 33, [54, 53, 5], ⟨146, true, (139979/500000)⟩⟩, ⟨.polynomial 15, [3, 49], ⟨248, true, (105827/1000000)⟩⟩, ⟨.polynomial 16, [21, 46], ⟨15, true, (12793/125000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (12793/125000)⟩, ⟨248, true, (105827/1000000)⟩, ⟨146, true, (139979/500000)⟩, ⟨129, true, (314603/1000000)⟩, ⟨127, true, (139979/500000)⟩, ⟨48, true, (325111/1000000)⟩, ⟨157, true, (5977/50000)⟩, ⟨468, true, (139111/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [4, 40], ⟨279, true, (61221/500000)⟩⟩, ⟨.polynomial 35, [17, 29], ⟨145, true, (124013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [36, 69, 77, 86, 80, 12, 55], ⟨569, true, (96119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [37, 70, 78, 87, 79, 6, 33], ⟨169, true, (16751/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [37, 66, 79, 86, 4, 68, 10], ⟨156, true, (36641/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [51, 57, 79, 82, 91, 24, 77], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [51, 66, 75, 18, 9, 17, 60], ⟨179, true, (1982/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [52, 67, 76, 19, 73, 22, 4], ⟨679, true, (30521/250000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (30521/250000)⟩, ⟨179, true, (1982/15625)⟩, ⟨236, true, (118809/1000000)⟩, ⟨156, true, (36641/250000)⟩, ⟨169, true, (16751/125000)⟩, ⟨569, true, (96119/1000000)⟩, ⟨145, true, (124013/1000000)⟩, ⟨279, true, (61221/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 10, 76, 22, 18, 67, 62], ⟨569, true, (4957/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [53, 66, 13, 21, 95, 58, 57], ⟨37, false, (44477/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [54, 67, 14, 22, 20, 69, 64], ⟨579, true, (95039/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [51, 7, 77, 79, 55, 22], ⟨146, false, (573457/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [52, 8, 78, 80, 81, 18, 1], ⟨567, true, (97617/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 21, 69, 70, 84, 27], ⟨247, true, (17601/125000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [41, 6, 69, 70, 36, 91, 90], ⟨17, true, (33097/250000)⟩⟩, ⟨.polynomial 19, [94, 0, 72], ⟨14, true, (79597/250000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (79597/250000)⟩, ⟨17, true, (33097/250000)⟩, ⟨247, true, (17601/125000)⟩, ⟨567, true, (97617/1000000)⟩, ⟨146, false, (573457/1000000)⟩, ⟨579, true, (95039/1000000)⟩, ⟨37, false, (44477/62500)⟩, ⟨569, true, (4957/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨14, true, (79597/250000)⟩, ⟨247, true, (17601/125000)⟩, ⟨567, true, (97617/1000000)⟩, ⟨146, false, (573457/1000000)⟩, ⟨579, true, (95039/1000000)⟩, ⟨37, false, (44477/62500)⟩, ⟨569, true, (4957/50000)⟩, ⟨679, true, (30521/250000)⟩, ⟨179, true, (1982/15625)⟩, ⟨236, true, (118809/1000000)⟩, ⟨156, true, (36641/250000)⟩, ⟨169, true, (16751/125000)⟩, ⟨145, true, (124013/1000000)⟩, ⟨279, true, (61221/500000)⟩, ⟨248, true, (105827/1000000)⟩, ⟨146, true, (139979/500000)⟩, ⟨48, true, (325111/1000000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨128, true, (289059/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 21, 30, 39, 40, 43, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 22, [9, 47, 42], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 23, [50, 48, 11], ⟨125, true, (83141/250000)⟩⟩, ⟨.polynomial 24, [49, 47, 13], ⟨129, true, (40001/125000)⟩⟩, ⟨.polynomial 25, [44, 41, 5], ⟨456, true, (283617/1000000)⟩⟩, ⟨.polynomial 26, [42, 41, 11], ⟨469, true, (77021/250000)⟩⟩, ⟨.polynomial 0, [4, 19, 56, 55, 29], ⟨234, true, (1802/15625)⟩⟩, ⟨.polynomial 36, [0, 3, 5, 24, 33], ⟨239, true, (175807/1000000)⟩⟩, ⟨.polynomial 27, [21, 4, 25, 26, 34], ⟨289, true, (165429/1000000)⟩⟩]
def state9 : List Endpoint := [⟨289, true, (165429/1000000)⟩, ⟨239, true, (175807/1000000)⟩, ⟨234, true, (1802/15625)⟩, ⟨469, true, (77021/250000)⟩, ⟨456, true, (283617/1000000)⟩, ⟨129, true, (40001/125000)⟩, ⟨125, true, (83141/250000)⟩, ⟨123, true, (304809/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [58, 44, 5, 20, 33], ⟨149, true, (124179/1000000)⟩⟩, ⟨.polynomial 29, [27, 45, 6, 49, 31], ⟨259, true, (4553/40000)⟩⟩, ⟨.polynomial 30, [25, 58, 48, 8, 49, 59, 38], ⟨167, true, (23773/250000)⟩⟩, ⟨.polynomial 37, [71, 24, 65, 4, 70, 56, 44], ⟨367, true, (93269/1000000)⟩⟩, ⟨.polynomial 31, [70, 4, 65, 30, 28, 57, 45], ⟨468, true, (141379/1000000)⟩⟩, ⟨.polynomial 8, [63, 17, 4, 61, 10, 54, 39], ⟨157, true, (122381/1000000)⟩⟩, ⟨.polynomial 38, [74, 68, 2], ⟨37, true, (279269/1000000)⟩⟩, ⟨.polynomial 12, [73, 68, 2], ⟨48, true, (327379/1000000)⟩⟩]
def state10 : List Endpoint := [⟨48, true, (327379/1000000)⟩, ⟨37, true, (279269/1000000)⟩, ⟨157, true, (122381/1000000)⟩, ⟨468, true, (141379/1000000)⟩, ⟨367, true, (93269/1000000)⟩, ⟨167, true, (23773/250000)⟩, ⟨259, true, (4553/40000)⟩, ⟨149, true, (124179/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 32, [63, 62, 5], ⟨127, true, (70273/250000)⟩⟩, ⟨.polynomial 33, [56, 55, 6], ⟨146, true, (70273/250000)⟩⟩, ⟨.polynomial 15, [2, 52], ⟨248, true, (53283/500000)⟩⟩, ⟨.polynomial 16, [19, 49], ⟨15, true, (103639/1000000)⟩⟩, ⟨.polynomial 34, [3, 43], ⟨279, true, (61469/500000)⟩⟩, ⟨.polynomial 35, [17, 24], ⟨145, true, (124631/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [43, 68, 76, 84, 77, 19, 30], ⟨169, true, (135331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [28, 11, 77, 83, 3, 66, 9], ⟨156, true, (148009/1000000)⟩⟩]
def state11 : List Endpoint := [⟨156, true, (148009/1000000)⟩, ⟨169, true, (135331/1000000)⟩, ⟨145, true, (124631/1000000)⟩, ⟨279, true, (61469/500000)⟩, ⟨15, true, (103639/1000000)⟩, ⟨248, true, (53283/500000)⟩, ⟨146, true, (70273/250000)⟩, ⟨127, true, (70273/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [53, 59, 77, 80, 88, 23, 75], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [53, 66, 73, 26, 22, 16, 61], ⟨179, true, (127799/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [54, 67, 74, 27, 71, 21, 32], ⟨679, true, (61621/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [54, 9, 74, 44, 17, 67, 63], ⟨569, true, (49839/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [55, 67, 11, 29, 92, 60, 59], ⟨37, false, (142319/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 68, 12, 30, 19, 69, 65], ⟨579, true, (95209/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [53, 7, 75, 77, 57, 21], ⟨146, false, (57319/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [54, 8, 76, 78, 79, 17, 1], ⟨567, true, (12263/125000)⟩⟩]
def state12 : List Endpoint := [⟨567, true, (12263/125000)⟩, ⟨146, false, (57319/100000)⟩, ⟨579, true, (95209/1000000)⟩, ⟨37, false, (142319/200000)⟩, ⟨569, true, (49839/500000)⟩, ⟨679, true, (61621/500000)⟩, ⟨179, true, (127799/1000000)⟩, ⟨236, true, (2979/25000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨567, true, (12263/125000)⟩, ⟨146, false, (57319/100000)⟩, ⟨579, true, (95209/1000000)⟩, ⟨37, false, (142319/200000)⟩, ⟨569, true, (49839/500000)⟩, ⟨679, true, (61621/500000)⟩, ⟨179, true, (127799/1000000)⟩, ⟨236, true, (2979/25000)⟩, ⟨156, true, (148009/1000000)⟩, ⟨169, true, (135331/1000000)⟩, ⟨145, true, (124631/1000000)⟩, ⟨279, true, (61469/500000)⟩, ⟨248, true, (53283/500000)⟩, ⟨146, true, (70273/250000)⟩, ⟨48, true, (327379/1000000)⟩, ⟨37, true, (279269/1000000)⟩, ⟨167, true, (23773/250000)⟩, ⟨14, true, (79597/250000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨128, true, (289059/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 21, 32, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 16, 39, 40, 51, 18], ⟨247, true, (140873/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [22, 6, 39, 40, 18, 58, 57], ⟨17, true, (33369/250000)⟩⟩, ⟨.polynomial 19, [60, 0, 42], ⟨14, true, (79869/250000)⟩⟩, ⟨.polynomial 22, [10, 51, 46], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 23, [54, 52, 12], ⟨125, true, (334009/1000000)⟩⟩, ⟨.polynomial 24, [53, 51, 14], ⟨129, true, (321331/1000000)⟩⟩, ⟨.polynomial 25, [48, 45, 6], ⟨456, true, (35513/125000)⟩⟩, ⟨.polynomial 26, [46, 45, 12], ⟨469, true, (154621/500000)⟩⟩]
def state13 : List Endpoint := [⟨469, true, (154621/500000)⟩, ⟨456, true, (35513/125000)⟩, ⟨129, true, (321331/1000000)⟩, ⟨125, true, (334009/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨14, true, (79869/250000)⟩, ⟨17, true, (33369/250000)⟩, ⟨247, true, (140873/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 0, [4, 20, 60, 59, 33], ⟨234, true, (115641/1000000)⟩⟩, ⟨.polynomial 36, [0, 3, 5, 28, 37], ⟨239, true, (141/800)⟩⟩, ⟨.polynomial 27, [22, 4, 29, 30, 38], ⟨289, true, (8293/50000)⟩⟩, ⟨.polynomial 3, [62, 48, 5, 21, 37], ⟨149, true, (124611/1000000)⟩⟩, ⟨.polynomial 29, [31, 49, 6, 53, 35], ⟨259, true, (114039/1000000)⟩⟩, ⟨.polynomial 30, [26, 62, 52, 8, 53, 63, 42], ⟨167, true, (95439/1000000)⟩⟩, ⟨.polynomial 37, [74, 25, 69, 4, 29, 60, 48], ⟨367, true, (11683/125000)⟩⟩, ⟨.polynomial 31, [74, 4, 69, 34, 29, 61, 49], ⟨468, true, (28363/200000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (28363/200000)⟩, ⟨367, true, (11683/125000)⟩, ⟨167, true, (95439/1000000)⟩, ⟨259, true, (114039/1000000)⟩, ⟨149, true, (124611/1000000)⟩, ⟨289, true, (8293/50000)⟩, ⟨239, true, (141/800)⟩, ⟨234, true, (115641/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 8, [67, 18, 4, 65, 10, 58, 43], ⟨157, true, (61351/500000)⟩⟩, ⟨.polynomial 38, [77, 72, 2], ⟨37, true, (34933/125000)⟩⟩, ⟨.polynomial 12, [77, 72, 2], ⟨48, true, (65563/200000)⟩⟩, ⟨.polynomial 32, [67, 66, 5], ⟨127, true, (281439/1000000)⟩⟩, ⟨.polynomial 33, [60, 59, 6], ⟨146, true, (281439/1000000)⟩⟩, ⟨.polynomial 15, [2, 56], ⟨248, true, (26677/250000)⟩⟩, ⟨.polynomial 16, [19, 53], ⟨15, true, (103993/1000000)⟩⟩, ⟨.polynomial 34, [3, 47], ⟨279, true, (123089/1000000)⟩⟩]
def state15 : List Endpoint := [⟨279, true, (123089/1000000)⟩, ⟨15, true, (103993/1000000)⟩, ⟨248, true, (26677/250000)⟩, ⟨146, true, (281439/1000000)⟩, ⟨127, true, (281439/1000000)⟩, ⟨48, true, (65563/200000)⟩, ⟨37, true, (34933/125000)⟩, ⟨157, true, (61351/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 35, [17, 25], ⟨145, true, (124919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [47, 72, 80, 87, 81, 19, 31], ⟨169, true, (1357/10000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [29, 11, 81, 86, 3, 70, 9], ⟨156, true, (29663/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [57, 63, 81, 84, 91, 23, 79], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [57, 70, 77, 27, 22, 16, 65], ⟨179, true, (25607/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [58, 71, 78, 28, 75, 21, 33], ⟨679, true, (123509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [58, 9, 78, 48, 17, 71, 67], ⟨569, true, (19951/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [59, 71, 11, 30, 95, 64, 63], ⟨37, false, (355791/500000)⟩⟩]
def state16 : List Endpoint := [⟨37, false, (355791/500000)⟩, ⟨569, true, (19951/200000)⟩, ⟨679, true, (123509/1000000)⟩, ⟨179, true, (25607/200000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨156, true, (29663/200000)⟩, ⟨169, true, (1357/10000)⟩, ⟨145, true, (124919/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 72, 12, 31, 19, 73, 69], ⟨579, true, (1488/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [57, 7, 79, 81, 61, 21], ⟨146, false, (1791/3125)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [58, 8, 80, 82, 83, 17, 1], ⟨567, true, (98159/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 21, 74, 75, 86, 53], ⟨247, true, (140891/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [57, 6, 74, 75, 33, 93, 92], ⟨17, true, (418/3125)⟩⟩, ⟨.polynomial 19, [95, 0, 77], ⟨14, true, (3997/12500)⟩⟩, ⟨.polynomial 22, [10, 86, 81], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 23, [89, 87, 12], ⟨125, true, (66863/200000)⟩⟩]
def state17 : List Endpoint := [⟨125, true, (66863/200000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨14, true, (3997/12500)⟩, ⟨17, true, (418/3125)⟩, ⟨247, true, (140891/1000000)⟩, ⟨567, true, (98159/1000000)⟩, ⟨146, false, (1791/3125)⟩, ⟨579, true, (1488/15625)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨125, true, (66863/200000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨14, true, (3997/12500)⟩, ⟨247, true, (140891/1000000)⟩, ⟨567, true, (98159/1000000)⟩, ⟨146, false, (1791/3125)⟩, ⟨579, true, (1488/15625)⟩, ⟨37, false, (355791/500000)⟩, ⟨569, true, (19951/200000)⟩, ⟨679, true, (123509/1000000)⟩, ⟨179, true, (25607/200000)⟩, ⟨169, true, (1357/10000)⟩, ⟨145, true, (124919/1000000)⟩, ⟨279, true, (123089/1000000)⟩, ⟨248, true, (26677/250000)⟩, ⟨146, true, (281439/1000000)⟩, ⟨48, true, (65563/200000)⟩, ⟨37, true, (34933/125000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨128, true, (289059/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15, 16, 18, 19, 21, 22, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [48, 46, 11], ⟨129, true, (3217/10000)⟩⟩, ⟨.polynomial 25, [43, 40, 5], ⟨456, true, (284159/1000000)⟩⟩, ⟨.polynomial 26, [41, 40, 11], ⟨469, true, (309509/1000000)⟩⟩, ⟨.polynomial 0, [4, 17, 55, 54, 28], ⟨234, true, (115699/1000000)⟩⟩, ⟨.polynomial 36, [0, 3, 5, 23, 32], ⟨239, true, (88169/500000)⟩⟩, ⟨.polynomial 27, [19, 4, 24, 25, 33], ⟨289, true, (165957/1000000)⟩⟩, ⟨.polynomial 3, [57, 43, 5, 18, 32], ⟨149, true, (15597/125000)⟩⟩, ⟨.polynomial 29, [26, 44, 6, 48, 30], ⟨259, true, (57049/500000)⟩⟩]
def state18 : List Endpoint := [⟨259, true, (57049/500000)⟩, ⟨149, true, (15597/125000)⟩, ⟨289, true, (165957/1000000)⟩, ⟨239, true, (88169/500000)⟩, ⟨234, true, (115699/1000000)⟩, ⟨469, true, (309509/1000000)⟩, ⟨456, true, (284159/1000000)⟩, ⟨129, true, (3217/10000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 30, [23, 57, 47, 8, 48, 58, 37], ⟨167, true, (95527/1000000)⟩⟩, ⟨.polynomial 37, [69, 22, 64, 4, 26, 55, 43], ⟨367, true, (46767/500000)⟩⟩, ⟨.polynomial 31, [69, 4, 64, 29, 26, 56, 44], ⟨468, true, (141901/1000000)⟩⟩, ⟨.polynomial 8, [62, 17, 4, 60, 10, 53, 38], ⟨157, true, (15347/125000)⟩⟩, ⟨.polynomial 38, [72, 67, 2], ⟨37, true, (139767/500000)⟩⟩, ⟨.polynomial 12, [72, 67, 2], ⟨48, true, (327901/1000000)⟩⟩, ⟨.polynomial 32, [62, 61, 5], ⟨127, true, (281527/1000000)⟩⟩, ⟨.polynomial 33, [55, 54, 6], ⟨146, true, (281527/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (281527/1000000)⟩, ⟨127, true, (281527/1000000)⟩, ⟨48, true, (327901/1000000)⟩, ⟨37, true, (139767/500000)⟩, ⟨157, true, (15347/125000)⟩, ⟨468, true, (141901/1000000)⟩, ⟨367, true, (46767/500000)⟩, ⟨167, true, (95527/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 15, [2, 51], ⟨248, true, (6671/62500)⟩⟩, ⟨.polynomial 16, [19, 48], ⟨15, true, (52043/500000)⟩⟩, ⟨.polynomial 34, [3, 42], ⟨279, true, (15391/125000)⟩⟩, ⟨.polynomial 35, [17, 24], ⟨145, true, (124963/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [42, 67, 75, 82, 76, 19, 30], ⟨169, true, (67899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [28, 11, 76, 81, 3, 65, 9], ⟨156, true, (74197/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 58, 76, 79, 86, 23, 74], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [52, 65, 72, 26, 22, 16, 60], ⟨179, true, (128107/1000000)⟩⟩]
def state20 : List Endpoint := [⟨179, true, (128107/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨156, true, (74197/500000)⟩, ⟨169, true, (67899/500000)⟩, ⟨145, true, (124963/1000000)⟩, ⟨279, true, (15391/125000)⟩, ⟨15, true, (52043/500000)⟩, ⟨248, true, (6671/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [53, 66, 73, 27, 70, 21, 32], ⟨679, true, (3089/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [53, 9, 73, 43, 17, 66, 62], ⟨569, true, (1559/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [54, 66, 11, 29, 90, 59, 58], ⟨37, false, (355789/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [55, 67, 12, 30, 19, 68, 64], ⟨579, true, (47619/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [52, 7, 74, 76, 56, 21], ⟨146, false, (286547/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [53, 8, 75, 77, 78, 17, 1], ⟨567, true, (24543/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 21, 69, 70, 81, 48], ⟨247, true, (140897/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [52, 6, 69, 70, 33, 88, 87], ⟨17, true, (33457/250000)⟩⟩]
def state21 : List Endpoint := [⟨17, true, (33457/250000)⟩, ⟨247, true, (140897/1000000)⟩, ⟨567, true, (24543/250000)⟩, ⟨146, false, (286547/500000)⟩, ⟨579, true, (47619/500000)⟩, ⟨37, false, (355789/500000)⟩, ⟨569, true, (1559/15625)⟩, ⟨679, true, (3089/25000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨17, true, (33457/250000)⟩, ⟨247, true, (140897/1000000)⟩, ⟨567, true, (24543/250000)⟩, ⟨146, false, (286547/500000)⟩, ⟨579, true, (47619/500000)⟩, ⟨37, false, (355789/500000)⟩, ⟨569, true, (1559/15625)⟩, ⟨679, true, (3089/25000)⟩, ⟨179, true, (128107/1000000)⟩, ⟨236, true, (14901/125000)⟩, ⟨156, true, (74197/500000)⟩, ⟨169, true, (67899/500000)⟩, ⟨145, true, (124963/1000000)⟩, ⟨279, true, (15391/125000)⟩, ⟨248, true, (6671/62500)⟩, ⟨146, true, (281527/1000000)⟩, ⟨48, true, (327901/1000000)⟩, ⟨37, true, (139767/500000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨128, true, (289059/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 19, [58, 0, 40], ⟨14, true, (79957/250000)⟩⟩, ⟨.polynomial 22, [10, 49, 44], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 23, [52, 50, 12], ⟨125, true, (167197/500000)⟩⟩, ⟨.polynomial 24, [51, 49, 14], ⟨129, true, (160899/500000)⟩⟩, ⟨.polynomial 25, [46, 43, 6], ⟨456, true, (71043/250000)⟩⟩, ⟨.polynomial 26, [44, 43, 12], ⟨469, true, (7739/25000)⟩⟩, ⟨.polynomial 0, [4, 20, 58, 57, 31], ⟨234, true, (115709/1000000)⟩⟩, ⟨.polynomial 36, [0, 3, 5, 26, 35], ⟨239, true, (176357/1000000)⟩⟩]
def state22 : List Endpoint := [⟨239, true, (176357/1000000)⟩, ⟨234, true, (115709/1000000)⟩, ⟨469, true, (7739/25000)⟩, ⟨456, true, (71043/250000)⟩, ⟨129, true, (160899/500000)⟩, ⟨125, true, (167197/500000)⟩, ⟨123, true, (38151/125000)⟩, ⟨14, true, (79957/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [22, 4, 27, 28, 36], ⟨289, true, (165979/1000000)⟩⟩, ⟨.polynomial 3, [60, 46, 5, 21, 35], ⟨149, true, (124807/1000000)⟩⟩, ⟨.polynomial 29, [29, 47, 6, 51, 33], ⟨259, true, (57057/500000)⟩⟩, ⟨.polynomial 30, [26, 60, 50, 8, 51, 61, 40], ⟨167, true, (1911/20000)⟩⟩, ⟨.polynomial 37, [72, 25, 67, 4, 29, 58, 46], ⟨367, true, (18711/200000)⟩⟩, ⟨.polynomial 31, [72, 4, 67, 32, 29, 59, 47], ⟨468, true, (70959/500000)⟩⟩, ⟨.polynomial 8, [65, 18, 4, 63, 10, 56, 41], ⟨157, true, (24559/200000)⟩⟩, ⟨.polynomial 38, [75, 70, 2], ⟨37, true, (55911/200000)⟩⟩]
def state23 : List Endpoint := [⟨37, true, (55911/200000)⟩, ⟨157, true, (24559/200000)⟩, ⟨468, true, (70959/500000)⟩, ⟨367, true, (18711/200000)⟩, ⟨167, true, (1911/20000)⟩, ⟨259, true, (57057/500000)⟩, ⟨149, true, (124807/1000000)⟩, ⟨289, true, (165979/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 12, [75, 70, 2], ⟨48, true, (163959/500000)⟩⟩, ⟨.polynomial 32, [65, 64, 5], ⟨127, true, (5631/20000)⟩⟩, ⟨.polynomial 33, [58, 57, 6], ⟨146, true, (5631/20000)⟩⟩, ⟨.polynomial 15, [2, 54], ⟨248, true, (106741/1000000)⟩⟩, ⟨.polynomial 16, [19, 51], ⟨15, true, (26027/250000)⟩⟩, ⟨.polynomial 34, [3, 45], ⟨279, true, (61569/500000)⟩⟩, ⟨.polynomial 35, [17, 25], ⟨145, true, (7811/62500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [45, 70, 78, 85, 79, 19, 31], ⟨169, true, (67913/500000)⟩⟩]
def state24 : List Endpoint := [⟨169, true, (67913/500000)⟩, ⟨145, true, (7811/62500)⟩, ⟨279, true, (61569/500000)⟩, ⟨15, true, (26027/250000)⟩, ⟨248, true, (106741/1000000)⟩, ⟨146, true, (5631/20000)⟩, ⟨127, true, (5631/20000)⟩, ⟨48, true, (163959/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [29, 11, 79, 84, 3, 68, 9], ⟨156, true, (148413/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [55, 61, 79, 82, 89, 23, 77], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [55, 68, 75, 27, 22, 16, 63], ⟨179, true, (41/320)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [56, 69, 76, 28, 73, 21, 33], ⟨679, true, (30893/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [56, 9, 76, 46, 17, 69, 65], ⟨569, true, (49891/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,3, true⟩, [57, 69, 11, 30, 93, 62, 61], ⟨37, false, (711577/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [58, 70, 12, 31, 19, 71, 67], ⟨579, true, (2381/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [55, 7, 77, 79, 59, 21], ⟨146, false, (573089/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, false, (573089/1000000)⟩, ⟨579, true, (2381/25000)⟩, ⟨37, false, (711577/1000000)⟩, ⟨569, true, (49891/500000)⟩, ⟨679, true, (30893/250000)⟩, ⟨179, true, (41/320)⟩, ⟨236, true, (119209/1000000)⟩, ⟨156, true, (148413/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨146, false, (573089/1000000)⟩, ⟨579, true, (2381/25000)⟩, ⟨37, false, (711577/1000000)⟩, ⟨569, true, (49891/500000)⟩, ⟨679, true, (30893/250000)⟩, ⟨179, true, (41/320)⟩, ⟨236, true, (119209/1000000)⟩, ⟨156, true, (148413/1000000)⟩, ⟨169, true, (67913/500000)⟩, ⟨145, true, (7811/62500)⟩, ⟨279, true, (61569/500000)⟩, ⟨248, true, (106741/1000000)⟩, ⟨146, true, (5631/20000)⟩, ⟨48, true, (163959/500000)⟩, ⟨37, true, (55911/200000)⟩, ⟨157, true, (24559/200000)⟩, ⟨167, true, (1911/20000)⟩, ⟨14, true, (79957/250000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨128, true, (289059/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20, 31, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 63, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [23, 8, 40, 42, 43, 15, 1], ⟨567, true, (1534/15625)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 17, 35, 36, 46, 19], ⟨247, true, (70449/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [23, 6, 35, 36, 19, 53, 52], ⟨17, true, (33461/250000)⟩⟩, ⟨.polynomial 19, [55, 0, 38], ⟨14, true, (79961/250000)⟩⟩, ⟨.polynomial 22, [10, 46, 41], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 23, [49, 47, 12], ⟨125, true, (334413/1000000)⟩⟩, ⟨.polynomial 24, [48, 46, 14], ⟨129, true, (160913/500000)⟩⟩, ⟨.polynomial 25, [43, 41, 6], ⟨456, true, (17761/62500)⟩⟩]
def state26 : List Endpoint := [⟨456, true, (17761/62500)⟩, ⟨129, true, (160913/500000)⟩, ⟨125, true, (334413/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨14, true, (79961/250000)⟩, ⟨17, true, (33461/250000)⟩, ⟨247, true, (70449/500000)⟩, ⟨567, true, (1534/15625)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 26, [42, 41, 12], ⟨469, true, (77393/250000)⟩⟩, ⟨.polynomial 0, [4, 20, 55, 54, 33], ⟨234, true, (115711/1000000)⟩⟩, ⟨.polynomial 36, [0, 3, 5, 29, 37], ⟨239, true, (88181/500000)⟩⟩, ⟨.polynomial 27, [22, 4, 30, 31, 38], ⟨289, true, (5187/31250)⟩⟩, ⟨.polynomial 3, [57, 44, 5, 21, 37], ⟨149, true, (7801/62500)⟩⟩, ⟨.polynomial 30, [25, 56, 47, 7, 48, 57, 41], ⟨167, true, (19111/200000)⟩⟩, ⟨.polynomial 37, [68, 24, 63, 3, 28, 54, 44], ⟨367, true, (93561/1000000)⟩⟩, ⟨.polynomial 31, [68, 3, 63, 34, 28, 55, 45], ⟨468, true, (70961/500000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (70961/500000)⟩, ⟨367, true, (93561/1000000)⟩, ⟨167, true, (19111/200000)⟩, ⟨149, true, (7801/62500)⟩, ⟨289, true, (5187/31250)⟩, ⟨239, true, (88181/500000)⟩, ⟨234, true, (115711/1000000)⟩, ⟨469, true, (77393/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 8, [61, 17, 3, 59, 9, 52, 42], ⟨157, true, (307/2500)⟩⟩, ⟨.polynomial 12, [70, 65, 1], ⟨48, true, (163961/500000)⟩⟩, ⟨.polynomial 33, [53, 52, 4], ⟨146, true, (56311/200000)⟩⟩, ⟨.polynomial 15, [1, 50], ⟨248, true, (53371/500000)⟩⟩, ⟨.polynomial 16, [16, 49], ⟨15, true, (104113/1000000)⟩⟩, ⟨.polynomial 35, [13, 21], ⟨145, true, (124979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [44, 63, 71, 78, 72, 15, 27], ⟨169, true, (135833/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [25, 8, 72, 77, 2, 61, 6], ⟨156, true, (148417/1000000)⟩⟩]
def state28 : List Endpoint := [⟨156, true, (148417/1000000)⟩, ⟨169, true, (135833/1000000)⟩, ⟨145, true, (124979/1000000)⟩, ⟨15, true, (104113/1000000)⟩, ⟨248, true, (53371/500000)⟩, ⟨146, true, (56311/200000)⟩, ⟨48, true, (163961/500000)⟩, ⟨157, true, (307/2500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨156, true, (148417/1000000)⟩, ⟨169, true, (135833/1000000)⟩, ⟨145, true, (124979/1000000)⟩, ⟨248, true, (53371/500000)⟩, ⟨146, true, (56311/200000)⟩, ⟨48, true, (163961/500000)⟩, ⟨167, true, (19111/200000)⟩, ⟨149, true, (7801/62500)⟩, ⟨234, true, (115711/1000000)⟩, ⟨469, true, (77393/250000)⟩, ⟨129, true, (160913/500000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨14, true, (79961/250000)⟩, ⟨247, true, (70449/500000)⟩, ⟨569, true, (49891/500000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨128, true, (289059/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨29, false, (31657/55000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 4, 5, 6, 10, 11, 14, 15, 17, 19, 20, 22, 27, 30, 43, 44, 45, 46, 47, 49, 51, 52, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [23, 29, 35, 13, 10, 7, 25], ⟨179, true, (12813/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [24, 30, 36, 14, 33, 10, 15], ⟨679, true, (4943/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [22, 3, 34, 36, 24, 9], ⟨146, false, (573087/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [0, 9, 30, 31, 11, 14, 18], ⟨237, true, (14703/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [22, 2, 30, 31, 16, 47, 46], ⟨17, true, (16731/125000)⟩⟩, ⟨.polynomial 19, [49, 0, 33], ⟨14, true, (39981/125000)⟩⟩, ⟨.polynomial 23, [42, 40, 6], ⟨125, true, (334417/1000000)⟩⟩, ⟨.polynomial 24, [41, 39, 8], ⟨129, true, (321833/1000000)⟩⟩]
def state29 : List Endpoint := [⟨129, true, (321833/1000000)⟩, ⟨125, true, (334417/1000000)⟩, ⟨14, true, (39981/125000)⟩, ⟨17, true, (16731/125000)⟩, ⟨237, true, (14703/100000)⟩, ⟨146, false, (573087/1000000)⟩, ⟨679, true, (4943/40000)⟩, ⟨179, true, (12813/100000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 27, [11, 0, 24, 25, 30], ⟨289, true, (82993/500000)⟩⟩, ⟨.polynomial 3, [46, 34, 1, 11, 30], ⟨149, true, (124819/1000000)⟩⟩, ⟨.polynomial 30, [14, 45, 37, 3, 38, 46, 33], ⟨167, true, (95557/1000000)⟩⟩, ⟨.polynomial 31, [56, 2, 51, 27, 16, 43, 35], ⟨468, true, (141923/1000000)⟩⟩, ⟨.polynomial 12, [57, 52, 0], ⟨48, true, (327923/1000000)⟩⟩, ⟨.polynomial 32, [47, 46, 2], ⟨127, true, (281557/1000000)⟩⟩, ⟨.polynomial 33, [42, 41, 3], ⟨146, true, (281557/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [34, 48, 56, 62, 57, 7, 14], ⟨169, true, (27167/200000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (27167/200000)⟩, ⟨146, true, (281557/1000000)⟩, ⟨127, true, (281557/1000000)⟩, ⟨48, true, (327923/1000000)⟩, ⟨468, true, (141923/1000000)⟩, ⟨167, true, (95557/1000000)⟩, ⟨149, true, (124819/1000000)⟩, ⟨289, true, (82993/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨169, true, (27167/200000)⟩, ⟨146, true, (281557/1000000)⟩, ⟨127, true, (281557/1000000)⟩, ⟨48, true, (327923/1000000)⟩, ⟨149, true, (124819/1000000)⟩, ⟨14, true, (39981/125000)⟩, ⟨17, true, (16731/125000)⟩, ⟨237, true, (14703/100000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 6, 10, 11, 12, 27, 31, 41, 44, 46, 47, 48, 50, 51, 53, 54, 55, 56, 58, 59, 60, 62, 64] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 24, [15, 14, 0], ⟨129, true, (64367/200000)⟩⟩]
def state31 : List Endpoint := [⟨129, true, (64367/200000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-327923/1000000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-39981/125000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305209/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-124819/1000000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-119209/1000000),[])]
def factor9 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-14703/100000),[])]
def factor11 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-16731/125000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-281557/1000000),[])]
def factor16 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-281557/1000000),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor20 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor22 : Polynomial := [(1,[6]), (-1,[1])]
def factor23 : Polynomial := [(-1,[7]), (1,[0])]
def factor24 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-64367/200000),[])]
def factor31 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5]),(-1,[3])]
def factor34 : Polynomial := [(1,[2]),(-1,[4])]
def factor35 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] false
end CoordinateRelation42
def factor42 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[11]), (1,[3, 10]), (-1,[0, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (327923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((327923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (39981/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((39981/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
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
  · have he := hb (⟨149, true, (124819/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((124819/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (14703/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((14703/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (16731/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((16731/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (281557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((281557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (281557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((281557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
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
  · have he := hb (⟨78, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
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
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨129, true, (64367/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((64367/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t1
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,8,4,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((75179/250000),(541993/1000000)), ((15913/100000),(419787/1000000)), ((583183/1000000),(435659/500000)), ((221199/500000),(851967/1000000)), ((132993/250000),(435659/500000)), ((146847/250000),(851967/1000000)), ((163397/1000000),(419787/1000000)), ((75179/250000),(541993/1000000)), ((421779/1000000),(220/251)), ((125943/250000),(767689/1000000)), ((92371/125000),1), ((64899/500000),(514001/1000000)), ((243083/1000000),(31657/55000)), ((101081/125000),1)]

def box0 : Box := [((31/251),(556647/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((3917/8000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(137143/250000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(558181/1000000)⟩, ⟨0,5,true,(441819/1000000)⟩, ⟨1,11,false,(137143/250000)⟩, ⟨2,0,false,(556647/1000000)⟩, ⟨2,5,true,(443353/1000000)⟩, ⟨3,1,false,(528279/1000000)⟩, ⟨3,2,true,(471721/1000000)⟩, ⟨4,5,true,(3917/8000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(556647/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((3917/8000),(220/251)), ((31/251),(153019/250000)), ((79157/500000),(161721/250000)), ((35551/200000),(220/251)), ((97631/500000),(220/251)), ((81533/125000),1), ((31/251),(137143/250000)), ((31/251),(31657/55000)), ((333823/500000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(81533/125000)⟩, ⟨6,13,true,(36057/62500)⟩, ⟨7,13,true,(333823/500000)⟩, ⟨8,7,true,(79157/500000)⟩, ⟨9,6,false,(153019/250000)⟩, ⟨9,7,false,(161721/250000)⟩, ⟨10,9,true,(97631/500000)⟩, ⟨11,8,true,(35551/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(556647/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((3917/8000),(220/251)), ((31/251),(465879/1000000)), ((43301/200000),(297469/500000)), ((152507/500000),(220/251)), ((80469/200000),(156699/200000)), ((81533/125000),1), ((31/251),(137143/250000)), ((31/251),(31657/55000)), ((333823/500000),1)]
def cutGroup2 : List Cut := [⟨12,9,false,(156699/200000)⟩, ⟨13,7,true,(43301/200000)⟩, ⟨14,6,false,(465879/1000000)⟩, ⟨15,8,true,(32247/125000)⟩, ⟨16,7,false,(297469/500000)⟩, ⟨17,9,true,(147067/500000)⟩, ⟨18,8,true,(152507/500000)⟩, ⟨19,9,true,(80469/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((43301/200000),(556647/1000000)), ((31/251),(465879/1000000)), ((21711/40000),(220/251)), ((23343/55000),(220/251)), ((94959/200000),(220/251)), ((3917/8000),(220/251)), ((31/251),(465879/1000000)), ((43301/200000),(556647/1000000)), ((163281/500000),(220/251)), ((419561/1000000),(156699/200000)), ((81533/125000),1), ((31/251),(137143/250000)), ((31/251),(31657/55000)), ((333823/500000),1)]
def cutGroup3 : List Cut := [⟨20,8,true,(163281/500000)⟩, ⟨21,7,false,(580439/1000000)⟩, ⟨21,9,true,(419561/1000000)⟩, ⟨22,1,false,(465879/1000000)⟩, ⟨23,0,true,(43301/200000)⟩, ⟨23,7,false,(556647/1000000)⟩, ⟨24,4,true,(94959/200000)⟩, ⟨25,2,true,(21711/40000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((43301/200000),(556647/1000000)), ((140911/1000000),(465879/1000000)), ((21711/40000),(876011/1000000)), ((23343/55000),(220/251)), ((94959/200000),(220/251)), ((21711/40000),(220/251)), ((31/251),(465879/1000000)), ((43301/200000),(556647/1000000)), ((13831/40000),(220/251)), ((419561/1000000),(156699/200000)), ((44677/62500),1), ((12643/100000),(137143/250000)), ((100247/500000),(31657/55000)), ((333823/500000),1)]
def cutGroup4 : List Cut := [⟨25,5,true,(21711/40000)⟩, ⟨26,8,true,(13831/40000)⟩, ⟨27,1,true,(140911/1000000)⟩, ⟨28,12,true,(140911/1000000)⟩, ⟨29,11,true,(12643/100000)⟩, ⟨30,12,true,(100247/500000)⟩, ⟨5,2,false,(876011/1000000)⟩, ⟨5,10,true,(44677/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((43301/200000),(556647/1000000)), ((140911/1000000),(465879/1000000)), ((21711/40000),(876011/1000000)), ((23343/55000),(220/251)), ((94959/200000),(220/251)), ((21711/40000),(862427/1000000)), ((39449/250000),(86789/200000)), ((13377/50000),(556647/1000000)), ((74799/200000),(220/251)), ((419561/1000000),(781757/1000000)), ((44677/62500),1), ((12643/100000),(137143/250000)), ((100247/500000),(31657/55000)), ((753467/1000000),1)]
def cutGroup5 : List Cut := [⟨7,5,false,(862427/1000000)⟩, ⟨7,13,true,(753467/1000000)⟩, ⟨31,6,true,(7199/50000)⟩, ⟨12,9,false,(781757/1000000)⟩, ⟨13,7,true,(13377/50000)⟩, ⟨32,6,true,(39449/250000)⟩, ⟨14,6,false,(86789/200000)⟩, ⟨18,8,true,(74799/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((43301/200000),(556647/1000000)), ((14411/100000),(465879/1000000)), ((21711/40000),(873627/1000000)), ((23343/55000),(861841/1000000)), ((94959/200000),(873627/1000000)), ((21711/40000),(861841/1000000)), ((39449/250000),(86789/200000)), ((13377/50000),(556647/1000000)), ((74799/200000),(220/251)), ((419561/1000000),(781757/1000000)), ((44677/62500),1), ((126513/1000000),(137143/250000)), ((100247/500000),(31657/55000)), ((753467/1000000),1)]
def cutGroup6 : List Cut := [⟨33,3,false,(862427/1000000)⟩, ⟨34,4,false,(876011/1000000)⟩, ⟨35,11,true,(126513/1000000)⟩, ⟨36,2,false,(873627/1000000)⟩, ⟨37,4,false,(873627/1000000)⟩, ⟨38,3,false,(861841/1000000)⟩, ⟨39,5,false,(861841/1000000)⟩, ⟨40,1,true,(14411/100000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((13377/50000),(556647/1000000)), ((14411/100000),(86789/200000)), ((565713/1000000),(873627/1000000)), ((86927/200000),(861841/1000000)), ((507877/1000000),(873627/1000000)), ((558081/1000000),(861841/1000000)), ((39449/250000),(86789/200000)), ((13377/50000),(556647/1000000)), ((24139/62500),(220/251)), ((117649/250000),(781757/1000000)), ((44677/62500),1), ((126513/1000000),(137143/250000)), ((100247/500000),(31657/55000)), ((753467/1000000),1)]
def cutGroup7 : List Cut := [⟨21,9,true,(117649/250000)⟩, ⟨22,1,false,(86789/200000)⟩, ⟨23,0,true,(13377/50000)⟩, ⟨41,3,true,(86927/200000)⟩, ⟨24,4,true,(507877/1000000)⟩, ⟨25,2,true,(565713/1000000)⟩, ⟨25,5,true,(558081/1000000)⟩, ⟨26,8,true,(24139/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((13377/50000),(541993/1000000)), ((78243/500000),(86789/200000)), ((565713/1000000),(873627/1000000)), ((86927/200000),(861841/1000000)), ((507877/1000000),(873627/1000000)), ((146847/250000),(861841/1000000)), ((39449/250000),(86789/200000)), ((13377/50000),(556647/1000000)), ((24139/62500),(220/251)), ((117649/250000),(781757/1000000)), ((44677/62500),1), ((129681/1000000),(266959/500000)), ((100247/500000),(31657/55000)), ((753467/1000000),1)]
def cutGroup8 : List Cut := [⟨42,11,false,(54847/100000)⟩, ⟨27,1,true,(78243/500000)⟩, ⟨0,0,false,(542483/1000000)⟩, ⟨0,5,true,(293449/500000)⟩, ⟨1,11,false,(266959/500000)⟩, ⟨2,0,false,(541993/1000000)⟩, ⟨2,5,true,(146847/250000)⟩, ⟨29,11,true,(129681/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((13377/50000),(541993/1000000)), ((78243/500000),(86789/200000)), ((565713/1000000),(872979/1000000)), ((86927/200000),(861841/1000000)), ((507877/1000000),(873627/1000000)), ((146847/250000),(852509/1000000)), ((79491/500000),(86789/200000)), ((75179/250000),(556647/1000000)), ((24139/62500),(220/251)), ((117649/250000),(767689/1000000)), ((92371/125000),1), ((129681/1000000),(266959/500000)), ((243083/1000000),(31657/55000)), ((101081/125000),1)]
def cutGroup9 : List Cut := [⟨30,12,true,(243083/1000000)⟩, ⟨5,2,false,(872979/1000000)⟩, ⟨5,10,true,(92371/125000)⟩, ⟨7,5,false,(852509/1000000)⟩, ⟨7,13,true,(101081/125000)⟩, ⟨31,6,true,(79491/500000)⟩, ⟨12,9,false,(767689/1000000)⟩, ⟨13,7,true,(75179/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((13377/50000),(541993/1000000)), ((78243/500000),(86789/200000)), ((565713/1000000),(435659/500000)), ((86927/200000),(852509/1000000)), ((507877/1000000),(435659/500000)), ((146847/250000),(852509/1000000)), ((163397/1000000),(419787/1000000)), ((75179/250000),(556647/1000000)), ((414849/1000000),(220/251)), ((117649/250000),(767689/1000000)), ((92371/125000),1), ((64899/500000),(266959/500000)), ((243083/1000000),(31657/55000)), ((101081/125000),1)]
def cutGroup10 : List Cut := [⟨32,6,true,(163397/1000000)⟩, ⟨14,6,false,(419787/1000000)⟩, ⟨18,8,true,(414849/1000000)⟩, ⟨33,3,false,(852509/1000000)⟩, ⟨34,4,false,(872979/1000000)⟩, ⟨35,11,true,(64899/500000)⟩, ⟨36,2,false,(435659/500000)⟩, ⟨37,4,false,(435659/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((75179/250000),(541993/1000000)), ((15913/100000),(419787/1000000)), ((565713/1000000),(435659/500000)), ((221199/500000),(851967/1000000)), ((507877/1000000),(435659/500000)), ((146847/250000),(851967/1000000)), ((163397/1000000),(419787/1000000)), ((75179/250000),(541993/1000000)), ((414849/1000000),(220/251)), ((125943/250000),(767689/1000000)), ((92371/125000),1), ((64899/500000),(266959/500000)), ((243083/1000000),(31657/55000)), ((101081/125000),1)]
def cutGroup11 : List Cut := [⟨38,3,false,(851967/1000000)⟩, ⟨39,5,false,(851967/1000000)⟩, ⟨40,1,true,(15913/100000)⟩, ⟨21,9,true,(125943/250000)⟩, ⟨22,1,false,(419787/1000000)⟩, ⟨23,0,true,(75179/250000)⟩, ⟨23,7,false,(541993/1000000)⟩, ⟨41,3,true,(221199/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨24,4,true,(132993/250000)⟩, ⟨25,2,true,(583183/1000000)⟩, ⟨26,8,true,(421779/1000000)⟩, ⟨42,11,false,(514001/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  exact coordinate_bounds p hs hstate31


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (9,2,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-195298620269/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((153670245689/2750000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((72341223139/1960937500000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((150001822723/2750000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-10632350673/50000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-40388605351/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((9615769427717/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-135639996477/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((13050492673/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((1546991713/100000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1048495757473/11000000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-126893377069/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-490988171/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,8,1) true) :: tb13
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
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
          [(1,[5, 10]), (-1,[0, 10])] ((551251/1000000))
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

def seeds : List Endpoint := [⟨149, false, (2728360843/5500000000)⟩, ⟨458, false, (94159165697/250000000000)⟩, ⟨145, false, (26947219841/50000000000)⟩, ⟨134, false, (851967/1000000)⟩, ⟨129, false, (6077709482481/11000000000000)⟩, ⟨125, false, (804476511477/1000000000000)⟩, ⟨249, false, (401864680353/500000000000)⟩, ⟨124, false, (851967/1000000)⟩, ⟨245, false, (168981361221/250000000000)⟩, ⟨123, false, (151690168449/250000000000)⟩, ⟨234, false, (151690168449/250000000000)⟩, ⟨18, false, (551251/1000000)⟩, ⟨48, false, (722169/1000000)⟩, ⟨14, false, (551251/1000000)⟩, ⟨45, false, (77989142887/125000000000)⟩, ⟨13, false, (240157459409/500000000000)⟩, ⟨29, false, (5546493709799/11000000000000)⟩, ⟨27, false, (4469352060461/7843750000000)⟩, ⟨12, false, (231408003537/1000000000000)⟩, ⟨24, false, (336058027769/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148033/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (539552917963/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (9881480229/50000000000)⟩, ⟨134, true, (23052780159/50000000000)⟩, ⟨345, true, (64341/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (47266614587/125000000000)⟩, ⟨249, true, (357681101337/1100000000000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (16163092833/50000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (2728360843/5500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((2728360843/5500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (94159165697/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((94159165697/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (26947219841/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((26947219841/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (851967/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((851967/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (6077709482481/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6077709482481/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (804476511477/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((804476511477/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (401864680353/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((401864680353/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (851967/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((851967/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (168981361221/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((168981361221/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (151690168449/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((151690168449/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (151690168449/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((151690168449/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (551251/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((551251/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (722169/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((722169/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (551251/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((551251/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (77989142887/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((77989142887/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (240157459409/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((240157459409/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (5546493709799/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((5546493709799/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (4469352060461/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((4469352060461/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (231408003537/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((231408003537/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (336058027769/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((336058027769/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (148033/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-148033/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (539552917963/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-539552917963/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (9881480229/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-9881480229/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (23052780159/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23052780159/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (64341/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-64341/500000))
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
    floor_seed hs (2,5,1) true (47266614587/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-47266614587/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (357681101337/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-357681101337/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (16163092833/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-16163092833/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(-1,[47, 178]), (1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (2,7,5,9,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (1,7,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(1,[14, 478]), (-1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,7,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [60, 58, 34], ⟨34, true, (383629/1000000)⟩⟩, ⟨.polynomial 1, [14, 58, 27], ⟨17, false, (365251/1000000)⟩⟩, ⟨.polynomial 2, [47, 39, 46, 42, 6], ⟨246, true, (34309/200000)⟩⟩, ⟨.polynomial 3, [51, 36, 50, 38, 13], ⟨138, true, (11343/100000)⟩⟩, ⟨.polynomial 4, [71, 30, 61, 49, 17], ⟨247, true, (171619/1000000)⟩⟩, ⟨.polynomial 5, [4, 31, 62, 40, 18], ⟨347, true, (17813/125000)⟩⟩, ⟨.polynomial 6, [52, 29, 49, 34, 8], ⟨259, true, (56697/500000)⟩⟩, ⟨.polynomial 7, [43, 30, 39, 35, 9], ⟨359, true, (11531/100000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (11531/100000)⟩, ⟨259, true, (56697/500000)⟩, ⟨347, true, (17813/125000)⟩, ⟨247, true, (171619/1000000)⟩, ⟨138, true, (11343/100000)⟩, ⟨246, true, (34309/200000)⟩, ⟨17, false, (365251/1000000)⟩, ⟨34, true, (383629/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 31, 47, 38, 13], ⟨149, true, (131567/1000000)⟩⟩, ⟨.polynomial 9, [66, 29, 58, 35, 7], ⟨478, true, (47359/500000)⟩⟩, ⟨.polynomial 10, [50, 65, 47, 69, 49, 68, 29], ⟨169, true, (57907/500000)⟩⟩, ⟨.polynomial 11, [70, 52, 37, 77, 68, 54, 19], ⟨17, true, (128801/1000000)⟩⟩, ⟨.polynomial 12, [39, 53, 37, 55, 38, 54, 20], ⟨167, true, (10321/100000)⟩⟩, ⟨.polynomial 13, [41, 76, 67, 8, 68, 54, 27], ⟨279, true, (27189/250000)⟩⟩, ⟨.polynomial 14, [72, 10, 64, 49, 70, 45, 29], ⟨468, true, (82627/500000)⟩⟩, ⟨.polynomial 15, [78, 6, 1, 74, 77, 41, 22], ⟨79, true, (21831/200000)⟩⟩]
def state1 : List Endpoint := [⟨79, true, (21831/200000)⟩, ⟨468, true, (82627/500000)⟩, ⟨279, true, (27189/250000)⟩, ⟨167, true, (10321/100000)⟩, ⟨17, true, (128801/1000000)⟩, ⟨169, true, (57907/500000)⟩, ⟨478, true, (47359/500000)⟩, ⟨149, true, (131567/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [61, 38, 7, 57, 55, 45, 22], ⟨157, true, (12781/100000)⟩⟩, ⟨.polynomial 17, [81, 75, 14], ⟨24, true, (71509/200000)⟩⟩, ⟨.polynomial 18, [75, 6, 44], ⟨14, true, (314801/1000000)⟩⟩, ⟨.polynomial 19, [77, 69, 4], ⟨48, true, (175627/500000)⟩⟩, ⟨.polynomial 20, [77, 4, 44], ⟨49, true, (59031/200000)⟩⟩, ⟨.polynomial 21, [28, 16, 47], ⟨127, false, (146837/250000)⟩⟩, ⟨.polynomial 22, [62, 60, 9], ⟨127, true, (28921/100000)⟩⟩, ⟨.polynomial 23, [63, 60, 12], ⟨129, true, (150907/500000)⟩⟩]
def state2 : List Endpoint := [⟨129, true, (150907/500000)⟩, ⟨127, true, (28921/100000)⟩, ⟨127, false, (146837/250000)⟩, ⟨49, true, (59031/200000)⟩, ⟨48, true, (175627/500000)⟩, ⟨14, true, (314801/1000000)⟩, ⟨24, true, (71509/200000)⟩, ⟨157, true, (12781/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [50, 14, 44], ⟨148, true, (140359/500000)⟩⟩, ⟨.polynomial 25, [88, 41], ⟨279, true, (141483/1000000)⟩⟩, ⟨.polynomial 26, [7, 40], ⟨15, true, (15351/125000)⟩⟩, ⟨.polynomial 27, [4, 36], ⟨137, true, (58837/500000)⟩⟩, ⟨.polynomial 28, [4, 6], ⟨179, true, (128529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [46, 67, 80, 93, 81, 5, 0], ⟨169, true, (1661/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [45, 61, 83, 90, 10, 63, 5], ⟨468, true, (3587/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [44, 57, 19, 88, 50, 49], ⟨27, false, (31/64)⟩⟩]
def state3 : List Endpoint := [⟨27, false, (31/64)⟩, ⟨468, true, (3587/20000)⟩, ⟨169, true, (1661/12500)⟩, ⟨179, true, (128529/1000000)⟩, ⟨137, true, (58837/500000)⟩, ⟨15, true, (15351/125000)⟩, ⟨279, true, (141483/1000000)⟩, ⟨148, true, (140359/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨27, false, (31/64)⟩, ⟨468, true, (3587/20000)⟩, ⟨169, true, (1661/12500)⟩, ⟨137, true, (58837/500000)⟩, ⟨15, true, (15351/125000)⟩, ⟨279, true, (141483/1000000)⟩, ⟨148, true, (140359/500000)⟩, ⟨127, true, (28921/100000)⟩, ⟨49, true, (59031/200000)⟩, ⟨48, true, (175627/500000)⟩, ⟨14, true, (314801/1000000)⟩, ⟨24, true, (71509/200000)⟩, ⟨157, true, (12781/100000)⟩, ⟨17, true, (128801/1000000)⟩, ⟨359, true, (11531/100000)⟩, ⟨259, true, (56697/500000)⟩, ⟨347, true, (17813/125000)⟩, ⟨149, false, (2728360843/5500000000)⟩, ⟨458, false, (94159165697/250000000000)⟩, ⟨134, false, (851967/1000000)⟩, ⟨129, false, (6077709482481/11000000000000)⟩, ⟨125, false, (804476511477/1000000000000)⟩, ⟨249, false, (401864680353/500000000000)⟩, ⟨124, false, (851967/1000000)⟩, ⟨245, false, (168981361221/250000000000)⟩, ⟨234, false, (151690168449/250000000000)⟩, ⟨18, false, (551251/1000000)⟩, ⟨48, false, (722169/1000000)⟩, ⟨14, false, (551251/1000000)⟩, ⟨45, false, (77989142887/125000000000)⟩, ⟨13, false, (240157459409/500000000000)⟩, ⟨29, false, (5546493709799/11000000000000)⟩, ⟨24, false, (336058027769/500000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148033/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23052780159/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 20, 24, 25, 26, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 65, 67, 69, 70, 72, 73, 77, 79, 80, 82, 83, 84, 85, 86, 89, 90, 92, 93, 94, 96, 97, 100] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [28, 38, 13, 57, 11, 49], ⟨247, true, (177403/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [29, 39, 14, 58, 64, 24], ⟨127, false, (137203/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [30, 40, 15, 59, 11, 8], ⟨478, true, (53309/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [30, 4, 55, 61, 32, 21], ⟨456, false, (511723/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [30, 38, 56, 59, 68, 55, 54], ⟨236, true, (124379/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [29, 45, 53, 4, 66, 13, 61], ⟨79, true, (29281/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [29, 44, 13, 5, 21, 45, 41], ⟨579, true, (47613/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [27, 9, 52, 54, 55, 19, 0], ⟨567, true, (99233/1000000)⟩⟩]
def state4 : List Endpoint := [⟨567, true, (99233/1000000)⟩, ⟨579, true, (47613/500000)⟩, ⟨79, true, (29281/200000)⟩, ⟨236, true, (124379/1000000)⟩, ⟨456, false, (511723/1000000)⟩, ⟨478, true, (53309/500000)⟩, ⟨127, false, (137203/250000)⟩, ⟨247, true, (177403/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [27, 46, 11, 24, 22, 47, 43], ⟨579, true, (19087/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [5, 1, 46, 49, 19, 13, 64], ⟨17, true, (35357/250000)⟩⟩, ⟨.polynomial 1, [67, 0, 48], ⟨14, true, (81857/250000)⟩⟩, ⟨.polynomial 29, [69, 63, 12], ⟨48, true, (7307/20000)⟩⟩, ⟨.polynomial 30, [69, 6, 48], ⟨49, true, (66481/200000)⟩⟩, ⟨.polynomial 31, [8, 60, 55], ⟨123, true, (310379/1000000)⟩⟩, ⟨.polynomial 32, [13, 19, 50], ⟨249, true, (205943/500000)⟩⟩, ⟨.polynomial 33, [62, 60, 17], ⟨129, true, (1993/6250)⟩⟩]
def state5 : List Endpoint := [⟨129, true, (1993/6250)⟩, ⟨249, true, (205943/500000)⟩, ⟨123, true, (310379/1000000)⟩, ⟨49, true, (66481/200000)⟩, ⟨48, true, (7307/20000)⟩, ⟨14, true, (81857/250000)⟩, ⟨17, true, (35357/250000)⟩, ⟨579, true, (19087/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 34, [54, 13, 49], ⟨148, true, (146309/500000)⟩⟩, ⟨.polynomial 2, [66, 62, 2, 64, 37], ⟨246, true, (93071/500000)⟩⟩, ⟨.polynomial 3, [4, 61, 68, 62, 43], ⟨138, true, (739/6250)⟩⟩, ⟨.polynomial 35, [76, 2, 7, 57, 47], ⟨478, true, (111003/1000000)⟩⟩, ⟨.polynomial 8, [69, 55, 4, 61, 41], ⟨149, true, (69453/500000)⟩⟩, ⟨.polynomial 36, [6, 56, 5, 60, 38], ⟨259, true, (137/1000)⟩⟩, ⟨.polynomial 10, [69, 9, 67, 11, 6, 80, 54], ⟨169, true, (135423/1000000)⟩⟩, ⟨.polynomial 37, [78, 28, 76, 7, 13, 68, 54], ⟨167, true, (55497/500000)⟩⟩]
def state6 : List Endpoint := [⟨167, true, (55497/500000)⟩, ⟨169, true, (135423/1000000)⟩, ⟨259, true, (137/1000)⟩, ⟨149, true, (69453/500000)⟩, ⟨478, true, (111003/1000000)⟩, ⟨138, true, (739/6250)⟩, ⟨246, true, (93071/500000)⟩, ⟨148, true, (146309/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨167, true, (55497/500000)⟩, ⟨169, true, (135423/1000000)⟩, ⟨259, true, (137/1000)⟩, ⟨149, true, (69453/500000)⟩, ⟨478, true, (111003/1000000)⟩, ⟨138, true, (739/6250)⟩, ⟨246, true, (93071/500000)⟩, ⟨129, true, (1993/6250)⟩, ⟨48, true, (7307/20000)⟩, ⟨14, true, (81857/250000)⟩, ⟨17, true, (35357/250000)⟩, ⟨579, true, (19087/200000)⟩, ⟨456, false, (511723/1000000)⟩, ⟨127, false, (137203/250000)⟩, ⟨27, false, (31/64)⟩, ⟨279, true, (141483/1000000)⟩, ⟨149, false, (2728360843/5500000000)⟩, ⟨129, false, (6077709482481/11000000000000)⟩, ⟨125, false, (804476511477/1000000000000)⟩, ⟨249, false, (401864680353/500000000000)⟩, ⟨124, false, (851967/1000000)⟩, ⟨14, false, (551251/1000000)⟩, ⟨45, false, (77989142887/125000000000)⟩, ⟨13, false, (240157459409/500000000000)⟩, ⟨29, false, (5546493709799/11000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148033/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23052780159/50000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 8, 12, 13, 14, 15, 20, 22, 24, 29, 41, 44, 45, 46, 47, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 86, 87] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 14, [47, 5, 42, 35, 8, 33, 23], ⟨468, true, (36581/200000)⟩⟩, ⟨.polynomial 16, [41, 12, 4, 40, 8, 32, 20], ⟨157, true, (8461/62500)⟩⟩, ⟨.polynomial 17, [52, 49, 8], ⟨24, true, (186071/500000)⟩⟩, ⟨.polynomial 19, [50, 45, 2], ⟨48, true, (73781/200000)⟩⟩, ⟨.polynomial 22, [42, 41, 4], ⟨127, true, (148497/500000)⟩⟩, ⟨.polynomial 23, [43, 41, 6], ⟨129, true, (321423/1000000)⟩⟩, ⟨.polynomial 24, [35, 10, 31], ⟨148, true, (297003/1000000)⟩⟩, ⟨.polynomial 26, [16, 29], ⟨15, true, (63867/500000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (63867/500000)⟩, ⟨148, true, (297003/1000000)⟩, ⟨129, true, (321423/1000000)⟩, ⟨127, true, (148497/500000)⟩, ⟨48, true, (73781/200000)⟩, ⟨24, true, (186071/500000)⟩, ⟨157, true, (8461/62500)⟩, ⟨468, true, (36581/200000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 28, [2, 21], ⟨179, true, (37247/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [23, 46, 52, 59, 53, 3, 0], ⟨169, true, (73803/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [33, 43, 55, 58, 6, 44, 3], ⟨468, true, (185921/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [32, 40, 21, 57, 8, 51], ⟨247, true, (35973/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [33, 41, 22, 58, 8, 5], ⟨478, true, (112343/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [33, 42, 8, 1, 15, 43, 39], ⟨579, true, (97803/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [31, 4, 50, 52, 53, 12, 0], ⟨567, true, (100941/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [27, 0, 43, 46, 24, 7, 60], ⟨17, true, (29111/200000)⟩⟩]
def state8 : List Endpoint := [⟨17, true, (29111/200000)⟩, ⟨567, true, (100941/1000000)⟩, ⟨579, true, (97803/1000000)⟩, ⟨478, true, (112343/1000000)⟩, ⟨247, true, (35973/200000)⟩, ⟨468, true, (185921/1000000)⟩, ⟨169, true, (73803/500000)⟩, ⟨179, true, (37247/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [62, 0, 45], ⟨14, true, (66311/200000)⟩⟩, ⟨.polynomial 29, [64, 59, 6], ⟨48, true, (371921/1000000)⟩⟩, ⟨.polynomial 32, [6, 33, 45], ⟨249, true, (103587/250000)⟩⟩, ⟨.polynomial 33, [57, 55, 9], ⟨129, true, (166803/500000)⟩⟩, ⟨.polynomial 34, [49, 7, 45], ⟨148, true, (298343/1000000)⟩⟩, ⟨.polynomial 2, [61, 57, 2, 59, 38], ⟨246, true, (186557/1000000)⟩⟩, ⟨.polynomial 35, [68, 1, 4, 51, 43], ⟨478, true, (56539/500000)⟩⟩, ⟨.polynomial 8, [63, 49, 3, 55, 41], ⟨149, true, (28323/200000)⟩⟩]
def state9 : List Endpoint := [⟨149, true, (28323/200000)⟩, ⟨478, true, (56539/500000)⟩, ⟨246, true, (186557/1000000)⟩, ⟨148, true, (298343/1000000)⟩, ⟨129, true, (166803/500000)⟩, ⟨249, true, (103587/250000)⟩, ⟨48, true, (371921/1000000)⟩, ⟨14, true, (66311/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 36, [5, 50, 4, 54, 40], ⟨259, true, (70111/500000)⟩⟩, ⟨.polynomial 37, [70, 40, 68, 5, 9, 61, 49], ⟨167, true, (14309/125000)⟩⟩, ⟨.polynomial 16, [66, 12, 2, 65, 6, 57, 45], ⟨157, true, (69719/500000)⟩⟩, ⟨.polynomial 17, [77, 74, 5], ⟨24, true, (372557/1000000)⟩⟩, ⟨.polynomial 22, [66, 65, 2], ⟨127, true, (37559/125000)⟩⟩, ⟨.polynomial 24, [58, 6, 54], ⟨148, true, (149539/500000)⟩⟩, ⟨.polynomial 26, [13, 52], ⟨15, true, (2021/15625)⟩⟩, ⟨.polynomial 28, [11, 44], ⟨179, true, (30927/200000)⟩⟩]
def state10 : List Endpoint := [⟨179, true, (30927/200000)⟩, ⟨15, true, (2021/15625)⟩, ⟨148, true, (149539/500000)⟩, ⟨127, true, (37559/125000)⟩, ⟨24, true, (372557/1000000)⟩, ⟨157, true, (69719/500000)⟩, ⟨167, true, (14309/125000)⟩, ⟨259, true, (70111/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨179, true, (30927/200000)⟩, ⟨15, true, (2021/15625)⟩, ⟨148, true, (149539/500000)⟩, ⟨127, true, (37559/125000)⟩, ⟨24, true, (372557/1000000)⟩, ⟨157, true, (69719/500000)⟩, ⟨259, true, (70111/500000)⟩, ⟨129, true, (166803/500000)⟩, ⟨48, true, (371921/1000000)⟩, ⟨14, true, (66311/200000)⟩, ⟨17, true, (29111/200000)⟩, ⟨456, false, (511723/1000000)⟩, ⟨127, false, (137203/250000)⟩, ⟨27, false, (31/64)⟩, ⟨279, true, (141483/1000000)⟩, ⟨149, false, (2728360843/5500000000)⟩, ⟨129, false, (6077709482481/11000000000000)⟩, ⟨125, false, (804476511477/1000000000000)⟩, ⟨249, false, (401864680353/500000000000)⟩, ⟨124, false, (851967/1000000)⟩, ⟨14, false, (551251/1000000)⟩, ⟨45, false, (77989142887/125000000000)⟩, ⟨13, false, (240157459409/500000000000)⟩, ⟨29, false, (5546493709799/11000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148033/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 7, 12, 14, 15, 16, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [13, 35, 41, 48, 42, 7, 0], ⟨169, true, (15103/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [23, 33, 44, 47, 9, 34, 3], ⟨468, true, (93453/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [22, 30, 12, 46, 6, 40], ⟨247, true, (35987/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [23, 31, 13, 47, 11, 5], ⟨478, true, (56601/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [23, 32, 7, 1, 10, 33, 29], ⟨579, true, (49077/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [21, 4, 39, 41, 42, 10, 0], ⟨567, true, (101683/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [17, 0, 33, 36, 15, 7, 49], ⟨17, true, (147007/1000000)⟩⟩, ⟨.polynomial 1, [51, 0, 35], ⟨14, true, (333007/1000000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (333007/1000000)⟩, ⟨17, true, (147007/1000000)⟩, ⟨567, true, (101683/1000000)⟩, ⟨579, true, (49077/500000)⟩, ⟨478, true, (56601/500000)⟩, ⟨247, true, (35987/200000)⟩, ⟨468, true, (93453/500000)⟩, ⟨169, true, (15103/100000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 29, [53, 48, 6], ⟨48, true, (186453/500000)⟩⟩, ⟨.polynomial 32, [6, 23, 35], ⟨249, true, (207209/500000)⟩⟩, ⟨.polynomial 33, [46, 44, 9], ⟨129, true, (33703/100000)⟩⟩, ⟨.polynomial 34, [39, 7, 35], ⟨148, true, (149601/500000)⟩⟩, ⟨.polynomial 2, [50, 46, 2, 48, 28], ⟨246, true, (23321/125000)⟩⟩, ⟨.polynomial 35, [57, 1, 4, 41, 33], ⟨478, true, (113389/1000000)⟩⟩, ⟨.polynomial 8, [52, 39, 3, 45, 31], ⟨149, true, (28449/200000)⟩⟩, ⟨.polynomial 36, [5, 40, 4, 44, 30], ⟨259, true, (140877/1000000)⟩⟩]
def state12 : List Endpoint := [⟨259, true, (140877/1000000)⟩, ⟨149, true, (28449/200000)⟩, ⟨478, true, (113389/1000000)⟩, ⟨246, true, (23321/125000)⟩, ⟨148, true, (149601/500000)⟩, ⟨129, true, (33703/100000)⟩, ⟨249, true, (207209/500000)⟩, ⟨48, true, (186453/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [59, 30, 57, 5, 9, 50, 39], ⟨167, true, (115371/1000000)⟩⟩, ⟨.polynomial 16, [55, 12, 2, 54, 6, 47, 35], ⟨157, true, (14021/100000)⟩⟩, ⟨.polynomial 17, [66, 63, 5], ⟨24, true, (46571/125000)⟩⟩, ⟨.polynomial 22, [55, 54, 2], ⟨127, true, (301371/1000000)⟩⟩, ⟨.polynomial 24, [48, 6, 44], ⟨148, true, (299389/1000000)⟩⟩, ⟨.polynomial 26, [13, 42], ⟨15, true, (12991/100000)⟩⟩, ⟨.polynomial 28, [11, 34], ⟨179, true, (78111/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [36, 58, 64, 71, 65, 12, 0], ⟨169, true, (18999/125000)⟩⟩]
def state13 : List Endpoint := [⟨169, true, (18999/125000)⟩, ⟨179, true, (78111/500000)⟩, ⟨15, true, (12991/100000)⟩, ⟨148, true, (299389/1000000)⟩, ⟨127, true, (301371/1000000)⟩, ⟨24, true, (46571/125000)⟩, ⟨157, true, (14021/100000)⟩, ⟨167, true, (115371/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [46, 56, 67, 70, 15, 57, 3], ⟨468, true, (187157/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [45, 53, 18, 69, 6, 63], ⟨247, true, (179937/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [46, 54, 19, 70, 17, 5], ⟨478, true, (5671/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 55, 7, 1, 11, 56, 52], ⟨579, true, (49113/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [44, 4, 62, 64, 65, 10, 0], ⟨567, true, (50913/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [40, 0, 56, 59, 21, 7, 72], ⟨17, true, (73733/500000)⟩⟩, ⟨.polynomial 1, [74, 0, 58], ⟨14, true, (166733/500000)⟩⟩, ⟨.polynomial 29, [76, 71, 6], ⟨48, true, (373157/1000000)⟩⟩]
def state14 : List Endpoint := [⟨48, true, (373157/1000000)⟩, ⟨14, true, (166733/500000)⟩, ⟨17, true, (73733/500000)⟩, ⟨567, true, (50913/500000)⟩, ⟨579, true, (49113/500000)⟩, ⟨478, true, (5671/50000)⟩, ⟨247, true, (179937/1000000)⟩, ⟨468, true, (187157/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨48, true, (373157/1000000)⟩, ⟨14, true, (166733/500000)⟩, ⟨17, true, (73733/500000)⟩, ⟨579, true, (49113/500000)⟩, ⟨478, true, (5671/50000)⟩, ⟨247, true, (179937/1000000)⟩, ⟨169, true, (18999/125000)⟩, ⟨456, false, (511723/1000000)⟩, ⟨127, false, (137203/250000)⟩, ⟨27, false, (31/64)⟩, ⟨279, true, (141483/1000000)⟩, ⟨149, false, (2728360843/5500000000)⟩, ⟨129, false, (6077709482481/11000000000000)⟩, ⟨125, false, (804476511477/1000000000000)⟩, ⟨249, false, (401864680353/500000000000)⟩, ⟨124, false, (851967/1000000)⟩, ⟨14, false, (551251/1000000)⟩, ⟨45, false, (77989142887/125000000000)⟩, ⟨13, false, (240157459409/500000000000)⟩, ⟨29, false, (5546493709799/11000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148033/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 4, 5, 6, 8, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [5, 10, 22], ⟨249, true, (20721/50000)⟩⟩, ⟨.polynomial 33, [33, 31, 7], ⟨129, true, (42249/125000)⟩⟩, ⟨.polynomial 34, [26, 6, 22], ⟨148, true, (14971/50000)⟩⟩, ⟨.polynomial 35, [43, 0, 3, 27, 19], ⟨478, true, (28367/250000)⟩⟩, ⟨.polynomial 8, [38, 25, 2, 31, 17], ⟨149, true, (142423/1000000)⟩⟩, ⟨.polynomial 36, [4, 26, 3, 30, 16], ⟨259, true, (70529/500000)⟩⟩, ⟨.polynomial 37, [45, 16, 43, 4, 8, 36, 25], ⟨167, true, (115633/1000000)⟩⟩, ⟨.polynomial 16, [41, 10, 2, 40, 5, 33, 21], ⟨157, true, (35101/250000)⟩⟩]
def state15 : List Endpoint := [⟨157, true, (35101/250000)⟩, ⟨167, true, (115633/1000000)⟩, ⟨259, true, (70529/500000)⟩, ⟨149, true, (142423/1000000)⟩, ⟨478, true, (28367/250000)⟩, ⟨148, true, (14971/50000)⟩, ⟨129, true, (42249/125000)⟩, ⟨249, true, (20721/50000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 22, [40, 39, 1], ⟨127, true, (301633/1000000)⟩⟩, ⟨.polynomial 24, [33, 5, 29], ⟨148, true, (74867/250000)⟩⟩, ⟨.polynomial 26, [11, 27], ⟨15, true, (130089/1000000)⟩⟩, ⟨.polynomial 28, [9, 19], ⟨179, true, (39167/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [21, 43, 49, 56, 50, 10, 0], ⟨169, true, (76131/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [31, 41, 52, 55, 13, 42, 3], ⟨468, true, (187221/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [30, 38, 16, 54, 14, 4], ⟨478, true, (28369/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [30, 39, 6, 20, 9, 40, 36], ⟨579, true, (19649/200000)⟩⟩]
def state16 : List Endpoint := [⟨579, true, (19649/200000)⟩, ⟨478, true, (28369/250000)⟩, ⟨468, true, (187221/1000000)⟩, ⟨169, true, (76131/500000)⟩, ⟨179, true, (39167/250000)⟩, ⟨15, true, (130089/1000000)⟩, ⟨148, true, (74867/250000)⟩, ⟨127, true, (301633/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [28, 3, 46, 48, 49, 8, 0], ⟨567, true, (101861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [24, 0, 40, 43, 18, 6, 56], ⟨17, true, (73803/500000)⟩⟩, ⟨.polynomial 1, [58, 0, 42], ⟨14, true, (166803/500000)⟩⟩, ⟨.polynomial 29, [60, 55, 5], ⟨48, true, (373221/1000000)⟩⟩, ⟨.polynomial 33, [52, 50, 7], ⟨129, true, (169131/500000)⟩⟩, ⟨.polynomial 34, [45, 6, 41], ⟨148, true, (74869/250000)⟩⟩, ⟨.polynomial 35, [62, 0, 2, 46, 38], ⟨478, true, (7093/62500)⟩⟩, ⟨.polynomial 8, [57, 44, 2, 50, 36], ⟨149, true, (17809/125000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (17809/125000)⟩, ⟨478, true, (7093/62500)⟩, ⟨148, true, (74869/250000)⟩, ⟨129, true, (169131/500000)⟩, ⟨48, true, (373221/1000000)⟩, ⟨14, true, (166803/500000)⟩, ⟨17, true, (73803/500000)⟩, ⟨567, true, (101861/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 36, [23, 45, 3, 49, 35], ⟨259, true, (141109/1000000)⟩⟩, ⟨.polynomial 37, [64, 35, 62, 4, 7, 55, 44], ⟨167, true, (115709/1000000)⟩⟩, ⟨.polynomial 16, [60, 10, 2, 59, 5, 52, 40], ⟨157, true, (70229/500000)⟩⟩, ⟨.polynomial 22, [59, 58, 1], ⟨127, true, (301709/1000000)⟩⟩, ⟨.polynomial 24, [52, 5, 48], ⟨148, true, (9359/31250)⟩⟩, ⟨.polynomial 26, [10, 46], ⟨15, true, (4067/31250)⟩⟩, ⟨.polynomial 28, [9, 38], ⟨179, true, (156793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [40, 62, 68, 75, 69, 10, 0], ⟨169, true, (76169/500000)⟩⟩]
def state18 : List Endpoint := [⟨169, true, (76169/500000)⟩, ⟨179, true, (156793/1000000)⟩, ⟨15, true, (4067/31250)⟩, ⟨148, true, (9359/31250)⟩, ⟨127, true, (301709/1000000)⟩, ⟨157, true, (70229/500000)⟩, ⟨167, true, (115709/1000000)⟩, ⟨259, true, (141109/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [50, 60, 71, 74, 12, 61, 3], ⟨468, true, (93619/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [49, 57, 15, 73, 13, 4], ⟨478, true, (11349/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [49, 58, 6, 39, 9, 59, 55], ⟨579, true, (98251/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [47, 3, 65, 67, 68, 8, 0], ⟨567, true, (101871/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [43, 0, 59, 62, 17, 6, 75], ⟨17, true, (147649/1000000)⟩⟩, ⟨.polynomial 1, [77, 0, 61], ⟨14, true, (333649/1000000)⟩⟩, ⟨.polynomial 29, [79, 74, 5], ⟨48, true, (186619/500000)⟩⟩, ⟨.polynomial 33, [71, 69, 7], ⟨129, true, (169169/500000)⟩⟩]
def state19 : List Endpoint := [⟨129, true, (169169/500000)⟩, ⟨48, true, (186619/500000)⟩, ⟨14, true, (333649/1000000)⟩, ⟨17, true, (147649/1000000)⟩, ⟨567, true, (101871/1000000)⟩, ⟨579, true, (98251/1000000)⟩, ⟨478, true, (11349/100000)⟩, ⟨468, true, (93619/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨129, true, (169169/500000)⟩, ⟨48, true, (186619/500000)⟩, ⟨14, true, (333649/1000000)⟩, ⟨17, true, (147649/1000000)⟩, ⟨579, true, (98251/1000000)⟩, ⟨478, true, (11349/100000)⟩, ⟨249, true, (20721/50000)⟩, ⟨247, true, (179937/1000000)⟩, ⟨456, false, (511723/1000000)⟩, ⟨127, false, (137203/250000)⟩, ⟨27, false, (31/64)⟩, ⟨279, true, (141483/1000000)⟩, ⟨149, false, (2728360843/5500000000)⟩, ⟨129, false, (6077709482481/11000000000000)⟩, ⟨125, false, (804476511477/1000000000000)⟩, ⟨249, false, (401864680353/500000000000)⟩, ⟨124, false, (851967/1000000)⟩, ⟨14, false, (551251/1000000)⟩, ⟨45, false, (77989142887/125000000000)⟩, ⟨13, false, (240157459409/500000000000)⟩, ⟨29, false, (5546493709799/11000000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (148033/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 5, 6, 39, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 34, [24, 5, 21], ⟨148, true, (29949/100000)⟩⟩, ⟨.polynomial 35, [41, 0, 2, 25, 18], ⟨478, true, (56747/500000)⟩⟩, ⟨.polynomial 8, [36, 24, 2, 29, 16], ⟨149, true, (71243/500000)⟩⟩, ⟨.polynomial 36, [9, 25, 3, 28, 15], ⟨259, true, (141123/1000000)⟩⟩, ⟨.polynomial 37, [43, 15, 41, 4, 7, 34, 24], ⟨167, true, (115731/1000000)⟩⟩, ⟨.polynomial 16, [39, 9, 2, 38, 5, 31, 20], ⟨157, true, (140473/1000000)⟩⟩, ⟨.polynomial 22, [38, 37, 1], ⟨127, true, (301731/1000000)⟩⟩, ⟨.polynomial 24, [31, 5, 28], ⟨148, true, (149747/500000)⟩⟩]
def state20 : List Endpoint := [⟨148, true, (149747/500000)⟩, ⟨127, true, (301731/1000000)⟩, ⟨157, true, (140473/1000000)⟩, ⟨167, true, (115731/1000000)⟩, ⟨259, true, (141123/1000000)⟩, ⟨149, true, (71243/500000)⟩, ⟨478, true, (56747/500000)⟩, ⟨148, true, (29949/100000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 26, [10, 26], ⟨15, true, (130161/1000000)⟩⟩, ⟨.polynomial 28, [9, 18], ⟨179, true, (39207/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [20, 41, 47, 54, 48, 10, 0], ⟨169, true, (152359/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [30, 39, 50, 53, 12, 40, 3], ⟨468, true, (93621/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [28, 36, 5, 19, 8, 37, 34], ⟨579, true, (98253/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [26, 2, 43, 45, 46, 7, 0], ⟨567, true, (50937/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [22, 0, 37, 40, 16, 5, 53], ⟨17, true, (73831/500000)⟩⟩, ⟨.polynomial 1, [55, 0, 39], ⟨14, true, (166831/500000)⟩⟩]
def state21 : List Endpoint := [⟨14, true, (166831/500000)⟩, ⟨17, true, (73831/500000)⟩, ⟨567, true, (50937/500000)⟩, ⟨579, true, (98253/1000000)⟩, ⟨468, true, (93621/500000)⟩, ⟨169, true, (152359/1000000)⟩, ⟨179, true, (39207/250000)⟩, ⟨15, true, (130161/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 29, [57, 52, 4], ⟨48, true, (186621/500000)⟩⟩, ⟨.polynomial 33, [49, 47, 6], ⟨129, true, (338359/1000000)⟩⟩, ⟨.polynomial 35, [58, 10, 1, 42, 35], ⟨478, true, (22699/200000)⟩⟩, ⟨.polynomial 8, [53, 41, 1, 46, 33], ⟨149, true, (14249/100000)⟩⟩, ⟨.polynomial 16, [54, 7, 0, 53, 2, 46, 35], ⟨157, true, (70239/500000)⟩⟩, ⟨.polynomial 24, [45, 2, 42], ⟨148, true, (59899/200000)⟩⟩, ⟨.polynomial 26, [6, 40], ⟨15, true, (65083/500000)⟩⟩, ⟨.polynomial 28, [5, 32], ⟨179, true, (78419/500000)⟩⟩]
def state22 : List Endpoint := [⟨179, true, (78419/500000)⟩, ⟨15, true, (65083/500000)⟩, ⟨148, true, (59899/200000)⟩, ⟨157, true, (70239/500000)⟩, ⟨149, true, (14249/100000)⟩, ⟨478, true, (22699/200000)⟩, ⟨129, true, (338359/1000000)⟩, ⟨48, true, (186621/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨179, true, (78419/500000)⟩, ⟨15, true, (65083/500000)⟩, ⟨148, true, (59899/200000)⟩, ⟨157, true, (70239/500000)⟩, ⟨478, true, (22699/200000)⟩, ⟨129, true, (338359/1000000)⟩, ⟨48, true, (186621/500000)⟩, ⟨14, true, (166831/500000)⟩, ⟨579, true, (98253/1000000)⟩, ⟨456, false, (511723/1000000)⟩, ⟨127, false, (137203/250000)⟩, ⟨27, false, (31/64)⟩, ⟨129, false, (6077709482481/11000000000000)⟩, ⟨45, false, (77989142887/125000000000)⟩, ⟨13, false, (240157459409/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 5, 6, 7, 8, 11, 32, 33, 34, 37, 42, 43, 46, 47, 48, 50, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [11, 22, 27, 34, 28, 5, 0], ⟨169, true, (30473/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [15, 20, 30, 33, 7, 21, 3], ⟨468, true, (187243/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [14, 1, 23, 25, 26, 5, 10], ⟨567, true, (163/1600)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [12, 0, 19, 21, 10, 4, 32], ⟨17, true, (73833/500000)⟩⟩, ⟨.polynomial 1, [34, 0, 21], ⟨14, true, (166833/500000)⟩⟩, ⟨.polynomial 29, [36, 31, 3], ⟨48, true, (373243/1000000)⟩⟩, ⟨.polynomial 33, [29, 27, 5], ⟨129, true, (67673/200000)⟩⟩, ⟨.polynomial 26, [2, 20], ⟨15, true, (130167/1000000)⟩⟩]
def state23 : List Endpoint := [⟨15, true, (130167/1000000)⟩, ⟨129, true, (67673/200000)⟩, ⟨48, true, (373243/1000000)⟩, ⟨14, true, (166833/500000)⟩, ⟨17, true, (73833/500000)⟩, ⟨567, true, (163/1600)⟩, ⟨468, true, (187243/1000000)⟩, ⟨169, true, (30473/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 28, [1, 18], ⟨179, true, (156841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [20, 31, 36, 43, 37, 2, 0], ⟨169, true, (152367/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [19, 7, 26, 28, 5, 2, 39], ⟨17, true, (147667/1000000)⟩⟩, ⟨.polynomial 1, [41, 0, 28], ⟨14, true, (333667/1000000)⟩⟩, ⟨.polynomial 33, [35, 33, 2], ⟨129, true, (338367/1000000)⟩⟩]
def state24 : List Endpoint := [⟨129, true, (338367/1000000)⟩, ⟨14, true, (333667/1000000)⟩, ⟨17, true, (147667/1000000)⟩, ⟨169, true, (152367/1000000)⟩, ⟨179, true, (156841/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-373243/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-333667/1000000),[])]
def factor4 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-338367/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-22699/200000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5]),(-1,[3])]
def factor15 : Polynomial := [(1,[2]),(-1,[4])]
def factor16 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor23 : Polynomial := [(1,[6]), (-1,[1])]
def factor24 : Polynomial := [(-1,[7]), (1,[0])]
def factor25 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor27 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] false
end CoordinateRelation28
def factor28 : Polynomial := [((32/125),[]), (-1,[3, 4]), (1,[0, 4]), (-1,[11]), (1,[3, 10]), (-1,[0, 10])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state24, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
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
  · have he := hb (⟨48, true, (373243/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((373243/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (333667/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((333667/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨129, true, (338367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((338367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (22699/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((22699/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t6
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,8,4,5) [6, 7] false (by decide +kernel)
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

def terminalBox : Box := [((175129/500000),(502331/1000000)), ((187823/1000000),(99347/250000)), ((617311/1000000),(10833/12500)), ((127127/250000),(833917/1000000)), ((147649/250000),(10833/12500)), ((336219/500000),(833917/1000000)), ((187823/1000000),(99347/250000)), ((175129/500000),(502331/1000000)), ((62337/125000),(418851/500000)), ((276657/500000),(148539/200000)), ((785477/1000000),1), ((13677/100000),(113503/250000)), ((306681/1000000),(31657/55000)), ((895483/1000000),1)]

def box0 : Box := [((75179/250000),(5183/10000)), ((168707/1000000),(419787/1000000)), ((583183/1000000),(435659/500000)), ((98579/200000),(851967/1000000)), ((132993/250000),(435659/500000)), ((634383/1000000),(851967/1000000)), ((163397/1000000),(419787/1000000)), ((75179/250000),(541993/1000000)), ((421779/1000000),(220/251)), ((125943/250000),(767689/1000000)), ((92371/125000),1), ((132363/1000000),(119681/250000)), ((243083/1000000),(31657/55000)), ((101081/125000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(168707/1000000)⟩, ⟨1,0,false,(531763/1000000)⟩, ⟨1,5,true,(15523/25000)⟩, ⟨2,3,true,(98579/200000)⟩, ⟨2,11,false,(119681/250000)⟩, ⟨3,0,false,(5183/10000)⟩, ⟨3,5,true,(634383/1000000)⟩, ⟨4,11,true,(132363/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((75179/250000),(5183/10000)), ((168707/1000000),(419787/1000000)), ((583183/1000000),(870763/1000000)), ((98579/200000),(851967/1000000)), ((109161/200000),(435659/500000)), ((634383/1000000),(419811/500000)), ((172571/1000000),(419787/1000000)), ((75179/250000),(541993/1000000)), ((421779/1000000),(870339/1000000)), ((125943/250000),(767689/1000000)), ((757099/1000000),1), ((132363/1000000),(119681/250000)), ((291441/1000000),(31657/55000)), ((86341/100000),1)]
def cutGroup1 : List Cut := [⟨5,12,true,(291441/1000000)⟩, ⟨6,2,false,(870763/1000000)⟩, ⟨6,10,true,(757099/1000000)⟩, ⟨7,4,true,(109161/200000)⟩, ⟨7,5,false,(419811/500000)⟩, ⟨7,13,true,(86341/100000)⟩, ⟨8,6,true,(172571/1000000)⟩, ⟨9,8,false,(870339/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((75179/250000),(5183/10000)), ((168707/1000000),(419787/1000000)), ((583183/1000000),(868487/1000000)), ((98579/200000),(419811/500000)), ((109161/200000),(870763/1000000)), ((634383/1000000),(419811/500000)), ((172571/1000000),(411227/1000000)), ((323043/1000000),(541993/1000000)), ((225839/500000),(870339/1000000)), ((125943/250000),(757367/1000000)), ((757099/1000000),1), ((33117/250000),(119681/250000)), ((291441/1000000),(31657/55000)), ((86341/100000),1)]
def cutGroup2 : List Cut := [⟨10,9,false,(757367/1000000)⟩, ⟨11,7,true,(323043/1000000)⟩, ⟨12,6,false,(411227/1000000)⟩, ⟨13,8,true,(225839/500000)⟩, ⟨14,3,false,(419811/500000)⟩, ⟨15,4,false,(870763/1000000)⟩, ⟨16,11,true,(33117/250000)⟩, ⟨17,2,false,(868487/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((323043/1000000),(5183/10000)), ((21603/125000),(411227/1000000)), ((583183/1000000),(868487/1000000)), ((98579/200000),(167767/200000)), ((109161/200000),(868487/1000000)), ((634383/1000000),(167767/200000)), ((21603/125000),(411227/1000000)), ((323043/1000000),(541993/1000000)), ((225839/500000),(870339/1000000)), ((526099/1000000),(757367/1000000)), ((757099/1000000),1), ((33117/250000),(119681/250000)), ((291441/1000000),(31657/55000)), ((86341/100000),1)]
def cutGroup3 : List Cut := [⟨18,4,false,(868487/1000000)⟩, ⟨19,3,false,(167767/200000)⟩, ⟨20,5,false,(167767/200000)⟩, ⟨21,1,true,(21603/125000)⟩, ⟨22,9,true,(526099/1000000)⟩, ⟨23,1,false,(411227/1000000)⟩, ⟨23,6,true,(21603/125000)⟩, ⟨24,0,true,(323043/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((323043/1000000),(517587/1000000)), ((36061/200000),(411227/1000000)), ((300911/500000),(868487/1000000)), ((5019/10000),(167767/200000)), ((549517/1000000),(868487/1000000)), ((644291/1000000),(167767/200000)), ((21603/125000),(411227/1000000)), ((323043/1000000),(5183/10000)), ((225839/500000),(870339/1000000)), ((526099/1000000),(757367/1000000)), ((757099/1000000),1), ((33117/250000),(58199/125000)), ((291441/1000000),(31657/55000)), ((86341/100000),1)]
def cutGroup4 : List Cut := [⟨24,7,false,(5183/10000)⟩, ⟨25,4,true,(549517/1000000)⟩, ⟨26,2,true,(300911/500000)⟩, ⟨0,1,true,(36061/200000)⟩, ⟨1,0,false,(517587/1000000)⟩, ⟨1,5,true,(644291/1000000)⟩, ⟨2,3,true,(5019/10000)⟩, ⟨2,11,false,(58199/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((323043/1000000),(31573/62500)), ((36061/200000),(411227/1000000)), ((300911/500000),(867841/1000000)), ((5019/10000),(167767/200000)), ((571187/1000000),(868487/1000000)), ((65671/100000),(104541/125000)), ((21603/125000),(411227/1000000)), ((323043/1000000),(5183/10000)), ((225839/500000),(870339/1000000)), ((526099/1000000),(757367/1000000)), ((776837/1000000),1), ((67569/500000),(58199/125000)), ((7507/25000),(31657/55000)), ((86341/100000),1)]
def cutGroup5 : List Cut := [⟨3,0,false,(31573/62500)⟩, ⟨3,5,true,(65671/100000)⟩, ⟨4,11,true,(67569/500000)⟩, ⟨5,12,true,(7507/25000)⟩, ⟨6,2,false,(867841/1000000)⟩, ⟨6,10,true,(776837/1000000)⟩, ⟨7,4,true,(571187/1000000)⟩, ⟨7,5,false,(104541/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((323043/1000000),(31573/62500)), ((36061/200000),(411227/1000000)), ((300911/500000),(867841/1000000)), ((5019/10000),(104541/125000)), ((571187/1000000),(868487/1000000)), ((65671/100000),(104541/125000)), ((36237/200000),(403413/1000000)), ((338771/1000000),(5183/10000)), ((478947/1000000),(845993/1000000)), ((526099/1000000),(745449/1000000)), ((776837/1000000),1), ((67569/500000),(58199/125000)), ((7507/25000),(31657/55000)), ((176497/200000),1)]
def cutGroup6 : List Cut := [⟨7,13,true,(176497/200000)⟩, ⟨8,6,true,(36237/200000)⟩, ⟨9,8,false,(845993/1000000)⟩, ⟨10,9,false,(745449/1000000)⟩, ⟨11,7,true,(338771/1000000)⟩, ⟨12,6,false,(403413/1000000)⟩, ⟨13,8,true,(478947/1000000)⟩, ⟨14,3,false,(104541/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((323043/1000000),(31573/62500)), ((90651/500000),(411227/1000000)), ((300911/500000),(173469/200000)), ((5019/10000),(417999/500000)), ((571187/1000000),(173469/200000)), ((65671/100000),(417999/500000)), ((36237/200000),(403413/1000000)), ((338771/1000000),(5183/10000)), ((478947/1000000),(845993/1000000)), ((541827/1000000),(745449/1000000)), ((776837/1000000),1), ((27053/200000),(58199/125000)), ((7507/25000),(31657/55000)), ((176497/200000),1)]
def cutGroup7 : List Cut := [⟨15,4,false,(867841/1000000)⟩, ⟨16,11,true,(27053/200000)⟩, ⟨17,2,false,(173469/200000)⟩, ⟨18,4,false,(173469/200000)⟩, ⟨19,3,false,(417999/500000)⟩, ⟨20,5,false,(417999/500000)⟩, ⟨21,1,true,(90651/500000)⟩, ⟨22,9,true,(541827/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((338771/1000000),(31573/62500)), ((187037/1000000),(403413/1000000)), ((610551/1000000),(173469/200000)), ((127127/250000),(417999/500000)), ((571187/1000000),(173469/200000)), ((330221/500000),(417999/500000)), ((90651/500000),(403413/1000000)), ((338771/1000000),(31573/62500)), ((478947/1000000),(845993/1000000)), ((541827/1000000),(745449/1000000)), ((776837/1000000),1), ((27053/200000),(58199/125000)), ((7507/25000),(31657/55000)), ((176497/200000),1)]
def cutGroup8 : List Cut := [⟨23,1,false,(403413/1000000)⟩, ⟨23,6,true,(90651/500000)⟩, ⟨24,0,true,(338771/1000000)⟩, ⟨24,7,false,(31573/62500)⟩, ⟨26,2,true,(610551/1000000)⟩, ⟨0,1,true,(187037/1000000)⟩, ⟨1,5,true,(330221/500000)⟩, ⟨2,3,true,(127127/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((338771/1000000),(502331/1000000)), ((187037/1000000),(403413/1000000)), ((610551/1000000),(86701/100000)), ((127127/250000),(417999/500000)), ((147649/250000),(173469/200000)), ((336219/500000),(417999/500000)), ((90651/500000),(403413/1000000)), ((338771/1000000),(31573/62500)), ((478947/1000000),(845993/1000000)), ((541827/1000000),(745449/1000000)), ((785477/1000000),1), ((68351/500000),(92551/200000)), ((306681/1000000),(31657/55000)), ((176497/200000),1)]
def cutGroup9 : List Cut := [⟨2,11,false,(92551/200000)⟩, ⟨3,0,false,(502331/1000000)⟩, ⟨3,5,true,(336219/500000)⟩, ⟨4,11,true,(68351/500000)⟩, ⟨5,12,true,(306681/1000000)⟩, ⟨6,2,false,(86701/100000)⟩, ⟨6,10,true,(785477/1000000)⟩, ⟨7,4,true,(147649/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((338771/1000000),(502331/1000000)), ((187037/1000000),(403413/1000000)), ((610551/1000000),(86701/100000)), ((127127/250000),(417999/500000)), ((147649/250000),(173469/200000)), ((336219/500000),(417063/500000)), ((5867/31250),(99347/250000)), ((175129/500000),(31573/62500)), ((478947/1000000),(418851/500000)), ((541827/1000000),(148539/200000)), ((785477/1000000),1), ((68351/500000),(92551/200000)), ((306681/1000000),(31657/55000)), ((895483/1000000),1)]
def cutGroup10 : List Cut := [⟨7,5,false,(417063/500000)⟩, ⟨7,13,true,(895483/1000000)⟩, ⟨8,6,true,(5867/31250)⟩, ⟨27,6,false,(40339/100000)⟩, ⟨9,8,false,(418851/500000)⟩, ⟨10,9,false,(148539/200000)⟩, ⟨11,7,true,(175129/500000)⟩, ⟨12,6,false,(99347/250000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((338771/1000000),(502331/1000000)), ((187037/1000000),(403413/1000000)), ((610551/1000000),(10833/12500)), ((127127/250000),(833917/1000000)), ((147649/250000),(10833/12500)), ((336219/500000),(833917/1000000)), ((5867/31250),(99347/250000)), ((175129/500000),(31573/62500)), ((62337/125000),(418851/500000)), ((541827/1000000),(148539/200000)), ((785477/1000000),1), ((13677/100000),(92551/200000)), ((306681/1000000),(31657/55000)), ((895483/1000000),1)]
def cutGroup11 : List Cut := [⟨13,8,true,(62337/125000)⟩, ⟨14,3,false,(417063/500000)⟩, ⟨15,4,false,(86701/100000)⟩, ⟨16,11,true,(13677/100000)⟩, ⟨17,2,false,(10833/12500)⟩, ⟨18,4,false,(10833/12500)⟩, ⟨19,3,false,(833917/1000000)⟩, ⟨20,5,false,(833917/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨21,1,true,(187823/1000000)⟩, ⟨22,9,true,(276657/500000)⟩, ⟨23,1,false,(99347/250000)⟩, ⟨23,6,true,(187823/1000000)⟩, ⟨24,0,true,(175129/500000)⟩, ⟨24,7,false,(502331/1000000)⟩, ⟨26,2,true,(617311/1000000)⟩, ⟨28,11,false,(113503/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  exact coordinate_bounds p hbox hs hstate24


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmmm
