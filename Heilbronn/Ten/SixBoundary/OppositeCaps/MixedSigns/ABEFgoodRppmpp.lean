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

/-! The scalar contradiction of the AB/EF route rppmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpp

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (8,0,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,3) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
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

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (0,3,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((31657/55000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (1,[12, 246]), (-1,[26, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,5,1,7⟩
def clause : Clause := [[(1,[25, 127]), (-1,[12, 257]), (-1,[27, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,1,6,8⟩
def clause : Clause := [[(1,[12, 268]), (-1,[26, 128]), (-1,[28, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 1 0 3 6 7
def clause : Clause := [[(-1,[36, 127]), (1,[367, 12]), (-1,[67, 123]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 1 0 3 6 8
def clause : Clause := [[(-1,[36, 128]), (1,[368, 12]), (-1,[68, 123]), (-1,[38, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 7 0 2 1 8
def clause : Clause := [[(-1,[12, 478]), (-1,[128, 47]), (1,[18, 247]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := earSupportTerms (5,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨0,2,4,1,6⟩
def clause : Clause := [[(1,[24, 16]), (-1,[12, 46]), (-1,[26, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (1,[136, 24]), (-1,[126, 34]), (-1,[236, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(-1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 6 0 3 1 8
def clause : Clause := [[(1,[13, 268]), (-1,[138, 26]), (-1,[18, 236]), (-1,[38, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 7 0 3 5 1
def clause : Clause := [[(1,[35, 127]), (-1,[135, 27]), (-1,[15, 237]), (-1,[13, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 8 0 3 4 1
def clause : Clause := [[(1,[34, 128]), (-1,[134, 28]), (-1,[14, 238]), (-1,[13, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (1,4,8,6,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def terms : SignedPoly := earSupportTerms (1,0,2,8,4) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨2,0,1,6,7⟩
def clause : Clause := [[(1,[12, 267]), (-1,[26, 127]), (-1,[27, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨2,3,4,5,6⟩
def clause : Clause := [[(-1,[234, 256]), (1,[235, 246]), (-1,[236, 245])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 4 7 0 3 1 8
def clause : Clause := [[(-1,[13, 478]), (-1,[138, 47]), (1,[18, 347]), (-1,[38, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (0,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (5,6,2,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C24.terms (by simpa [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C25.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C26.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C26.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 5 0 2 8 4 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,4,8,6,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 1 0 2 8 4 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,8) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,6,2,8,4) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 58, 48], ⟨246, false, (63/125)⟩⟩, ⟨.polynomial 1, [15, 59, 33], ⟨16, false, (247407/1000000)⟩⟩, ⟨.polynomial 2, [63, 34, 60, 38, 16], ⟨246, true, (75469/500000)⟩⟩, ⟨.polynomial 3, [62, 38, 59, 39, 19], ⟨128, true, (3269/15625)⟩⟩, ⟨.polynomial 4, [63, 37, 61, 38, 19], ⟨127, true, (8699/62500)⟩⟩, ⟨.polynomial 5, [63, 1, 61, 37, 19], ⟨268, true, (104761/1000000)⟩⟩, ⟨.polynomial 6, [47, 38, 45, 42, 5], ⟨123, true, (3819/40000)⟩⟩, ⟨.polynomial 7, [60, 37, 57, 38, 19], ⟨138, true, (85997/500000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (85997/500000)⟩, ⟨123, true, (3819/40000)⟩, ⟨268, true, (104761/1000000)⟩, ⟨127, true, (8699/62500)⟩, ⟨128, true, (3269/15625)⟩, ⟨246, true, (75469/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨246, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [61, 25, 52, 37, 9], ⟨15, true, (11851/125000)⟩⟩, ⟨.polynomial 9, [58, 42, 32, 69, 56, 43, 14], ⟨17, true, (27267/250000)⟩⟩, ⟨.polynomial 10, [65, 42, 58, 3, 62, 46, 24], ⟨346, true, (6857/40000)⟩⟩, ⟨.polynomial 11, [63, 6, 54, 4, 62, 43, 25], ⟨367, true, (5511/50000)⟩⟩, ⟨.polynomial 12, [64, 8, 54, 5, 62, 44, 26], ⟨368, true, (125247/1000000)⟩⟩, ⟨.polynomial 13, [67, 45, 42, 71, 4, 52, 23], ⟨256, true, (13297/100000)⟩⟩, ⟨.polynomial 14, [74, 37, 47, 63, 71, 41, 18], ⟨57, true, (98519/1000000)⟩⟩, ⟨.polynomial 15, [74, 36, 11, 62, 71, 38, 21], ⟨247, true, (94757/1000000)⟩⟩]
def state1 : List Endpoint := [⟨247, true, (94757/1000000)⟩, ⟨57, true, (98519/1000000)⟩, ⟨256, true, (13297/100000)⟩, ⟨368, true, (125247/1000000)⟩, ⟨367, true, (5511/50000)⟩, ⟨346, true, (6857/40000)⟩, ⟨17, true, (27267/250000)⟩, ⟨15, true, (11851/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [74, 64, 13], ⟨24, true, (168469/500000)⟩⟩, ⟨.polynomial 17, [75, 59, 11], ⟨28, true, (290761/1000000)⟩⟩, ⟨.polynomial 18, [70, 66, 7], ⟨34, true, (14297/40000)⟩⟩, ⟨.polynomial 19, [71, 62, 7], ⟨37, true, (14811/50000)⟩⟩, ⟨.polynomial 20, [72, 62, 7], ⟨38, true, (311247/1000000)⟩⟩, ⟨.polynomial 21, [68, 6, 47], ⟨45, true, (284519/1000000)⟩⟩, ⟨.polynomial 22, [69, 12, 45], ⟨14, true, (73767/250000)⟩⟩, ⟨.polynomial 23, [77, 32], ⟨58, true, (185623/1000000)⟩⟩]
def state2 : List Endpoint := [⟨58, true, (185623/1000000)⟩, ⟨14, true, (73767/250000)⟩, ⟨45, true, (284519/1000000)⟩, ⟨38, true, (311247/1000000)⟩, ⟨37, true, (14811/50000)⟩, ⟨34, true, (14297/40000)⟩, ⟨28, true, (290761/1000000)⟩, ⟨24, true, (168469/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [83], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 25, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 26, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [41, 59, 72, 85, 10, 63], ⟨246, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [42, 60, 73, 86, 10, 24], ⟨268, true, (26821/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [43, 61, 74, 87, 10, 70, 60], ⟨346, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [44, 62, 75, 88, 84, 70, 59], ⟨356, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [45, 63, 76, 89, 11, 69, 59], ⟨367, true, (68303/500000)⟩⟩]
def state3 : List Endpoint := [⟨367, true, (68303/500000)⟩, ⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨268, true, (26821/250000)⟩, ⟨246, true, (163371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [46, 64, 77, 90, 11, 69, 24], ⟨368, true, (156781/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,1, true⟩, [47, 65, 78, 91, 40, 37], ⟨146, false, (132383/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [47, 5, 76, 92, 81, 18, 55], ⟨467, true, (93283/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [44, 2, 77, 87, 89, 11], ⟨56, true, (98567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,4, true⟩, [45, 3, 78, 88, 52, 77, 71], ⟨246, false, (436973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [46, 4, 79, 89, 12, 66, 55], ⟨156, true, (242419/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [45, 61, 28, 85, 19, 69], ⟨347, true, (96563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [44, 65, 72, 23, 98, 16, 14], ⟨17, true, (56233/200000)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (56233/200000)⟩, ⟨347, true, (96563/1000000)⟩, ⟨156, true, (242419/1000000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨56, true, (98567/1000000)⟩, ⟨467, true, (93283/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨368, true, (156781/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨17, true, (56233/200000)⟩, ⟨347, true, (96563/1000000)⟩, ⟨156, true, (242419/1000000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨56, true, (98567/1000000)⟩, ⟨467, true, (93283/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨368, true, (156781/1000000)⟩, ⟨367, true, (68303/500000)⟩, ⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨268, true, (26821/250000)⟩, ⟨246, true, (163371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨45, true, (284519/1000000)⟩, ⟨247, true, (94757/1000000)⟩, ⟨256, true, (13297/100000)⟩, ⟨123, true, (3819/40000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 24, 26, 33, 38, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 86, 87, 88, 92, 93, 98, 99] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [25, 44, 51, 17, 50, 42, 2], ⟨167, true, (138589/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [23, 42, 47, 2, 56, 13, 51], ⟨267, true, (50233/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [8, 1, 7, 43, 59, 21, 57], ⟨237, true, (23337/250000)⟩⟩, ⟨.polynomial 27, [19, 17], ⟨58, true, (49243/200000)⟩⟩, ⟨.polynomial 28, [69, 8, 22], ⟨25, true, (324537/1000000)⟩⟩, ⟨.polynomial 29, [70, 64, 3], ⟨27, true, (143233/500000)⟩⟩, ⟨.polynomial 30, [71, 64, 17], ⟨28, true, (73321/250000)⟩⟩, ⟨.polynomial 31, [70, 69, 17], ⟨34, true, (81371/200000)⟩⟩]
def state5 : List Endpoint := [⟨34, true, (81371/200000)⟩, ⟨28, true, (73321/250000)⟩, ⟨27, true, (143233/500000)⟩, ⟨25, true, (324537/1000000)⟩, ⟨58, true, (49243/200000)⟩, ⟨237, true, (23337/250000)⟩, ⟨267, true, (50233/500000)⟩, ⟨167, true, (138589/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [71, 12, 17], ⟨35, true, (426797/1000000)⟩⟩, ⟨.polynomial 33, [72, 68, 17], ⟨37, true, (161303/500000)⟩⟩, ⟨.polynomial 34, [73, 68, 17], ⟨38, true, (342781/1000000)⟩⟩, ⟨.polynomial 35, [72, 11, 52], ⟨14, true, (93433/200000)⟩⟩, ⟨.polynomial 36, [78, 74, 77, 0, 46], ⟨16, true, (10057/100000)⟩⟩, ⟨.polynomial 37, [79, 73, 6, 1, 47], ⟨18, true, (59043/250000)⟩⟩, ⟨.polynomial 38, [5, 72, 77, 10, 43], ⟨56, true, (54371/500000)⟩⟩, ⟨.polynomial 6, [72, 65, 70, 68, 18], ⟨123, true, (2753/25000)⟩⟩]
def state6 : List Endpoint := [⟨123, true, (2753/25000)⟩, ⟨56, true, (54371/500000)⟩, ⟨18, true, (59043/250000)⟩, ⟨16, true, (10057/100000)⟩, ⟨14, true, (93433/200000)⟩, ⟨38, true, (342781/1000000)⟩, ⟨37, true, (161303/500000)⟩, ⟨35, true, (426797/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 7, [80, 64, 5, 65, 48], ⟨138, true, (40849/200000)⟩⟩, ⟨.polynomial 39, [9, 58, 78, 66, 44], ⟨347, true, (25667/250000)⟩⟩, ⟨.polynomial 40, [2, 80, 68, 10, 73, 6, 52], ⟨136, true, (33161/250000)⟩⟩, ⟨.polynomial 41, [11, 69, 68, 84, 7, 74, 49], ⟨246, true, (45741/250000)⟩⟩, ⟨.polynomial 13, [11, 70, 67, 85, 35, 75, 50], ⟨256, true, (7963/50000)⟩⟩, ⟨.polynomial 42, [4, 86, 7, 76, 10, 71, 51], ⟨268, true, (110361/1000000)⟩⟩, ⟨.polynomial 43, [69, 16, 37, 19, 86, 73, 53], ⟨127, true, (19803/100000)⟩⟩, ⟨.polynomial 44, [72, 16, 11, 77, 87, 75, 55], ⟨128, true, (11549/50000)⟩⟩]
def state7 : List Endpoint := [⟨128, true, (11549/50000)⟩, ⟨127, true, (19803/100000)⟩, ⟨268, true, (110361/1000000)⟩, ⟨256, true, (7963/50000)⟩, ⟨246, true, (45741/250000)⟩, ⟨136, true, (33161/250000)⟩, ⟨347, true, (25667/250000)⟩, ⟨138, true, (40849/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [19, 65, 75, 12, 18, 69, 48], ⟨57, true, (7773/62500)⟩⟩, ⟨.polynomial 15, [91, 64, 1, 86, 18, 66, 51], ⟨247, true, (99209/1000000)⟩⟩, ⟨.polynomial 16, [91, 88, 6], ⟨24, true, (92241/250000)⟩⟩, ⟨.polynomial 45, [92, 14, 77], ⟨12, true, (28657/100000)⟩⟩, ⟨.polynomial 17, [93, 86, 6], ⟨28, true, (296361/1000000)⟩⟩, ⟨.polynomial 46, [92, 14, 38], ⟨35, true, (109243/250000)⟩⟩, ⟨.polynomial 21, [91, 5, 74], ⟨45, true, (9699/31250)⟩⟩, ⟨.polynomial 47, [5, 82, 75], ⟨245, true, (285209/1000000)⟩⟩]
def state8 : List Endpoint := [⟨245, true, (285209/1000000)⟩, ⟨45, true, (9699/31250)⟩, ⟨35, true, (109243/250000)⟩, ⟨28, true, (296361/1000000)⟩, ⟨12, true, (28657/100000)⟩, ⟨24, true, (92241/250000)⟩, ⟨247, true, (99209/1000000)⟩, ⟨57, true, (7773/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨245, true, (285209/1000000)⟩, ⟨45, true, (9699/31250)⟩, ⟨35, true, (109243/250000)⟩, ⟨28, true, (296361/1000000)⟩, ⟨12, true, (28657/100000)⟩, ⟨24, true, (92241/250000)⟩, ⟨247, true, (99209/1000000)⟩, ⟨128, true, (11549/50000)⟩, ⟨127, true, (19803/100000)⟩, ⟨256, true, (7963/50000)⟩, ⟨246, true, (45741/250000)⟩, ⟨136, true, (33161/250000)⟩, ⟨347, true, (25667/250000)⟩, ⟨138, true, (40849/200000)⟩, ⟨123, true, (2753/25000)⟩, ⟨14, true, (93433/200000)⟩, ⟨38, true, (342781/1000000)⟩, ⟨37, true, (161303/500000)⟩, ⟨34, true, (81371/200000)⟩, ⟨27, true, (143233/500000)⟩, ⟨58, true, (49243/200000)⟩, ⟨237, true, (23337/250000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 20, 21, 22, 24, 26, 28, 29, 35, 38, 45, 46, 52, 53, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 93, 94, 95, 97] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [15, 26], ⟨146, true, (354183/1000000)⟩⟩, ⟨.polynomial 49, [1, 26], ⟨258, true, (53947/250000)⟩⟩, ⟨.polynomial 24, [6], ⟨15, true, (28657/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [41, 13, 66, 68, 7, 18], ⟨16, true, (10159/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [41, 57, 0, 69, 23, 12], ⟨267, true, (51981/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [42, 58, 1, 70, 8, 12], ⟨268, true, (28289/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [43, 59, 2, 71, 24, 65, 58], ⟨346, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [44, 60, 3, 72, 9, 65, 57], ⟨356, true, (59481/250000)⟩⟩]
def state9 : List Endpoint := [⟨356, true, (59481/250000)⟩, ⟨346, true, (115731/500000)⟩, ⟨268, true, (28289/250000)⟩, ⟨267, true, (51981/500000)⟩, ⟨16, true, (10159/100000)⟩, ⟨15, true, (28657/100000)⟩, ⟨258, true, (53947/250000)⟩, ⟨146, true, (354183/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [45, 61, 4, 73, 25, 29, 57], ⟨367, true, (2847/20000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [46, 62, 5, 74, 25, 65, 22], ⟨368, true, (42617/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [43, 0, 70, 74, 12, 30], ⟨56, true, (55193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [44, 1, 71, 75, 73, 23, 54], ⟨467, true, (47281/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [45, 2, 72, 76, 9, 62, 52], ⟨156, true, (49437/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [43, 60, 67, 19, 17, 28, 10], ⟨17, true, (310911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [44, 61, 68, 20, 67, 13, 1], ⟨167, true, (150371/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [38, 0, 3, 60, 74, 29, 72], ⟨237, true, (19089/200000)⟩⟩]
def state10 : List Endpoint := [⟨237, true, (19089/200000)⟩, ⟨167, true, (150371/1000000)⟩, ⟨17, true, (310911/1000000)⟩, ⟨156, true, (49437/200000)⟩, ⟨467, true, (47281/500000)⟩, ⟨56, true, (55193/500000)⟩, ⟨368, true, (42617/250000)⟩, ⟨367, true, (2847/20000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 27, [17, 41], ⟨58, true, (53717/200000)⟩⟩, ⟨.polynomial 50, [32, 44], ⟨18, true, (138489/500000)⟩⟩, ⟨.polynomial 28, [83, 7, 27], ⟨25, true, (181323/500000)⟩⟩, ⟨.polynomial 1, [84, 15, 72], ⟨12, true, (28759/100000)⟩⟩, ⟨.polynomial 29, [85, 81, 15], ⟨27, true, (144981/500000)⟩⟩, ⟨.polynomial 30, [86, 81, 15], ⟨28, true, (74789/250000)⟩⟩, ⟨.polynomial 31, [86, 85, 15], ⟨34, true, (208731/500000)⟩⟩, ⟨.polynomial 32, [87, 12, 15], ⟨35, true, (44131/100000)⟩⟩]
def state11 : List Endpoint := [⟨35, true, (44131/100000)⟩, ⟨34, true, (208731/500000)⟩, ⟨28, true, (74789/250000)⟩, ⟨27, true, (144981/500000)⟩, ⟨12, true, (28759/100000)⟩, ⟨25, true, (181323/500000)⟩, ⟨18, true, (138489/500000)⟩, ⟨58, true, (53717/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 51, [88, 20, 35], ⟨13, true, (163617/500000)⟩⟩, ⟨.polynomial 33, [89, 86, 16], ⟨37, true, (6567/20000)⟩⟩, ⟨.polynomial 34, [90, 86, 16], ⟨38, true, (89117/250000)⟩⟩, ⟨.polynomial 35, [89, 13, 72], ⟨14, true, (496911/1000000)⟩⟩, ⟨.polynomial 36, [8, 91, 93, 0, 66], ⟨16, true, (105737/1000000)⟩⟩, ⟨.polynomial 38, [5, 89, 93, 12, 62], ⟨56, true, (114701/1000000)⟩⟩, ⟨.polynomial 52, [95, 38, 9, 83, 67], ⟨267, true, (13089/125000)⟩⟩, ⟨.polynomial 53, [90, 40, 88, 31, 53], ⟨235, true, (18919/200000)⟩⟩]
def state12 : List Endpoint := [⟨235, true, (18919/200000)⟩, ⟨267, true, (13089/125000)⟩, ⟨56, true, (114701/1000000)⟩, ⟨16, true, (105737/1000000)⟩, ⟨14, true, (496911/1000000)⟩, ⟨38, true, (89117/250000)⟩, ⟨37, true, (6567/20000)⟩, ⟨13, true, (163617/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨235, true, (18919/200000)⟩, ⟨267, true, (13089/125000)⟩, ⟨56, true, (114701/1000000)⟩, ⟨16, true, (105737/1000000)⟩, ⟨14, true, (496911/1000000)⟩, ⟨38, true, (89117/250000)⟩, ⟨37, true, (6567/20000)⟩, ⟨13, true, (163617/500000)⟩, ⟨35, true, (44131/100000)⟩, ⟨34, true, (208731/500000)⟩, ⟨28, true, (74789/250000)⟩, ⟨27, true, (144981/500000)⟩, ⟨12, true, (28759/100000)⟩, ⟨25, true, (181323/500000)⟩, ⟨18, true, (138489/500000)⟩, ⟨58, true, (53717/200000)⟩, ⟨237, true, (19089/200000)⟩, ⟨17, true, (310911/1000000)⟩, ⟨356, true, (59481/250000)⟩, ⟨15, true, (28657/100000)⟩, ⟨258, true, (53947/250000)⟩, ⟨24, true, (92241/250000)⟩, ⟨123, true, (2753/25000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 24, 29, 30, 37, 46, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 7, [7, 51, 5, 52, 37], ⟨138, true, (216511/1000000)⟩⟩, ⟨.polynomial 40, [23, 63, 54, 10, 58, 5, 40], ⟨136, true, (138083/1000000)⟩⟩, ⟨.polynomial 41, [11, 55, 54, 66, 6, 59, 37], ⟨246, true, (3773/20000)⟩⟩, ⟨.polynomial 13, [11, 56, 53, 67, 22, 60, 38], ⟨256, true, (162371/1000000)⟩⟩, ⟨.polynomial 42, [3, 68, 18, 61, 9, 57, 39], ⟨268, true, (14971/125000)⟩⟩, ⟨.polynomial 43, [55, 16, 24, 21, 12, 59, 41], ⟨127, true, (51583/250000)⟩⟩, ⟨.polynomial 54, [56, 16, 25, 62, 13, 26, 42], ⟨128, true, (255827/1000000)⟩⟩, ⟨.polynomial 14, [20, 52, 61, 11, 18, 55, 37], ⟨57, true, (132061/1000000)⟩⟩]
def state13 : List Endpoint := [⟨57, true, (132061/1000000)⟩, ⟨128, true, (255827/1000000)⟩, ⟨127, true, (51583/250000)⟩, ⟨268, true, (14971/125000)⟩, ⟨256, true, (162371/1000000)⟩, ⟨246, true, (3773/20000)⟩, ⟨136, true, (138083/1000000)⟩, ⟨138, true, (216511/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [20, 51, 1, 69, 18, 53, 40], ⟨247, true, (1626/15625)⟩⟩, ⟨.polynomial 55, [16, 52, 8, 70, 14, 54, 41], ⟨347, true, (111183/1000000)⟩⟩, ⟨.polynomial 56, [31, 48, 14], ⟨124, true, (108117/250000)⟩⟩, ⟨.polynomial 16, [75, 73, 8], ⟨24, true, (7493/20000)⟩⟩, ⟨.polynomial 45, [76, 15, 65], ⟨12, true, (291737/1000000)⟩⟩, ⟨.polynomial 57, [77, 73, 14], ⟨27, true, (36339/125000)⟩⟩, ⟨.polynomial 17, [78, 73, 9], ⟨28, true, (38221/125000)⟩⟩, ⟨.polynomial 46, [78, 17, 33], ⟨35, true, (713/1600)⟩⟩]
def state14 : List Endpoint := [⟨35, true, (713/1600)⟩, ⟨28, true, (38221/125000)⟩, ⟨27, true, (36339/125000)⟩, ⟨12, true, (291737/1000000)⟩, ⟨24, true, (7493/20000)⟩, ⟨124, true, (108117/250000)⟩, ⟨347, true, (111183/1000000)⟩, ⟨247, true, (1626/15625)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 21, [77, 8, 63], ⟨45, true, (318061/1000000)⟩⟩, ⟨.polynomial 58, [44, 34, 77], ⟨167, true, (19563/125000)⟩⟩, ⟨.polynomial 47, [9, 72, 65], ⟨245, true, (18129/62500)⟩⟩, ⟨.polynomial 49, [0, 45], ⟨258, true, (219461/1000000)⟩⟩, ⟨.polynomial 24, [7], ⟨15, true, (291737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [60, 18, 83, 85, 8, 25], ⟨16, true, (13287/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [60, 75, 0, 86, 8, 16], ⟨267, true, (21331/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [61, 76, 1, 87, 8, 16], ⟨268, true, (60253/500000)⟩⟩]
def state15 : List Endpoint := [⟨268, true, (60253/500000)⟩, ⟨267, true, (21331/200000)⟩, ⟨16, true, (13287/125000)⟩, ⟨15, true, (291737/1000000)⟩, ⟨258, true, (219461/1000000)⟩, ⟨245, true, (18129/62500)⟩, ⟨167, true, (19563/125000)⟩, ⟨45, true, (318061/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [62, 77, 2, 88, 33, 82, 76], ⟨346, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [63, 78, 3, 89, 9, 25, 75], ⟨356, true, (240691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [64, 79, 4, 90, 32, 42, 75], ⟨367, true, (1441/10000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [65, 80, 5, 91, 32, 83, 26], ⟨368, true, (176037/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [62, 0, 87, 91, 12, 43], ⟨56, true, (57699/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [63, 1, 88, 92, 90, 19, 72], ⟨467, true, (95937/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [61, 77, 84, 21, 17, 34, 9], ⟨17, true, (31939/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [55, 13, 1, 76, 89, 53, 88], ⟨237, true, (95481/1000000)⟩⟩]
def state16 : List Endpoint := [⟨237, true, (95481/1000000)⟩, ⟨17, true, (31939/100000)⟩, ⟨467, true, (95937/1000000)⟩, ⟨56, true, (57699/500000)⟩, ⟨368, true, (176037/1000000)⟩, ⟨367, true, (1441/10000)⟩, ⟨356, true, (240691/1000000)⟩, ⟨346, true, (116869/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨237, true, (95481/1000000)⟩, ⟨17, true, (31939/100000)⟩, ⟨56, true, (57699/500000)⟩, ⟨368, true, (176037/1000000)⟩, ⟨367, true, (1441/10000)⟩, ⟨356, true, (240691/1000000)⟩, ⟨346, true, (116869/500000)⟩, ⟨268, true, (60253/500000)⟩, ⟨267, true, (21331/200000)⟩, ⟨16, true, (13287/125000)⟩, ⟨15, true, (291737/1000000)⟩, ⟨258, true, (219461/1000000)⟩, ⟨245, true, (18129/62500)⟩, ⟨45, true, (318061/1000000)⟩, ⟨24, true, (7493/20000)⟩, ⟨124, true, (108117/250000)⟩, ⟨127, true, (51583/250000)⟩, ⟨256, true, (162371/1000000)⟩, ⟨136, true, (138083/1000000)⟩, ⟨14, true, (496911/1000000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 21, 26, 28, 30, 36, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 27, [13, 23], ⟨58, true, (137621/500000)⟩⟩, ⟨.polynomial 50, [20, 26], ⟨18, true, (147307/500000)⟩⟩, ⟨.polynomial 28, [63, 4, 19], ⟨25, true, (370769/1000000)⟩⟩, ⟨.polynomial 1, [64, 12, 53], ⟨12, true, (36537/125000)⟩⟩, ⟨.polynomial 29, [65, 61, 12], ⟨27, true, (58531/200000)⟩⟩, ⟨.polynomial 30, [66, 61, 12], ⟨28, true, (153253/500000)⟩⟩, ⟨.polynomial 31, [66, 65, 12], ⟨34, true, (209869/500000)⟩⟩, ⟨.polynomial 32, [67, 9, 12], ⟨35, true, (449089/1000000)⟩⟩]
def state17 : List Endpoint := [⟨35, true, (449089/1000000)⟩, ⟨34, true, (209869/500000)⟩, ⟨28, true, (153253/500000)⟩, ⟨27, true, (58531/200000)⟩, ⟨12, true, (36537/125000)⟩, ⟨25, true, (370769/1000000)⟩, ⟨18, true, (147307/500000)⟩, ⟨58, true, (137621/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 51, [68, 17, 26], ⟨13, true, (337379/1000000)⟩⟩, ⟨.polynomial 33, [69, 66, 13], ⟨37, true, (3301/10000)⟩⟩, ⟨.polynomial 34, [70, 66, 13], ⟨38, true, (362037/1000000)⟩⟩, ⟨.polynomial 35, [69, 12, 53], ⟨14, true, (50539/100000)⟩⟩, ⟨.polynomial 36, [8, 71, 73, 0, 48], ⟨16, true, (53757/500000)⟩⟩, ⟨.polynomial 38, [5, 69, 73, 12, 44], ⟨56, true, (58517/500000)⟩⟩, ⟨.polynomial 52, [75, 30, 9, 64, 49], ⟨267, true, (1673/15625)⟩⟩, ⟨.polynomial 53, [70, 32, 69, 27, 35], ⟨235, true, (9629/100000)⟩⟩]
def state18 : List Endpoint := [⟨235, true, (9629/100000)⟩, ⟨267, true, (1673/15625)⟩, ⟨56, true, (58517/500000)⟩, ⟨16, true, (53757/500000)⟩, ⟨14, true, (50539/100000)⟩, ⟨38, true, (362037/1000000)⟩, ⟨37, true, (3301/10000)⟩, ⟨13, true, (337379/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 6, [71, 66, 70, 31, 36], ⟨123, true, (55917/500000)⟩⟩, ⟨.polynomial 7, [8, 65, 6, 66, 51], ⟨138, true, (220451/1000000)⟩⟩, ⟨.polynomial 40, [1, 77, 68, 11, 72, 6, 54], ⟨136, true, (34941/250000)⟩⟩, ⟨.polynomial 41, [12, 69, 68, 80, 7, 73, 51], ⟨246, true, (95083/500000)⟩⟩, ⟨.polynomial 13, [12, 70, 67, 81, 30, 74, 52], ⟨256, true, (41049/250000)⟩⟩, ⟨.polynomial 42, [3, 82, 19, 75, 10, 71, 53], ⟨268, true, (123593/1000000)⟩⟩, ⟨.polynomial 43, [69, 17, 32, 22, 13, 73, 55], ⟨127, true, (26161/125000)⟩⟩, ⟨.polynomial 54, [70, 17, 33, 76, 14, 34, 56], ⟨128, true, (131923/500000)⟩⟩]
def state19 : List Endpoint := [⟨128, true, (131923/500000)⟩, ⟨127, true, (26161/125000)⟩, ⟨268, true, (123593/1000000)⟩, ⟨256, true, (41049/250000)⟩, ⟨246, true, (95083/500000)⟩, ⟨136, true, (34941/250000)⟩, ⟨138, true, (220451/1000000)⟩, ⟨123, true, (55917/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 14, [21, 66, 75, 12, 19, 69, 51], ⟨57, true, (67101/500000)⟩⟩, ⟨.polynomial 15, [21, 65, 1, 83, 19, 67, 54], ⟨247, true, (106543/1000000)⟩⟩, ⟨.polynomial 55, [17, 66, 8, 84, 15, 68, 55], ⟨347, true, (11361/100000)⟩⟩, ⟨.polynomial 56, [41, 62, 15], ⟨124, true, (446633/1000000)⟩⟩, ⟨.polynomial 16, [89, 87, 8], ⟨24, true, (188083/500000)⟩⟩, ⟨.polynomial 45, [90, 16, 79], ⟨12, true, (146757/500000)⟩⟩, ⟨.polynomial 57, [91, 87, 15], ⟨27, true, (18317/62500)⟩⟩, ⟨.polynomial 17, [92, 87, 9], ⟨28, true, (309593/1000000)⟩⟩]
def state20 : List Endpoint := [⟨28, true, (309593/1000000)⟩, ⟨27, true, (18317/62500)⟩, ⟨12, true, (146757/500000)⟩, ⟨24, true, (188083/500000)⟩, ⟨124, true, (446633/1000000)⟩, ⟨347, true, (11361/100000)⟩, ⟨247, true, (106543/1000000)⟩, ⟨57, true, (67101/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 46, [92, 18, 37], ⟨35, true, (18029/40000)⟩⟩, ⟨.polynomial 21, [91, 8, 77], ⟨45, true, (160101/500000)⟩⟩, ⟨.polynomial 58, [58, 35, 91], ⟨167, true, (164983/1000000)⟩⟩, ⟨.polynomial 47, [9, 86, 79], ⟨245, true, (292543/1000000)⟩⟩, ⟨.polynomial 49, [0, 59], ⟨258, true, (221337/1000000)⟩⟩, ⟨.polynomial 24, [7], ⟨15, true, (146757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [74, 18, 97, 99, 8, 26], ⟨16, true, (53839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [74, 89, 0, 100, 8, 16], ⟨267, true, (26949/250000)⟩⟩]
def state21 : List Endpoint := [⟨267, true, (26949/250000)⟩, ⟨16, true, (53839/500000)⟩, ⟨15, true, (146757/500000)⟩, ⟨258, true, (221337/1000000)⟩, ⟨245, true, (292543/1000000)⟩, ⟨167, true, (164983/1000000)⟩, ⟨45, true, (160101/500000)⟩, ⟨35, true, (18029/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨267, true, (26949/250000)⟩, ⟨16, true, (53839/500000)⟩, ⟨15, true, (146757/500000)⟩, ⟨258, true, (221337/1000000)⟩, ⟨245, true, (292543/1000000)⟩, ⟨167, true, (164983/1000000)⟩, ⟨45, true, (160101/500000)⟩, ⟨35, true, (18029/40000)⟩, ⟨28, true, (309593/1000000)⟩, ⟨12, true, (146757/500000)⟩, ⟨24, true, (188083/500000)⟩, ⟨124, true, (446633/1000000)⟩, ⟨347, true, (11361/100000)⟩, ⟨247, true, (106543/1000000)⟩, ⟨127, true, (26161/125000)⟩, ⟨256, true, (41049/250000)⟩, ⟨136, true, (34941/250000)⟩, ⟨138, true, (220451/1000000)⟩, ⟨123, true, (55917/500000)⟩, ⟨235, true, (9629/100000)⟩, ⟨14, true, (50539/100000)⟩, ⟨38, true, (362037/1000000)⟩, ⟨37, true, (3301/10000)⟩, ⟨34, true, (209869/500000)⟩, ⟨58, true, (137621/500000)⟩, ⟨237, true, (95481/1000000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 17, 19, 21, 22, 23, 24, 28, 29, 30, 33, 39, 40, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [41, 56, 1, 67, 23, 61, 55], ⟨346, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [42, 57, 2, 68, 8, 20, 54], ⟨356, true, (242753/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [43, 58, 3, 69, 24, 27, 54], ⟨367, true, (144493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [44, 59, 4, 70, 24, 62, 20], ⟨368, true, (89039/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [41, 0, 66, 70, 11, 28], ⟨56, true, (58649/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [42, 1, 67, 71, 69, 17, 51], ⟨467, true, (9633/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [40, 56, 63, 19, 15, 26, 8], ⟨17, true, (322071/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [34, 12, 1, 55, 68, 25, 67], ⟨237, true, (4787/50000)⟩⟩]
def state22 : List Endpoint := [⟨237, true, (4787/50000)⟩, ⟨17, true, (322071/1000000)⟩, ⟨467, true, (9633/100000)⟩, ⟨56, true, (58649/500000)⟩, ⟨368, true, (89039/500000)⟩, ⟨367, true, (144493/1000000)⟩, ⟨356, true, (242753/1000000)⟩, ⟨346, true, (117113/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 27, [14, 37], ⟨58, true, (55419/200000)⟩⟩, ⟨.polynomial 50, [29, 40], ⟨18, true, (299641/1000000)⟩⟩, ⟨.polynomial 28, [77, 5, 25], ⟨25, true, (187247/500000)⟩⟩, ⟨.polynomial 1, [78, 12, 67], ⟨12, true, (146839/500000)⟩⟩, ⟨.polynomial 29, [79, 75, 12], ⟨27, true, (73449/250000)⟩⟩, ⟨.polynomial 31, [79, 78, 12], ⟨34, true, (210113/500000)⟩⟩, ⟨.polynomial 32, [80, 9, 12], ⟨35, true, (453051/1000000)⟩⟩, ⟨.polynomial 51, [81, 16, 31], ⟨13, true, (170221/500000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (170221/500000)⟩, ⟨35, true, (453051/1000000)⟩, ⟨34, true, (210113/500000)⟩, ⟨27, true, (73449/250000)⟩, ⟨12, true, (146839/500000)⟩, ⟨25, true, (187247/500000)⟩, ⟨18, true, (299641/1000000)⟩, ⟨58, true, (55419/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 33, [82, 79, 13], ⟨37, true, (330493/1000000)⟩⟩, ⟨.polynomial 34, [83, 79, 13], ⟨38, true, (182039/500000)⟩⟩, ⟨.polynomial 35, [82, 11, 66], ⟨14, true, (508071/1000000)⟩⟩, ⟨.polynomial 36, [7, 84, 86, 0, 61], ⟨16, true, (108061/1000000)⟩⟩, ⟨.polynomial 38, [5, 82, 86, 11, 57], ⟨56, true, (117973/1000000)⟩⟩, ⟨.polynomial 52, [88, 35, 8, 77, 62], ⟨267, true, (107951/1000000)⟩⟩, ⟨.polynomial 53, [83, 37, 82, 26, 48], ⟨235, true, (48603/500000)⟩⟩, ⟨.polynomial 6, [84, 79, 83, 34, 49], ⟨123, true, (3589/31250)⟩⟩]
def state24 : List Endpoint := [⟨123, true, (3589/31250)⟩, ⟨235, true, (48603/500000)⟩, ⟨267, true, (107951/1000000)⟩, ⟨56, true, (117973/1000000)⟩, ⟨16, true, (108061/1000000)⟩, ⟨14, true, (508071/1000000)⟩, ⟨38, true, (182039/500000)⟩, ⟨37, true, (330493/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 7, [8, 78, 6, 79, 64], ⟨138, true, (110911/500000)⟩⟩, ⟨.polynomial 40, [1, 90, 81, 11, 85, 6, 67], ⟨136, true, (140597/1000000)⟩⟩, ⟨.polynomial 41, [12, 82, 81, 93, 7, 86, 64], ⟨246, true, (47653/250000)⟩⟩, ⟨.polynomial 13, [12, 83, 80, 94, 29, 87, 65], ⟨256, true, (41251/250000)⟩⟩, ⟨.polynomial 42, [3, 95, 18, 88, 10, 84, 66], ⟨268, true, (62391/500000)⟩⟩, ⟨.polynomial 43, [82, 16, 31, 21, 13, 86, 68], ⟨127, true, (42089/200000)⟩⟩, ⟨.polynomial 54, [83, 38, 32, 89, 14, 33, 69], ⟨128, true, (10681/40000)⟩⟩, ⟨.polynomial 14, [20, 79, 88, 12, 18, 82, 64], ⟨57, true, (67521/500000)⟩⟩]
def state25 : List Endpoint := [⟨57, true, (67521/500000)⟩, ⟨128, true, (10681/40000)⟩, ⟨127, true, (42089/200000)⟩, ⟨268, true, (62391/500000)⟩, ⟨256, true, (41251/250000)⟩, ⟨246, true, (47653/250000)⟩, ⟨136, true, (140597/1000000)⟩, ⟨138, true, (110911/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨57, true, (67521/500000)⟩, ⟨128, true, (10681/40000)⟩, ⟨127, true, (42089/200000)⟩, ⟨268, true, (62391/500000)⟩, ⟨256, true, (41251/250000)⟩, ⟨246, true, (47653/250000)⟩, ⟨136, true, (140597/1000000)⟩, ⟨138, true, (110911/500000)⟩, ⟨123, true, (3589/31250)⟩, ⟨235, true, (48603/500000)⟩, ⟨267, true, (107951/1000000)⟩, ⟨56, true, (117973/1000000)⟩, ⟨16, true, (108061/1000000)⟩, ⟨14, true, (508071/1000000)⟩, ⟨38, true, (182039/500000)⟩, ⟨37, true, (330493/1000000)⟩, ⟨13, true, (170221/500000)⟩, ⟨34, true, (210113/500000)⟩, ⟨12, true, (146839/500000)⟩, ⟨58, true, (55419/200000)⟩, ⟨237, true, (4787/50000)⟩, ⟨17, true, (322071/1000000)⟩, ⟨356, true, (242753/1000000)⟩, ⟨28, true, (309593/1000000)⟩, ⟨24, true, (188083/500000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 23, 24, 25, 30, 40, 42, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [18, 45, 1, 63, 23, 47, 34], ⟨247, true, (3359/31250)⟩⟩, ⟨.polynomial 55, [17, 46, 8, 64, 15, 48, 35], ⟨347, true, (11441/100000)⟩⟩, ⟨.polynomial 56, [26, 42, 15], ⟨124, true, (45083/100000)⟩⟩, ⟨.polynomial 16, [69, 67, 8], ⟨24, true, (94153/250000)⟩⟩, ⟨.polynomial 45, [70, 16, 59], ⟨12, true, (294061/1000000)⟩⟩, ⟨.polynomial 57, [71, 67, 15], ⟨27, true, (293951/1000000)⟩⟩, ⟨.polynomial 17, [72, 67, 9], ⟨28, true, (155391/500000)⟩⟩, ⟨.polynomial 46, [72, 18, 29], ⟨35, true, (226863/500000)⟩⟩]
def state26 : List Endpoint := [⟨35, true, (226863/500000)⟩, ⟨28, true, (155391/500000)⟩, ⟨27, true, (293951/1000000)⟩, ⟨12, true, (294061/1000000)⟩, ⟨24, true, (94153/250000)⟩, ⟨124, true, (45083/100000)⟩, ⟨347, true, (11441/100000)⟩, ⟨247, true, (3359/31250)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 21, [71, 8, 57], ⟨45, true, (160521/500000)⟩⟩, ⟨.polynomial 58, [38, 30, 71], ⟨167, true, (10479/62500)⟩⟩, ⟨.polynomial 47, [9, 66, 59], ⟨245, true, (18343/62500)⟩⟩, ⟨.polynomial 49, [0, 39], ⟨258, true, (55513/250000)⟩⟩, ⟨.polynomial 24, [7], ⟨15, true, (294061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [54, 18, 77, 79, 8, 26], ⟨16, true, (108113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [54, 69, 0, 80, 8, 16], ⟨267, true, (13529/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [55, 70, 1, 81, 32, 75, 69], ⟨346, true, (234331/1000000)⟩⟩]
def state27 : List Endpoint := [⟨346, true, (234331/1000000)⟩, ⟨267, true, (13529/125000)⟩, ⟨16, true, (108113/1000000)⟩, ⟨15, true, (294061/1000000)⟩, ⟨258, true, (55513/250000)⟩, ⟨245, true, (18343/62500)⟩, ⟨167, true, (10479/62500)⟩, ⟨45, true, (160521/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [56, 71, 2, 82, 8, 25, 68], ⟨356, true, (3049/12500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [57, 72, 3, 83, 32, 37, 68], ⟨367, true, (36161/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [58, 73, 4, 84, 32, 76, 25], ⟨368, true, (17881/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [55, 0, 80, 84, 11, 38], ⟨56, true, (59041/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [56, 1, 81, 85, 83, 18, 65], ⟨467, true, (96459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [54, 70, 77, 20, 16, 34, 8], ⟨17, true, (64581/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [48, 12, 1, 69, 82, 30, 81], ⟨237, true, (96183/1000000)⟩⟩, ⟨.polynomial 27, [14, 51], ⟨58, true, (138911/500000)⟩⟩]
def state28 : List Endpoint := [⟨58, true, (138911/500000)⟩, ⟨237, true, (96183/1000000)⟩, ⟨17, true, (64581/200000)⟩, ⟨467, true, (96459/1000000)⟩, ⟨56, true, (59041/500000)⟩, ⟨368, true, (17881/100000)⟩, ⟨367, true, (36161/250000)⟩, ⟨356, true, (3049/12500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 50, [37, 54], ⟨18, true, (30123/100000)⟩⟩, ⟨.polynomial 28, [91, 5, 29], ⟨25, true, (188043/500000)⟩⟩, ⟨.polynomial 1, [92, 12, 81], ⟨12, true, (294113/1000000)⟩⟩, ⟨.polynomial 29, [93, 89, 12], ⟨27, true, (36779/125000)⟩⟩, ⟨.polynomial 31, [93, 92, 12], ⟨34, true, (420331/1000000)⟩⟩, ⟨.polynomial 32, [94, 9, 12], ⟨35, true, (227501/500000)⟩⟩, ⟨.polynomial 51, [95, 16, 36], ⟨13, true, (34171/100000)⟩⟩, ⟨.polynomial 33, [96, 93, 13], ⟨37, true, (82661/250000)⟩⟩]
def state29 : List Endpoint := [⟨37, true, (82661/250000)⟩, ⟨13, true, (34171/100000)⟩, ⟨35, true, (227501/500000)⟩, ⟨34, true, (420331/1000000)⟩, ⟨27, true, (36779/125000)⟩, ⟨12, true, (294113/1000000)⟩, ⟨25, true, (188043/500000)⟩, ⟨18, true, (30123/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨37, true, (82661/250000)⟩, ⟨13, true, (34171/100000)⟩, ⟨35, true, (227501/500000)⟩, ⟨34, true, (420331/1000000)⟩, ⟨27, true, (36779/125000)⟩, ⟨12, true, (294113/1000000)⟩, ⟨25, true, (188043/500000)⟩, ⟨18, true, (30123/100000)⟩, ⟨58, true, (138911/500000)⟩, ⟨237, true, (96183/1000000)⟩, ⟨17, true, (64581/200000)⟩, ⟨368, true, (17881/100000)⟩, ⟨356, true, (3049/12500)⟩, ⟨15, true, (294061/1000000)⟩, ⟨258, true, (55513/250000)⟩, ⟨245, true, (18343/62500)⟩, ⟨28, true, (155391/500000)⟩, ⟨24, true, (94153/250000)⟩, ⟨124, true, (45083/100000)⟩, ⟨127, true, (42089/200000)⟩, ⟨256, true, (41251/250000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 19, 20, 21, 25, 28, 29, 34, 36, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 34, [61, 57, 11], ⟨38, true, (36481/100000)⟩⟩, ⟨.polynomial 35, [60, 11, 44], ⟨14, true, (101781/200000)⟩⟩, ⟨.polynomial 36, [7, 62, 64, 0, 39], ⟨16, true, (13529/125000)⟩⟩, ⟨.polynomial 38, [5, 60, 64, 11, 35], ⟨56, true, (59203/500000)⟩⟩, ⟨.polynomial 52, [66, 23, 8, 55, 40], ⟨267, true, (108293/1000000)⟩⟩, ⟨.polynomial 53, [61, 25, 60, 20, 26], ⟨235, true, (97579/1000000)⟩⟩, ⟨.polynomial 6, [62, 57, 61, 24, 27], ⟨123, true, (57871/500000)⟩⟩, ⟨.polynomial 7, [8, 56, 6, 57, 42], ⟨138, true, (222333/1000000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (222333/1000000)⟩, ⟨123, true, (57871/500000)⟩, ⟨235, true, (97579/1000000)⟩, ⟨267, true, (108293/1000000)⟩, ⟨56, true, (59203/500000)⟩, ⟨16, true, (13529/125000)⟩, ⟨14, true, (101781/200000)⟩, ⟨38, true, (36481/100000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 40, [1, 68, 59, 11, 63, 6, 45], ⟨136, true, (35211/250000)⟩⟩, ⟨.polynomial 41, [12, 60, 59, 71, 7, 64, 42], ⟨246, true, (38149/200000)⟩⟩, ⟨.polynomial 13, [12, 61, 58, 72, 23, 65, 43], ⟨256, true, (41339/250000)⟩⟩, ⟨.polynomial 42, [3, 73, 18, 66, 10, 62, 44], ⟨268, true, (125181/1000000)⟩⟩, ⟨.polynomial 43, [60, 16, 25, 21, 13, 64, 46], ⟨127, true, (210999/1000000)⟩⟩, ⟨.polynomial 54, [61, 29, 26, 67, 14, 27, 47], ⟨128, true, (134129/500000)⟩⟩, ⟨.polynomial 14, [20, 57, 66, 12, 18, 60, 42], ⟨57, true, (135361/1000000)⟩⟩, ⟨.polynomial 15, [20, 56, 1, 74, 31, 58, 45], ⟨247, true, (107841/1000000)⟩⟩]
def state31 : List Endpoint := [⟨247, true, (107841/1000000)⟩, ⟨57, true, (135361/1000000)⟩, ⟨128, true, (134129/500000)⟩, ⟨127, true, (210999/1000000)⟩, ⟨268, true, (125181/1000000)⟩, ⟨256, true, (41339/250000)⟩, ⟨246, true, (38149/200000)⟩, ⟨136, true, (35211/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 55, [17, 57, 8, 75, 15, 59, 46], ⟨347, true, (717/6250)⟩⟩, ⟨.polynomial 56, [34, 53, 15], ⟨124, true, (45211/100000)⟩⟩, ⟨.polynomial 16, [80, 78, 8], ⟨24, true, (75349/200000)⟩⟩, ⟨.polynomial 45, [81, 16, 70], ⟨12, true, (36779/125000)⟩⟩, ⟨.polynomial 57, [82, 78, 15], ⟨27, true, (294293/1000000)⟩⟩, ⟨.polynomial 17, [83, 78, 9], ⟨28, true, (311181/1000000)⟩⟩, ⟨.polynomial 46, [83, 18, 34], ⟨35, true, (227663/500000)⟩⟩, ⟨.polynomial 21, [82, 8, 68], ⟨45, true, (321361/1000000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (321361/1000000)⟩, ⟨35, true, (227663/500000)⟩, ⟨28, true, (311181/1000000)⟩, ⟨27, true, (294293/1000000)⟩, ⟨12, true, (36779/125000)⟩, ⟨24, true, (75349/200000)⟩, ⟨124, true, (45211/100000)⟩, ⟨347, true, (717/6250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 58, [49, 34, 82], ⟨167, true, (84249/500000)⟩⟩, ⟨.polynomial 47, [9, 77, 70], ⟨245, true, (293841/1000000)⟩⟩, ⟨.polynomial 49, [0, 50], ⟨258, true, (222319/1000000)⟩⟩, ⟨.polynomial 24, [7], ⟨15, true, (36779/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [65, 18, 88, 90, 8, 26], ⟨16, true, (13531/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [65, 80, 0, 91, 8, 16], ⟨267, true, (4337/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [66, 81, 1, 92, 33, 86, 80], ⟨346, true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [67, 82, 2, 93, 8, 25, 79], ⟨356, true, (244477/1000000)⟩⟩]
def state33 : List Endpoint := [⟨356, true, (244477/1000000)⟩, ⟨346, true, (234353/1000000)⟩, ⟨267, true, (4337/40000)⟩, ⟨16, true, (13531/125000)⟩, ⟨15, true, (36779/125000)⟩, ⟨258, true, (222319/1000000)⟩, ⟨245, true, (293841/1000000)⟩, ⟨167, true, (84249/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [68, 83, 3, 94, 32, 41, 79], ⟨367, true, (36197/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [69, 84, 4, 95, 32, 87, 25], ⟨368, true, (44769/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [66, 0, 91, 95, 11, 42], ⟨56, true, (59229/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [67, 1, 92, 96, 94, 18, 76], ⟨467, true, (96509/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [65, 81, 88, 20, 16, 34, 8], ⟨17, true, (161583/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [59, 12, 1, 80, 93, 30, 92], ⟨237, true, (19263/200000)⟩⟩, ⟨.polynomial 27, [14, 62], ⟨58, true, (139049/500000)⟩⟩, ⟨.polynomial 50, [37, 65], ⟨18, true, (12069/40000)⟩⟩]
def state34 : List Endpoint := [⟨18, true, (12069/40000)⟩, ⟨58, true, (139049/500000)⟩, ⟨237, true, (19263/200000)⟩, ⟨17, true, (161583/500000)⟩, ⟨467, true, (96509/1000000)⟩, ⟨56, true, (59229/500000)⟩, ⟨368, true, (44769/250000)⟩, ⟨367, true, (36197/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨18, true, (12069/40000)⟩, ⟨58, true, (139049/500000)⟩, ⟨237, true, (19263/200000)⟩, ⟨17, true, (161583/500000)⟩, ⟨56, true, (59229/500000)⟩, ⟨368, true, (44769/250000)⟩, ⟨367, true, (36197/250000)⟩, ⟨356, true, (244477/1000000)⟩, ⟨346, true, (234353/1000000)⟩, ⟨267, true, (4337/40000)⟩, ⟨16, true, (13531/125000)⟩, ⟨15, true, (36779/125000)⟩, ⟨258, true, (222319/1000000)⟩, ⟨245, true, (293841/1000000)⟩, ⟨28, true, (311181/1000000)⟩, ⟨24, true, (75349/200000)⟩, ⟨124, true, (45211/100000)⟩, ⟨127, true, (210999/1000000)⟩, ⟨256, true, (41339/250000)⟩, ⟨136, true, (35211/250000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 21, 22, 27, 29, 31, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 28, [61, 4, 18], ⟨25, true, (188407/500000)⟩⟩, ⟨.polynomial 1, [62, 11, 51], ⟨12, true, (36781/125000)⟩⟩, ⟨.polynomial 29, [63, 59, 11], ⟨27, true, (11777/40000)⟩⟩, ⟨.polynomial 31, [63, 62, 11], ⟨34, true, (420353/1000000)⟩⟩, ⟨.polynomial 32, [64, 8, 11], ⟨35, true, (91187/200000)⟩⟩, ⟨.polynomial 51, [65, 15, 24], ⟨13, true, (85523/250000)⟩⟩, ⟨.polynomial 33, [66, 63, 12], ⟨37, true, (82697/250000)⟩⟩, ⟨.polynomial 34, [67, 63, 12], ⟨38, true, (91269/250000)⟩⟩]
def state35 : List Endpoint := [⟨38, true, (91269/250000)⟩, ⟨37, true, (82697/250000)⟩, ⟨13, true, (85523/250000)⟩, ⟨35, true, (91187/200000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨27, true, (11777/40000)⟩, ⟨12, true, (36781/125000)⟩, ⟨25, true, (188407/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 35, [66, 11, 50], ⟨14, true, (254583/500000)⟩⟩, ⟨.polynomial 36, [7, 68, 70, 0, 45], ⟨16, true, (54143/500000)⟩⟩, ⟨.polynomial 38, [5, 66, 70, 11, 41], ⟨56, true, (118601/1000000)⟩⟩, ⟨.polynomial 52, [72, 28, 8, 61, 46], ⟨267, true, (108453/1000000)⟩⟩, ⟨.polynomial 53, [67, 30, 66, 25, 32], ⟨235, true, (97729/1000000)⟩⟩, ⟨.polynomial 6, [68, 63, 67, 29, 33], ⟨123, true, (58007/500000)⟩⟩, ⟨.polynomial 7, [8, 62, 6, 63, 48], ⟨138, true, (22251/100000)⟩⟩, ⟨.polynomial 40, [1, 74, 65, 11, 69, 6, 51], ⟨136, true, (140919/1000000)⟩⟩]
def state36 : List Endpoint := [⟨136, true, (140919/1000000)⟩, ⟨138, true, (22251/100000)⟩, ⟨123, true, (58007/500000)⟩, ⟨235, true, (97729/1000000)⟩, ⟨267, true, (108453/1000000)⟩, ⟨56, true, (118601/1000000)⟩, ⟨16, true, (54143/500000)⟩, ⟨14, true, (254583/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 41, [12, 66, 65, 77, 7, 70, 48], ⟨246, true, (38157/200000)⟩⟩, ⟨.polynomial 13, [12, 67, 64, 78, 28, 71, 49], ⟨256, true, (20689/125000)⟩⟩, ⟨.polynomial 42, [3, 79, 18, 72, 10, 68, 50], ⟨268, true, (125313/1000000)⟩⟩, ⟨.polynomial 43, [66, 16, 30, 21, 13, 70, 52], ⟨127, true, (52799/250000)⟩⟩, ⟨.polynomial 54, [67, 34, 31, 73, 14, 32, 53], ⟨128, true, (26867/100000)⟩⟩, ⟨.polynomial 14, [20, 63, 72, 12, 18, 66, 48], ⟨57, true, (135493/1000000)⟩⟩, ⟨.polynomial 15, [20, 62, 1, 80, 36, 64, 51], ⟨247, true, (53979/500000)⟩⟩, ⟨.polynomial 55, [17, 63, 8, 81, 15, 65, 52], ⟨347, true, (57411/500000)⟩⟩]
def state37 : List Endpoint := [⟨347, true, (57411/500000)⟩, ⟨247, true, (53979/500000)⟩, ⟨57, true, (135493/1000000)⟩, ⟨128, true, (26867/100000)⟩, ⟨127, true, (52799/250000)⟩, ⟨268, true, (125313/1000000)⟩, ⟨256, true, (20689/125000)⟩, ⟨246, true, (38157/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 56, [39, 59, 15], ⟨124, true, (56563/125000)⟩⟩, ⟨.polynomial 16, [86, 84, 8], ⟨24, true, (75357/200000)⟩⟩, ⟨.polynomial 45, [87, 16, 76], ⟨12, true, (147143/500000)⟩⟩, ⟨.polynomial 57, [88, 84, 15], ⟨27, true, (294453/1000000)⟩⟩, ⟨.polynomial 17, [89, 84, 9], ⟨28, true, (311313/1000000)⟩⟩, ⟨.polynomial 46, [89, 18, 36], ⟨35, true, (228039/500000)⟩⟩, ⟨.polynomial 21, [88, 8, 74], ⟨45, true, (321493/1000000)⟩⟩, ⟨.polynomial 58, [55, 34, 88], ⟨167, true, (168759/1000000)⟩⟩]
def state38 : List Endpoint := [⟨167, true, (168759/1000000)⟩, ⟨45, true, (321493/1000000)⟩, ⟨35, true, (228039/500000)⟩, ⟨28, true, (311313/1000000)⟩, ⟨27, true, (294453/1000000)⟩, ⟨12, true, (147143/500000)⟩, ⟨24, true, (75357/200000)⟩, ⟨124, true, (56563/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 47, [9, 83, 76], ⟨245, true, (146979/500000)⟩⟩, ⟨.polynomial 49, [0, 56], ⟨258, true, (27801/125000)⟩⟩, ⟨.polynomial 24, [7], ⟨15, true, (147143/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [71, 18, 94, 96, 8, 26], ⟨16, true, (108291/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [71, 86, 0, 97, 8, 16], ⟨267, true, (108501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [72, 87, 1, 98, 33, 92, 86], ⟨346, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [73, 88, 2, 99, 8, 25, 85], ⟨356, true, (61181/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [74, 89, 3, 100, 32, 41, 85], ⟨367, true, (36213/250000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (36213/250000)⟩, ⟨356, true, (61181/250000)⟩, ⟨346, true, (117179/500000)⟩, ⟨267, true, (108501/1000000)⟩, ⟨16, true, (108291/1000000)⟩, ⟨15, true, (147143/500000)⟩, ⟨258, true, (27801/125000)⟩, ⟨245, true, (146979/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (36213/250000)⟩, ⟨356, true, (61181/250000)⟩, ⟨346, true, (117179/500000)⟩, ⟨267, true, (108501/1000000)⟩, ⟨16, true, (108291/1000000)⟩, ⟨15, true, (147143/500000)⟩, ⟨258, true, (27801/125000)⟩, ⟨245, true, (146979/500000)⟩, ⟨167, true, (168759/1000000)⟩, ⟨45, true, (321493/1000000)⟩, ⟨35, true, (228039/500000)⟩, ⟨28, true, (311313/1000000)⟩, ⟨12, true, (147143/500000)⟩, ⟨24, true, (75357/200000)⟩, ⟨124, true, (56563/125000)⟩, ⟨347, true, (57411/500000)⟩, ⟨247, true, (53979/500000)⟩, ⟨127, true, (52799/250000)⟩, ⟨256, true, (20689/125000)⟩, ⟨136, true, (140919/1000000)⟩, ⟨138, true, (22251/100000)⟩, ⟨123, true, (58007/500000)⟩, ⟨14, true, (254583/500000)⟩, ⟨38, true, (91269/250000)⟩, ⟨58, true, (139049/500000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 20, 22, 24, 25, 26, 31, 32, 41, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [40, 55, 4, 66, 23, 58, 20], ⟨368, true, (44793/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [37, 0, 62, 66, 11, 25], ⟨56, true, (3707/31250)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [38, 1, 63, 67, 65, 17, 47], ⟨467, true, (3861/40000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [36, 52, 59, 19, 15, 25, 8], ⟨17, true, (20203/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [30, 12, 1, 51, 64, 25, 63], ⟨237, true, (24089/250000)⟩⟩, ⟨.polynomial 27, [14, 33], ⟨58, true, (69553/250000)⟩⟩, ⟨.polynomial 50, [28, 36], ⟨18, true, (7547/25000)⟩⟩, ⟨.polynomial 28, [73, 5, 25], ⟨25, true, (23571/62500)⟩⟩]
def state40 : List Endpoint := [⟨25, true, (23571/62500)⟩, ⟨18, true, (7547/25000)⟩, ⟨58, true, (69553/250000)⟩, ⟨237, true, (24089/250000)⟩, ⟨17, true, (20203/62500)⟩, ⟨467, true, (3861/40000)⟩, ⟨56, true, (3707/31250)⟩, ⟨368, true, (44793/250000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 1, [74, 12, 63], ⟨12, true, (294291/1000000)⟩⟩, ⟨.polynomial 29, [75, 71, 12], ⟨27, true, (294501/1000000)⟩⟩, ⟨.polynomial 31, [75, 74, 12], ⟨34, true, (210179/500000)⟩⟩, ⟨.polynomial 32, [76, 9, 12], ⟨35, true, (114087/250000)⟩⟩, ⟨.polynomial 51, [77, 16, 31], ⟨13, true, (34221/100000)⟩⟩, ⟨.polynomial 33, [78, 75, 13], ⟨37, true, (82713/250000)⟩⟩, ⟨.polynomial 34, [79, 75, 13], ⟨38, true, (91293/250000)⟩⟩, ⟨.polynomial 35, [78, 11, 62], ⟨14, true, (7957/15625)⟩⟩]
def state41 : List Endpoint := [⟨14, true, (7957/15625)⟩, ⟨38, true, (91293/250000)⟩, ⟨37, true, (82713/250000)⟩, ⟨13, true, (34221/100000)⟩, ⟨35, true, (114087/250000)⟩, ⟨34, true, (210179/500000)⟩, ⟨27, true, (294501/1000000)⟩, ⟨12, true, (294291/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 36, [7, 80, 82, 0, 57], ⟨16, true, (108303/1000000)⟩⟩, ⟨.polynomial 38, [5, 78, 82, 11, 53], ⟨56, true, (118687/1000000)⟩⟩, ⟨.polynomial 52, [84, 35, 8, 73, 58], ⟨267, true, (3391/31250)⟩⟩, ⟨.polynomial 53, [79, 37, 78, 26, 44], ⟨235, true, (97787/1000000)⟩⟩, ⟨.polynomial 6, [80, 75, 79, 34, 45], ⟨123, true, (58049/500000)⟩⟩, ⟨.polynomial 7, [8, 74, 6, 75, 60], ⟨138, true, (222571/1000000)⟩⟩, ⟨.polynomial 40, [1, 86, 77, 11, 81, 6, 63], ⟨136, true, (70471/500000)⟩⟩, ⟨.polynomial 41, [12, 78, 77, 89, 7, 82, 60], ⟨246, true, (190797/1000000)⟩⟩]
def state42 : List Endpoint := [⟨246, true, (190797/1000000)⟩, ⟨136, true, (70471/500000)⟩, ⟨138, true, (222571/1000000)⟩, ⟨123, true, (58049/500000)⟩, ⟨235, true, (97787/1000000)⟩, ⟨267, true, (3391/31250)⟩, ⟨56, true, (118687/1000000)⟩, ⟨16, true, (108303/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 13, [12, 79, 76, 90, 29, 83, 61], ⟨256, true, (82789/500000)⟩⟩, ⟨.polynomial 42, [3, 91, 18, 84, 10, 80, 62], ⟨268, true, (125357/1000000)⟩⟩, ⟨.polynomial 43, [78, 16, 31, 21, 13, 82, 64], ⟨127, true, (42253/200000)⟩⟩, ⟨.polynomial 54, [79, 38, 32, 85, 14, 33, 65], ⟨128, true, (67201/250000)⟩⟩, ⟨.polynomial 14, [20, 75, 84, 12, 18, 78, 60], ⟨57, true, (135547/1000000)⟩⟩, ⟨.polynomial 15, [20, 74, 1, 92, 40, 76, 63], ⟨247, true, (26999/250000)⟩⟩, ⟨.polynomial 55, [17, 75, 8, 93, 15, 77, 64], ⟨347, true, (14357/125000)⟩⟩, ⟨.polynomial 56, [44, 71, 15], ⟨124, true, (226313/500000)⟩⟩]
def state43 : List Endpoint := [⟨124, true, (226313/500000)⟩, ⟨347, true, (14357/125000)⟩, ⟨247, true, (26999/250000)⟩, ⟨57, true, (135547/1000000)⟩, ⟨128, true, (67201/250000)⟩, ⟨127, true, (42253/200000)⟩, ⟨268, true, (125357/1000000)⟩, ⟨256, true, (82789/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨124, true, (226313/500000)⟩, ⟨347, true, (14357/125000)⟩, ⟨247, true, (26999/250000)⟩, ⟨57, true, (135547/1000000)⟩, ⟨127, true, (42253/200000)⟩, ⟨268, true, (125357/1000000)⟩, ⟨256, true, (82789/500000)⟩, ⟨246, true, (190797/1000000)⟩, ⟨136, true, (70471/500000)⟩, ⟨138, true, (222571/1000000)⟩, ⟨123, true, (58049/500000)⟩, ⟨235, true, (97787/1000000)⟩, ⟨267, true, (3391/31250)⟩, ⟨56, true, (118687/1000000)⟩, ⟨16, true, (108303/1000000)⟩, ⟨14, true, (7957/15625)⟩, ⟨38, true, (91293/250000)⟩, ⟨37, true, (82713/250000)⟩, ⟨34, true, (210179/500000)⟩, ⟨58, true, (69553/250000)⟩, ⟨237, true, (24089/250000)⟩, ⟨17, true, (20203/62500)⟩, ⟨356, true, (61181/250000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨146, false, (132383/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨148, false, (189/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 26, 27, 28, 33, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 16, [64, 62, 7], ⟨24, true, (376797/1000000)⟩⟩, ⟨.polynomial 45, [65, 15, 54], ⟨12, true, (294303/1000000)⟩⟩, ⟨.polynomial 57, [66, 62, 14], ⟨27, true, (18407/62500)⟩⟩, ⟨.polynomial 17, [67, 62, 8], ⟨28, true, (311357/1000000)⟩⟩, ⟨.polynomial 46, [67, 17, 26], ⟨35, true, (456411/1000000)⟩⟩, ⟨.polynomial 21, [66, 8, 52], ⟨45, true, (321547/1000000)⟩⟩, ⟨.polynomial 58, [33, 27, 66], ⟨167, true, (168841/1000000)⟩⟩, ⟨.polynomial 47, [9, 61, 54], ⟨245, true, (73499/250000)⟩⟩]
def state44 : List Endpoint := [⟨245, true, (73499/250000)⟩, ⟨167, true, (168841/1000000)⟩, ⟨45, true, (321547/1000000)⟩, ⟨35, true, (456411/1000000)⟩, ⟨28, true, (311357/1000000)⟩, ⟨27, true, (18407/62500)⟩, ⟨12, true, (294303/1000000)⟩, ⟨24, true, (376797/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 49, [0, 34], ⟨258, true, (55609/250000)⟩⟩, ⟨.polynomial 24, [7], ⟨15, true, (294303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [49, 17, 72, 74, 8, 25], ⟨16, true, (6769/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [49, 64, 0, 75, 8, 15], ⟨267, true, (108529/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [50, 65, 1, 76, 30, 70, 64], ⟨346, true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [51, 66, 2, 77, 8, 24, 63], ⟨356, true, (61207/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [52, 67, 3, 78, 31, 34, 63], ⟨367, true, (36219/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [53, 68, 4, 79, 31, 71, 24], ⟨368, true, (35841/200000)⟩⟩]
def state45 : List Endpoint := [⟨368, true, (35841/200000)⟩, ⟨367, true, (36219/250000)⟩, ⟨356, true, (61207/250000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨267, true, (108529/1000000)⟩, ⟨16, true, (6769/62500)⟩, ⟨15, true, (294303/1000000)⟩, ⟨258, true, (55609/250000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [50, 0, 75, 79, 11, 35], ⟨56, true, (118697/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [51, 1, 76, 80, 78, 18, 60], ⟨467, true, (96531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [49, 65, 72, 20, 16, 33, 8], ⟨17, true, (323273/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [43, 12, 1, 64, 77, 29, 76], ⟨237, true, (6023/62500)⟩⟩, ⟨.polynomial 27, [14, 46], ⟨58, true, (278259/1000000)⟩⟩, ⟨.polynomial 50, [36, 49], ⟨18, true, (37741/125000)⟩⟩, ⟨.polynomial 28, [86, 5, 28], ⟨25, true, (15091/40000)⟩⟩, ⟨.polynomial 1, [87, 12, 76], ⟨12, true, (9197/31250)⟩⟩]
def state46 : List Endpoint := [⟨12, true, (9197/31250)⟩, ⟨25, true, (15091/40000)⟩, ⟨18, true, (37741/125000)⟩, ⟨58, true, (278259/1000000)⟩, ⟨237, true, (6023/62500)⟩, ⟨17, true, (323273/1000000)⟩, ⟨467, true, (96531/1000000)⟩, ⟨56, true, (118697/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 29, [88, 84, 12], ⟨27, true, (294529/1000000)⟩⟩, ⟨.polynomial 31, [88, 87, 12], ⟨34, true, (420359/1000000)⟩⟩, ⟨.polynomial 32, [89, 9, 12], ⟨35, true, (18261/40000)⟩⟩, ⟨.polynomial 51, [90, 16, 35], ⟨13, true, (171123/500000)⟩⟩, ⟨.polynomial 33, [91, 88, 13], ⟨37, true, (82719/250000)⟩⟩, ⟨.polynomial 34, [92, 88, 13], ⟨38, true, (73041/200000)⟩⟩, ⟨.polynomial 35, [91, 11, 75], ⟨14, true, (509273/1000000)⟩⟩, ⟨.polynomial 36, [7, 93, 95, 0, 70], ⟨16, true, (27077/250000)⟩⟩]
def state47 : List Endpoint := [⟨16, true, (27077/250000)⟩, ⟨14, true, (509273/1000000)⟩, ⟨38, true, (73041/200000)⟩, ⟨37, true, (82719/250000)⟩, ⟨13, true, (171123/500000)⟩, ⟨35, true, (18261/40000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨27, true, (294529/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨16, true, (27077/250000)⟩, ⟨14, true, (509273/1000000)⟩, ⟨38, true, (73041/200000)⟩, ⟨37, true, (82719/250000)⟩, ⟨13, true, (171123/500000)⟩, ⟨35, true, (18261/40000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨27, true, (294529/1000000)⟩, ⟨12, true, (9197/31250)⟩, ⟨25, true, (15091/40000)⟩, ⟨18, true, (37741/125000)⟩, ⟨58, true, (278259/1000000)⟩, ⟨237, true, (6023/62500)⟩, ⟨17, true, (323273/1000000)⟩, ⟨356, true, (61207/250000)⟩, ⟨15, true, (294303/1000000)⟩, ⟨258, true, (55609/250000)⟩, ⟨245, true, (73499/250000)⟩, ⟨28, true, (311357/1000000)⟩, ⟨24, true, (376797/1000000)⟩, ⟨124, true, (226313/500000)⟩, ⟨127, true, (42253/200000)⟩, ⟨256, true, (82789/500000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 18, 22, 23, 24, 28, 31, 32, 36, 38, 55, 57, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 38, [5, 56, 60, 11, 31], ⟨56, true, (118723/1000000)⟩⟩, ⟨.polynomial 52, [62, 22, 8, 51, 36], ⟨267, true, (27133/250000)⟩⟩, ⟨.polynomial 53, [57, 24, 56, 19, 25], ⟨235, true, (9781/100000)⟩⟩, ⟨.polynomial 6, [58, 53, 57, 23, 26], ⟨123, true, (29031/250000)⟩⟩, ⟨.polynomial 7, [8, 52, 6, 53, 38], ⟨138, true, (3478/15625)⟩⟩, ⟨.polynomial 40, [1, 64, 55, 11, 59, 6, 41], ⟨136, true, (140949/1000000)⟩⟩, ⟨.polynomial 13, [11, 56, 53, 67, 21, 60, 38], ⟨256, true, (33121/200000)⟩⟩, ⟨.polynomial 42, [2, 68, 17, 61, 9, 57, 39], ⟨268, true, (31343/250000)⟩⟩]
def state48 : List Endpoint := [⟨268, true, (31343/250000)⟩, ⟨256, true, (33121/200000)⟩, ⟨136, true, (140949/1000000)⟩, ⟨138, true, (3478/15625)⟩, ⟨123, true, (29031/250000)⟩, ⟨235, true, (9781/100000)⟩, ⟨267, true, (27133/250000)⟩, ⟨56, true, (118723/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 43, [55, 15, 23, 20, 12, 59, 41], ⟨127, true, (211289/1000000)⟩⟩, ⟨.polynomial 54, [56, 27, 24, 62, 13, 25, 42], ⟨128, true, (268847/1000000)⟩⟩, ⟨.polynomial 14, [19, 52, 61, 11, 17, 55, 37], ⟨57, true, (8473/62500)⟩⟩, ⟨.polynomial 15, [19, 51, 1, 69, 29, 53, 40], ⟨247, true, (13501/125000)⟩⟩, ⟨.polynomial 55, [16, 52, 7, 70, 14, 54, 41], ⟨347, true, (114867/1000000)⟩⟩, ⟨.polynomial 56, [32, 48, 14], ⟨124, true, (452663/1000000)⟩⟩, ⟨.polynomial 45, [75, 14, 64], ⟨12, true, (73577/250000)⟩⟩, ⟨.polynomial 57, [76, 72, 13], ⟨27, true, (73633/250000)⟩⟩]
def state49 : List Endpoint := [⟨27, true, (73633/250000)⟩, ⟨12, true, (73577/250000)⟩, ⟨124, true, (452663/1000000)⟩, ⟨347, true, (114867/1000000)⟩, ⟨247, true, (13501/125000)⟩, ⟨57, true, (8473/62500)⟩, ⟨128, true, (268847/1000000)⟩, ⟨127, true, (211289/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 17, [77, 72, 8], ⟨28, true, (77843/250000)⟩⟩, ⟨.polynomial 46, [77, 16, 31], ⟨35, true, (456551/1000000)⟩⟩, ⟨.polynomial 59, [78, 18, 12], ⟨13, true, (342257/1000000)⟩⟩, ⟨.polynomial 21, [77, 8, 63], ⟨45, true, (10049/31250)⟩⟩, ⟨.polynomial 47, [8, 71, 64], ⟨245, true, (36751/125000)⟩⟩, ⟨.polynomial 60, [34, 45], ⟨79, true, (244587/1000000)⟩⟩, ⟨.polynomial 49, [1, 47], ⟨258, true, (44489/200000)⟩⟩, ⟨.polynomial 24, [8], ⟨15, true, (73577/250000)⟩⟩]
def state50 : List Endpoint := [⟨15, true, (73577/250000)⟩, ⟨258, true, (44489/200000)⟩, ⟨79, true, (244587/1000000)⟩, ⟨245, true, (36751/125000)⟩, ⟨45, true, (10049/31250)⟩, ⟨13, true, (342257/1000000)⟩, ⟨35, true, (456551/1000000)⟩, ⟨28, true, (77843/250000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [59, 74, 24, 85, 8, 15], ⟨267, true, (54269/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [60, 75, 25, 86, 7, 22, 72], ⟨356, true, (244871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [61, 76, 26, 87, 29, 38, 72], ⟨367, true, (36221/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,8, false⟩, [62, 77, 27, 88, 29, 80, 22], ⟨368, true, (179217/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [63, 78, 28, 89, 17, 79, 66], ⟨567, true, (51067/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [60, 1, 85, 89, 11, 40], ⟨56, true, (118727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [61, 2, 86, 90, 88, 17, 70], ⟨467, true, (96533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [59, 75, 82, 19, 16, 32, 7], ⟨17, true, (323281/1000000)⟩⟩]
def state51 : List Endpoint := [⟨17, true, (323281/1000000)⟩, ⟨467, true, (96533/1000000)⟩, ⟨56, true, (118727/1000000)⟩, ⟨567, true, (51067/500000)⟩, ⟨368, true, (179217/1000000)⟩, ⟨367, true, (36221/250000)⟩, ⟨356, true, (244871/1000000)⟩, ⟨267, true, (54269/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨17, true, (323281/1000000)⟩, ⟨467, true, (96533/1000000)⟩, ⟨56, true, (118727/1000000)⟩, ⟨567, true, (51067/500000)⟩, ⟨368, true, (179217/1000000)⟩, ⟨367, true, (36221/250000)⟩, ⟨356, true, (244871/1000000)⟩, ⟨267, true, (54269/500000)⟩, ⟨15, true, (73577/250000)⟩, ⟨258, true, (44489/200000)⟩, ⟨79, true, (244587/1000000)⟩, ⟨245, true, (36751/125000)⟩, ⟨45, true, (10049/31250)⟩, ⟨13, true, (342257/1000000)⟩, ⟨28, true, (77843/250000)⟩, ⟨12, true, (73577/250000)⟩, ⟨124, true, (452663/1000000)⟩, ⟨127, true, (211289/1000000)⟩, ⟨256, true, (33121/200000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨246, false, (436973/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 18, 23, 25, 38, 55, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 27, [12, 21], ⟨58, true, (278277/1000000)⟩⟩, ⟨.polynomial 28, [53, 3, 19], ⟨25, true, (94333/250000)⟩⟩, ⟨.polynomial 29, [54, 50, 9], ⟨27, true, (147269/500000)⟩⟩, ⟨.polynomial 32, [54, 5, 9], ⟨35, true, (228299/500000)⟩⟩, ⟨.polynomial 33, [55, 52, 9], ⟨37, true, (82721/250000)⟩⟩, ⟨.polynomial 34, [56, 52, 9], ⟨38, true, (365217/1000000)⟩⟩, ⟨.polynomial 35, [55, 6, 41], ⟨14, true, (509281/1000000)⟩⟩, ⟨.polynomial 61, [56, 17, 39], ⟨49, true, (430587/1000000)⟩⟩]
def state52 : List Endpoint := [⟨49, true, (430587/1000000)⟩, ⟨14, true, (509281/1000000)⟩, ⟨38, true, (365217/1000000)⟩, ⟨37, true, (82721/250000)⟩, ⟨35, true, (228299/500000)⟩, ⟨27, true, (147269/500000)⟩, ⟨25, true, (94333/250000)⟩, ⟨58, true, (278277/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 62, [45, 9, 11], ⟨456, true, (291667/1000000)⟩⟩, ⟨.polynomial 36, [24, 59, 61, 2, 39], ⟨16, true, (108309/1000000)⟩⟩, ⟨.polynomial 38, [6, 57, 61, 9, 37], ⟨56, true, (118737/1000000)⟩⟩, ⟨.polynomial 52, [63, 28, 8, 52, 40], ⟨267, true, (108539/1000000)⟩⟩, ⟨.polynomial 53, [58, 30, 57, 23, 32], ⟨235, true, (48909/500000)⟩⟩, ⟨.polynomial 6, [59, 54, 58, 29, 33], ⟨123, true, (29033/250000)⟩⟩, ⟨.polynomial 63, [33, 50, 26, 54, 36], ⟨48, true, (119877/1000000)⟩⟩, ⟨.polynomial 40, [1, 65, 56, 34, 60, 8, 45], ⟨136, true, (140951/1000000)⟩⟩]
def state53 : List Endpoint := [⟨136, true, (140951/1000000)⟩, ⟨48, true, (119877/1000000)⟩, ⟨123, true, (29033/250000)⟩, ⟨235, true, (48909/500000)⟩, ⟨267, true, (108539/1000000)⟩, ⟨56, true, (118737/1000000)⟩, ⟨16, true, (108309/1000000)⟩, ⟨456, true, (291667/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 54, [55, 30, 24, 60, 29, 25, 44], ⟨128, true, (134431/500000)⟩⟩, ⟨.polynomial 14, [15, 52, 59, 10, 14, 55, 40], ⟨57, true, (16947/125000)⟩⟩, ⟨.polynomial 15, [33, 51, 1, 67, 32, 53, 43], ⟨247, true, (27003/250000)⟩⟩, ⟨.polynomial 45, [71, 9, 60], ⟨12, true, (294309/1000000)⟩⟩, ⟨.polynomial 45, [49, 10, 61], ⟨26, false, (116049/500000)⟩⟩, ⟨.polynomial 57, [73, 69, 9], ⟨27, true, (294539/1000000)⟩⟩, ⟨.polynomial 46, [73, 11, 28], ⟨35, true, (14269/31250)⟩⟩, ⟨.polynomial 59, [74, 13, 7], ⟨13, true, (17113/50000)⟩⟩]
def state54 : List Endpoint := [⟨13, true, (17113/50000)⟩, ⟨35, true, (14269/31250)⟩, ⟨27, true, (294539/1000000)⟩, ⟨26, false, (116049/500000)⟩, ⟨12, true, (294309/1000000)⟩, ⟨247, true, (27003/250000)⟩, ⟨57, true, (16947/125000)⟩, ⟨128, true, (134431/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨13, true, (17113/50000)⟩, ⟨35, true, (14269/31250)⟩, ⟨27, true, (294539/1000000)⟩, ⟨26, false, (116049/500000)⟩, ⟨12, true, (294309/1000000)⟩, ⟨247, true, (27003/250000)⟩, ⟨57, true, (16947/125000)⟩, ⟨136, true, (140951/1000000)⟩, ⟨48, true, (119877/1000000)⟩, ⟨235, true, (48909/500000)⟩, ⟨56, true, (118737/1000000)⟩, ⟨16, true, (108309/1000000)⟩, ⟨456, true, (291667/1000000)⟩, ⟨49, true, (430587/1000000)⟩, ⟨14, true, (509281/1000000)⟩, ⟨38, true, (365217/1000000)⟩, ⟨37, true, (82721/250000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 43, 45, 48, 50, 52, 53, 55, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 73, 74, 75, 76] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 64, [12, 18], ⟨568, true, (110337/500000)⟩⟩, ⟨.polynomial 24, [5], ⟨15, true, (294309/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [24, 33, 13, 42, 3, 11, 31], ⟨356, true, (30611/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [24, 0, 13, 42, 11, 33, 30], ⟨468, true, (100509/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [24, 32, 10, 41, 40, 0, 3], ⟨678, true, (111683/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [24, 33, 37, 10, 9, 19, 3], ⟨17, true, (323283/1000000)⟩⟩]
def state55 : List Endpoint := [⟨17, true, (323283/1000000)⟩, ⟨678, true, (111683/1000000)⟩, ⟨468, true, (100509/1000000)⟩, ⟨356, true, (30611/125000)⟩, ⟨15, true, (294309/1000000)⟩, ⟨568, true, (110337/500000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-294309/1000000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-365217/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-420359/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-17113/50000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-119877/1000000),[])]
def factor5 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-430587/1000000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((116049/500000),[])]
def factor13 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-100509/1000000),[])]
def factor15 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-108309/1000000),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-140951/1000000),[])]
def factor17 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-294539/1000000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-323283/1000000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-111683/1000000),[])]
def factor21 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-82721/250000),[])]
def factor26 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor37 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor38 : Polynomial := [(1,[6]), (-1,[1])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (294309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((294309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (365217/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((365217/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (420359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((420359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (17113/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((17113/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (119877/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((119877/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (430587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((430587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨248, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, false, (116049/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((116049/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (100509/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((100509/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (108309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((108309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (140951/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((140951/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (294539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((294539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (323283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((323283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (111683/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((111683/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (82721/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((82721/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t6
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((27209/125000),(36517/100000)), ((195427/500000),(281713/500000)), ((645529/1000000),(81777/100000)), ((125517/200000),(433023/500000)), ((237427/500000),(81777/100000)), ((63483/100000),(433023/500000)), ((9001/62500),(326271/1000000)), ((27209/125000),(184047/500000)), ((248803/500000),(818101/1000000)), ((52591/125000),(391663/500000)), ((84503/100000),1), ((365223/1000000),(31657/55000)), ((28687/200000),(112619/200000)), ((158681/200000),1)]

def box0 : Box := [((31/251),(36517/100000)), ((195427/500000),(31657/55000)), ((90907/200000),(220/251)), ((4851/10000),(220/251)), ((23343/55000),(220/251)), ((63483/100000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((365223/1000000),(31657/55000)), ((31/251),(31657/55000)), ((598751/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(36517/100000)⟩, ⟨0,1,true,(195427/500000)⟩, ⟨0,5,true,(63483/100000)⟩, ⟨1,11,true,(365223/1000000)⟩, ⟨2,3,true,(85627/200000)⟩, ⟨3,2,true,(90907/200000)⟩, ⟨4,3,true,(4851/10000)⟩, ⟨5,13,true,(598751/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36517/100000)), ((195427/500000),(31657/55000)), ((552429/1000000),(818101/1000000)), ((573011/1000000),(220/251)), ((23343/55000),(870881/1000000)), ((63483/100000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((84503/100000),1), ((365223/1000000),(31657/55000)), ((31/251),(31657/55000)), ((86531/125000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(552429/1000000)⟩, ⟨7,3,true,(103579/200000)⟩, ⟨7,10,true,(750781/1000000)⟩, ⟨8,2,false,(818101/1000000)⟩, ⟨8,3,true,(573011/1000000)⟩, ⟨8,10,true,(84503/100000)⟩, ⟨9,4,false,(870881/1000000)⟩, ⟨10,13,true,(86531/125000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36517/100000)), ((195427/500000),(31657/55000)), ((552429/1000000),(818101/1000000)), ((573011/1000000),(220/251)), ((23343/55000),(870881/1000000)), ((63483/100000),(175113/200000)), ((9001/62500),(453733/1000000)), ((27209/125000),(549143/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((84503/100000),1), ((365223/1000000),(31657/55000)), ((31/251),(31657/55000)), ((158681/200000),1)]
def cutGroup2 : List Cut := [⟨11,5,false,(175113/200000)⟩, ⟨11,13,true,(158681/200000)⟩, ⟨12,7,false,(843603/1000000)⟩, ⟨13,7,true,(27209/125000)⟩, ⟨14,6,false,(401707/500000)⟩, ⟨15,6,true,(9001/62500)⟩, ⟨16,6,false,(453733/1000000)⟩, ⟨16,7,false,(549143/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36517/100000)), ((195427/500000),(31657/55000)), ((552429/1000000),(818101/1000000)), ((573011/1000000),(220/251)), ((23343/55000),(870881/1000000)), ((63483/100000),(175113/200000)), ((9001/62500),(326271/1000000)), ((27209/125000),(184047/500000)), ((429863/1000000),(818101/1000000)), ((198709/500000),(391663/500000)), ((84503/100000),1), ((365223/1000000),(31657/55000)), ((31/251),(31657/55000)), ((158681/200000),1)]
def cutGroup3 : List Cut := [⟨17,9,true,(5997/20000)⟩, ⟨18,8,false,(818101/1000000)⟩, ⟨19,8,true,(429863/1000000)⟩, ⟨20,9,true,(198709/500000)⟩, ⟨21,9,false,(391663/500000)⟩, ⟨22,7,false,(20167/40000)⟩, ⟨23,7,false,(184047/500000)⟩, ⟨24,6,false,(326271/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((27209/125000),(36517/100000)), ((195427/500000),(281713/500000)), ((645529/1000000),(818101/1000000)), ((573011/1000000),(175113/200000)), ((23343/55000),(818101/1000000)), ((63483/100000),(175113/200000)), ((9001/62500),(326271/1000000)), ((27209/125000),(184047/500000)), ((248803/500000),(818101/1000000)), ((409731/1000000),(391663/500000)), ((84503/100000),1), ((365223/1000000),(31657/55000)), ((31/251),(31657/55000)), ((158681/200000),1)]
def cutGroup4 : List Cut := [⟨25,9,true,(404453/1000000)⟩, ⟨26,9,true,(409731/1000000)⟩, ⟨27,8,true,(248803/500000)⟩, ⟨28,3,false,(175113/200000)⟩, ⟨29,4,false,(818101/1000000)⟩, ⟨30,0,true,(27209/125000)⟩, ⟨30,1,false,(281713/500000)⟩, ⟨30,2,true,(645529/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((27209/125000),(36517/100000)), ((195427/500000),(281713/500000)), ((645529/1000000),(81777/100000)), ((125517/200000),(433023/500000)), ((23343/55000),(81777/100000)), ((63483/100000),(433023/500000)), ((9001/62500),(326271/1000000)), ((27209/125000),(184047/500000)), ((248803/500000),(818101/1000000)), ((409731/1000000),(391663/500000)), ((84503/100000),1), ((365223/1000000),(31657/55000)), ((28687/200000),(112619/200000)), ((158681/200000),1)]
def cutGroup5 : List Cut := [⟨31,2,false,(81777/100000)⟩, ⟨31,3,true,(125517/200000)⟩, ⟨32,4,false,(81777/100000)⟩, ⟨33,3,false,(433023/500000)⟩, ⟨33,12,false,(568049/1000000)⟩, ⟨34,5,false,(433023/500000)⟩, ⟨34,12,false,(112619/200000)⟩, ⟨35,12,true,(28687/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def cutGroup6 : List Cut := [⟨36,4,true,(237427/500000)⟩, ⟨37,9,true,(52591/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor38.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor38 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAEP hAPR hBHP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hkept35 := retain_endpoints hstate34 retainChecked35
  have hstate35 := replayWithCorners_sound hs hx hr hkept35 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  exact coordinate_false p hs hstate55

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmpp
