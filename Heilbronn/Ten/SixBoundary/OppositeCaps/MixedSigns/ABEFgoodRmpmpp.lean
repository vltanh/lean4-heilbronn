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

/-! The scalar contradiction of the AB/EF route rmpmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpp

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

def facts : List SFact := [Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,1) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,5) true, Bracket.fact (7,2,8) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,5) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,5) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,5) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 5, .central false, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨5, .hull 6, .central false, .hull 4, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,1) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (6,9,4) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨27, false, (514555822101/759275000000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (0,2,7) true (514555822101/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((514555822101/759275000000))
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
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (1,[12, 246]), (-1,[26, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,5,1,7⟩
def clause : Clause := [[(1,[25, 127]), (-1,[12, 257]), (-1,[27, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,6⟩
def clause : Clause := [[(-1,[234, 126]), (1,[123, 246]), (-1,[236, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 3 6 7
def clause : Clause := [[(-1,[36, 127]), (1,[367, 12]), (-1,[67, 123]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 1 0 5 6 8
def clause : Clause := [[(-1,[56, 128]), (1,[568, 12]), (-1,[68, 125]), (-1,[58, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [[(-1,[67, 128]), (1,[678, 12]), (-1,[78, 126]), (-1,[68, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 7 0 3 5 1
def clause : Clause := [[(1,[35, 127]), (-1,[135, 27]), (-1,[15, 237]), (-1,[13, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (5,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (1,0,2,7,5) true (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,5,8) 6
def clause : Clause := [[(1,[58]), (-1,[56]), (-1,[568]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨0,2,4,5,1⟩
def clause : Clause := [[(-1,[24, 15]), (1,[25, 14]), (-1,[12, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨5,4,1,6,7⟩
def clause : Clause := [[(-1,[145, 567]), (1,[456, 157]), (-1,[457, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 7 0 2 5 1
def clause : Clause := [[(-1,[25, 147]), (1,[125, 47]), (-1,[15, 247]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 6 3 4 1 7
def clause : Clause := [[(-1,[134, 567]), (-1,[147, 356]), (1,[137, 456]), (-1,[347, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 7 0 2 4 1
def clause : Clause := [[(-1,[24, 157]), (1,[124, 57]), (-1,[14, 257]), (-1,[12, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 1 6 0 2 5 8
def clause : Clause := [[(1,[25, 168]), (-1,[258, 16]), (-1,[58, 126]), (-1,[28, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,5,1,9)
def clause : Clause := [[(-1,[15]), (1,[19]), (1,[59]), (-1,[159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.quad (0,8,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C53

namespace C54
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C54

namespace C55
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,0,3,5,8⟩
def clause : Clause := [[(-1,[23, 258]), (-1,[25, 238]), (1,[28, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,3,4,7⟩
def clause : Clause := [[(-1,[13, 147]), (1,[14, 137]), (-1,[17, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.six 0 7 2 3 1 6
def clause : Clause := [[(-1,[123, 67]), (1,[136, 27]), (-1,[126, 37]), (-1,[236, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,0,2,7,9⟩
def clause : Clause := [[(-1,[25, 579]), (1,[57, 259]), (-1,[59, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C27.terms (by simpa [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C28.terms (by
      have h := p.upper_area.1
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 0 2 7 5 true (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,2) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,2,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,7,5) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,7,5) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (0,8,4,5) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [18, 66, 56], ⟨246, false, (63/125)⟩⟩, ⟨.polynomial 1, [3, 29, 27], ⟨157, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [70, 37, 68, 40, 18], ⟨246, true, (75469/500000)⟩⟩, ⟨.polynomial 3, [70, 39, 68, 40, 20], ⟨127, true, (8699/62500)⟩⟩, ⟨.polynomial 4, [48, 39, 46, 42, 3], ⟨123, true, (3819/40000)⟩⟩, ⟨.polynomial 5, [44, 31, 43, 33, 7], ⟨247, true, (22731/200000)⟩⟩, ⟨.polynomial 6, [67, 28, 54, 36, 9], ⟨15, true, (11851/125000)⟩⟩, ⟨.polynomial 7, [40, 31, 37, 33, 9], ⟨137, true, (137151/1000000)⟩⟩]
def state0 : List Endpoint := [⟨137, true, (137151/1000000)⟩, ⟨15, true, (11851/125000)⟩, ⟨247, true, (22731/200000)⟩, ⟨123, true, (3819/40000)⟩, ⟨127, true, (8699/62500)⟩, ⟨246, true, (75469/500000)⟩, ⟨157, false, (194791/500000)⟩, ⟨246, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [71, 43, 64, 3, 68, 46, 24], ⟨346, true, (6857/40000)⟩⟩, ⟨.polynomial 9, [40, 76, 63, 4, 67, 47, 22], ⟨128, true, (109677/1000000)⟩⟩, ⟨.polynomial 10, [70, 6, 57, 5, 69, 45, 26], ⟨367, true, (5511/50000)⟩⟩, ⟨.polynomial 11, [67, 1, 57, 49, 65, 46, 27], ⟨468, true, (174473/1000000)⟩⟩, ⟨.polynomial 12, [65, 2, 58, 49, 63, 47, 28], ⟨568, true, (34327/250000)⟩⟩, ⟨.polynomial 13, [60, 3, 58, 48, 59, 9, 29], ⟨678, true, (28317/250000)⟩⟩, ⟨.polynomial 14, [76, 49, 44, 80, 7, 56, 25], ⟨256, true, (13297/100000)⟩⟩, ⟨.polynomial 15, [45, 80, 8, 56, 76, 51, 27], ⟨127, true, (4369/25000)⟩⟩]
def state1 : List Endpoint := [⟨127, true, (4369/25000)⟩, ⟨256, true, (13297/100000)⟩, ⟨678, true, (28317/250000)⟩, ⟨568, true, (34327/250000)⟩, ⟨468, true, (174473/1000000)⟩, ⟨367, true, (5511/50000)⟩, ⟨128, true, (109677/1000000)⟩, ⟨346, true, (6857/40000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 72, 13], ⟨24, true, (168469/500000)⟩⟩, ⟨.polynomial 17, [83, 70, 2], ⟨25, true, (31897/100000)⟩⟩, ⟨.polynomial 18, [78, 74, 9], ⟨34, true, (14297/40000)⟩⟩, ⟨.polynomial 19, [79, 66, 8], ⟨37, true, (14811/50000)⟩⟩, ⟨.polynomial 20, [76, 66, 8], ⟨48, true, (360473/1000000)⟩⟩, ⟨.polynomial 21, [74, 67, 8], ⟨58, true, (80827/250000)⟩⟩, ⟨.polynomial 22, [69, 68, 8], ⟨78, true, (74817/250000)⟩⟩, ⟨.polynomial 23, [17, 59, 51], ⟨245, true, (59931/200000)⟩⟩]
def state2 : List Endpoint := [⟨245, true, (59931/200000)⟩, ⟨78, true, (74817/250000)⟩, ⟨58, true, (80827/250000)⟩, ⟨48, true, (360473/1000000)⟩, ⟨37, true, (14811/50000)⟩, ⟨34, true, (14297/40000)⟩, ⟨25, true, (31897/100000)⟩, ⟨24, true, (168469/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [73, 40], ⟨128, true, (80399/500000)⟩⟩, ⟨.polynomial 25, [2, 40], ⟨278, true, (20203/200000)⟩⟩, ⟨.polynomial 26, [2, 27], ⟨258, true, (77859/500000)⟩⟩, ⟨.polynomial 27, [94], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 28, [57], ⟨134, false, (721/1000)⟩⟩, ⟨.polynomial 29, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 30, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 31, [], ⟨19, false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨258, true, (77859/500000)⟩, ⟨278, true, (20203/200000)⟩, ⟨128, true, (80399/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [48, 67, 82, 98, 15, 70], ⟨246, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [49, 68, 83, 99, 14, 77, 66], ⟨346, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [50, 69, 84, 100, 96, 77, 64], ⟨356, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [51, 70, 85, 101, 15, 76, 27], ⟨367, true, (913/6250)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [52, 71, 86, 102, 91, 30, 62], ⟨467, true, (12179/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,8, true⟩, [53, 72, 87, 103, 15, 10, 60], ⟨568, true, (97679/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [54, 73, 88, 104, 87, 13], ⟨168, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [55, 74, 89, 105, 16, 13, 58], ⟨678, true, (6949/50000)⟩⟩]
def state4 : List Endpoint := [⟨678, true, (6949/50000)⟩, ⟨168, true, (94371/1000000)⟩, ⟨568, true, (97679/500000)⟩, ⟨467, true, (12179/125000)⟩, ⟨367, true, (913/6250)⟩, ⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨246, true, (163371/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨678, true, (6949/50000)⟩, ⟨168, true, (94371/1000000)⟩, ⟨568, true, (97679/500000)⟩, ⟨467, true, (12179/125000)⟩, ⟨367, true, (913/6250)⟩, ⟨356, true, (23523/100000)⟩, ⟨346, true, (44171/200000)⟩, ⟨246, true, (163371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨258, true, (77859/500000)⟩, ⟨128, true, (80399/500000)⟩, ⟨245, true, (59931/200000)⟩, ⟨48, true, (360473/1000000)⟩, ⟨25, true, (31897/100000)⟩, ⟨127, true, (4369/25000)⟩, ⟨468, true, (174473/1000000)⟩, ⟨123, true, (3819/40000)⟩, ⟨157, false, (194791/500000)⟩, ⟨246, false, (63/125)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 22, 24, 28, 35, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 56, 57, 58, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 80, 83, 84, 86, 87, 90, 92, 93, 95, 96, 97, 100, 102, 104, 106, 107, 109] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [33, 6, 64, 66, 12, 47, 46], ⟨156, true, (36889/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [32, 46, 62, 64, 38, 37], ⟨27, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [31, 21, 60, 66, 33, 12], ⟨456, false, (550313/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [31, 4, 61, 63, 74, 23, 58], ⟨236, true, (18661/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,5, false⟩, [28, 45, 47, 49, 35, 16], ⟨57, false, (421947/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [29, 46, 48, 50, 62, 61, 25], ⟨237, true, (93399/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [30, 47, 49, 51, 21, 60], ⟨247, true, (1828/15625)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [4, 46, 10, 52, 53, 6], ⟨157, true, (97021/1000000)⟩⟩]
def state5 : List Endpoint := [⟨157, true, (97021/1000000)⟩, ⟨247, true, (1828/15625)⟩, ⟨237, true, (93399/1000000)⟩, ⟨57, false, (421947/1000000)⟩, ⟨236, true, (18661/200000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨156, true, (36889/125000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [20, 29], ⟨17, true, (110117/500000)⟩⟩, ⟨.polynomial 0, [78, 73, 16], ⟨24, true, (349371/1000000)⟩⟩, ⟨.polynomial 33, [76, 74, 16], ⟨34, true, (81371/200000)⟩⟩, ⟨.polynomial 34, [77, 70, 15], ⟨37, true, (4151/12500)⟩⟩, ⟨.polynomial 35, [74, 70, 14], ⟨58, true, (190679/500000)⟩⟩, ⟨.polynomial 36, [72, 71, 13], ⟨78, true, (16249/50000)⟩⟩, ⟨.polynomial 37, [7, 67, 59], ⟨245, true, (18937/62500)⟩⟩, ⟨.polynomial 1, [60, 58, 7], ⟨145, true, (283021/1000000)⟩⟩]
def state6 : List Endpoint := [⟨145, true, (283021/1000000)⟩, ⟨245, true, (18937/62500)⟩, ⟨78, true, (16249/50000)⟩, ⟨58, true, (190679/500000)⟩, ⟨37, true, (4151/12500)⟩, ⟨34, true, (81371/200000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨17, true, (110117/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 38, [6, 28, 86, 81, 52], ⟨14, true, (794/3125)⟩⟩, ⟨.polynomial 2, [7, 69, 86, 71, 52], ⟨246, true, (166039/1000000)⟩⟩, ⟨.polynomial 4, [75, 70, 14, 72, 40], ⟨123, true, (23933/250000)⟩⟩, ⟨.polynomial 5, [4, 62, 73, 64, 43], ⟨247, true, (117531/1000000)⟩⟩, ⟨.polynomial 39, [4, 59, 65, 19, 17], ⟨157, true, (97701/1000000)⟩⟩, ⟨.polynomial 40, [72, 81, 5, 87, 68, 85, 32], ⟨56, true, (107181/1000000)⟩⟩, ⟨.polynomial 11, [86, 36, 80, 76, 38, 74, 57], ⟨468, true, (8117/40000)⟩⟩, ⟨.polynomial 13, [82, 37, 9, 75, 81, 41, 58], ⟨678, true, (141737/1000000)⟩⟩]
def state7 : List Endpoint := [⟨678, true, (141737/1000000)⟩, ⟨468, true, (8117/40000)⟩, ⟨56, true, (107181/1000000)⟩, ⟨157, true, (97701/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨123, true, (23933/250000)⟩, ⟨246, true, (166039/1000000)⟩, ⟨14, true, (794/3125)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 14, [91, 76, 71, 93, 36, 20, 56], ⟨256, true, (159053/1000000)⟩⟩, ⟨.polynomial 41, [42, 68, 37, 5, 95, 70, 50], ⟨47, true, (26331/250000)⟩⟩, ⟨.polynomial 42, [76, 65, 69, 31, 75, 25, 23], ⟨137, true, (161349/1000000)⟩⟩, ⟨.polynomial 43, [17, 6, 10, 80, 97, 72, 53], ⟨57, true, (19101/200000)⟩⟩, ⟨.polynomial 44, [99, 27, 84, 88, 95, 80, 64], ⟨136, true, (54757/500000)⟩⟩, ⟨.polynomial 45, [42, 89, 16, 81, 97, 28, 65], ⟨168, true, (28041/250000)⟩⟩, ⟨.polynomial 46, [74, 21, 17, 73, 46, 9, 61], ⟨178, true, (1057/8000)⟩⟩, ⟨.polynomial 16, [100, 95, 13], ⟨24, true, (352039/1000000)⟩⟩]
def state8 : List Endpoint := [⟨24, true, (352039/1000000)⟩, ⟨178, true, (1057/8000)⟩, ⟨168, true, (28041/250000)⟩, ⟨136, true, (54757/500000)⟩, ⟨57, true, (19101/200000)⟩, ⟨137, true, (161349/1000000)⟩, ⟨47, true, (26331/250000)⟩, ⟨256, true, (159053/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨24, true, (352039/1000000)⟩, ⟨178, true, (1057/8000)⟩, ⟨168, true, (28041/250000)⟩, ⟨136, true, (54757/500000)⟩, ⟨57, true, (19101/200000)⟩, ⟨137, true, (161349/1000000)⟩, ⟨47, true, (26331/250000)⟩, ⟨256, true, (159053/1000000)⟩, ⟨678, true, (141737/1000000)⟩, ⟨468, true, (8117/40000)⟩, ⟨56, true, (107181/1000000)⟩, ⟨157, true, (97701/1000000)⟩, ⟨247, true, (117531/1000000)⟩, ⟨123, true, (23933/250000)⟩, ⟨14, true, (794/3125)⟩, ⟨37, true, (4151/12500)⟩, ⟨34, true, (81371/200000)⟩, ⟨237, true, (93399/1000000)⟩, ⟨57, false, (421947/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨356, true, (23523/100000)⟩, ⟨19, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨235, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 21, 26, 27, 29, 30, 37, 40, 41, 42, 44, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 96, 98, 100, 101, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 17, [62, 10, 7], ⟨25, true, (179617/500000)⟩⟩, ⟨.polynomial 47, [61, 11, 22], ⟨35, true, (435411/1000000)⟩⟩, ⟨.polynomial 48, [62, 60, 5], ⟨13, true, (147757/500000)⟩⟩, ⟨.polynomial 49, [9, 7, 48], ⟨45, true, (293829/1000000)⟩⟩, ⟨.polynomial 20, [63, 60, 13], ⟨48, true, (15557/40000)⟩⟩, ⟨.polynomial 50, [30, 27, 46], ⟨59, true, (123/1000)⟩⟩, ⟨.polynomial 51, [64, 62, 8], ⟨18, true, (74541/250000)⟩⟩, ⟨.polynomial 22, [64, 63, 15], ⟨78, true, (327737/1000000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (327737/1000000)⟩, ⟨18, true, (74541/250000)⟩, ⟨59, true, (123/1000)⟩, ⟨48, true, (15557/40000)⟩, ⟨45, true, (293829/1000000)⟩, ⟨13, true, (147757/500000)⟩, ⟨35, true, (435411/1000000)⟩, ⟨25, true, (179617/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 23, [20, 59, 53], ⟨245, true, (303531/1000000)⟩⟩, ⟨.polynomial 52, [54, 52, 20], ⟨145, true, (283701/1000000)⟩⟩, ⟨.polynomial 53, [34], ⟨58, true, (99/200)⟩⟩, ⟨.polynomial 54, [34], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 55, [7, 51], ⟨248, true, (633/5000)⟩⟩, ⟨.polynomial 24, [6, 50], ⟨128, true, (171843/1000000)⟩⟩, ⟨.polynomial 25, [6, 34], ⟨278, true, (34119/250000)⟩⟩, ⟨.polynomial 26, [6, 39], ⟨258, true, (229651/1000000)⟩⟩]
def state10 : List Endpoint := [⟨258, true, (229651/1000000)⟩, ⟨278, true, (34119/250000)⟩, ⟨128, true, (171843/1000000)⟩, ⟨248, true, (633/5000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨145, true, (283701/1000000)⟩, ⟨245, true, (303531/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 28, [6], ⟨134, false, (716299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [54, 67, 75, 79, 17, 69], ⟨246, true, (166611/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [55, 68, 76, 80, 34, 73, 66], ⟨346, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [56, 69, 77, 81, 17, 73, 65], ⟨356, true, (237589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [57, 70, 78, 82, 35, 37, 25], ⟨367, true, (31839/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [58, 71, 79, 83, 27, 33, 64], ⟨467, true, (25227/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [59, 72, 80, 84, 26, 73, 33], ⟨567, true, (47273/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [60, 73, 81, 85, 15, 8, 24], ⟨678, true, (21879/125000)⟩⟩]
def state11 : List Endpoint := [⟨678, true, (21879/125000)⟩, ⟨567, true, (47273/500000)⟩, ⟨467, true, (25227/250000)⟩, ⟨367, true, (31839/200000)⟩, ⟨356, true, (237589/1000000)⟩, ⟨346, true, (115731/500000)⟩, ⟨246, true, (166611/1000000)⟩, ⟨134, false, (716299/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [59, 5, 83, 84, 49, 70, 14], ⟨156, true, (295633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [56, 34, 81, 84, 64, 12], ⟨246, false, (503923/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [56, 28, 82, 84, 90, 39, 79], ⟨236, true, (93337/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [56, 72, 78, 39, 90, 41, 52], ⟨17, true, (261683/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [55, 39, 71, 73, 87, 38, 86], ⟨67, true, (95291/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [56, 40, 72, 74, 84, 83, 42], ⟨237, true, (93441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [57, 41, 73, 75, 21, 82], ⟨247, true, (58809/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [50, 8, 9, 76, 21, 6], ⟨157, true, (98701/1000000)⟩⟩]
def state12 : List Endpoint := [⟨157, true, (98701/1000000)⟩, ⟨247, true, (58809/500000)⟩, ⟨237, true, (93441/1000000)⟩, ⟨67, true, (95291/1000000)⟩, ⟨17, true, (261683/1000000)⟩, ⟨236, true, (93337/1000000)⟩, ⟨246, false, (503923/1000000)⟩, ⟨156, true, (295633/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [94, 91, 14], ⟨24, true, (352611/1000000)⟩⟩, ⟨.polynomial 33, [93, 92, 14], ⟨34, true, (208731/500000)⟩⟩, ⟨.polynomial 56, [94, 44, 14], ⟨35, true, (43777/100000)⟩⟩, ⟨.polynomial 34, [95, 6, 14], ⟨37, true, (173743/500000)⟩⟩, ⟨.polynomial 36, [7, 92, 12], ⟨78, true, (363323/1000000)⟩⟩, ⟨.polynomial 37, [6, 88, 82], ⟨245, true, (151809/500000)⟩⟩, ⟨.polynomial 1, [83, 81, 6], ⟨145, true, (284701/1000000)⟩⟩, ⟨.polynomial 38, [6, 64, 102, 35, 77], ⟨14, true, (130693/500000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (130693/500000)⟩, ⟨145, true, (284701/1000000)⟩, ⟨245, true, (151809/500000)⟩, ⟨78, true, (363323/1000000)⟩, ⟨37, true, (173743/500000)⟩, ⟨35, true, (43777/100000)⟩, ⟨34, true, (208731/500000)⟩, ⟨24, true, (352611/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨14, true, (130693/500000)⟩, ⟨145, true, (284701/1000000)⟩, ⟨245, true, (151809/500000)⟩, ⟨78, true, (363323/1000000)⟩, ⟨37, true, (173743/500000)⟩, ⟨35, true, (43777/100000)⟩, ⟨34, true, (208731/500000)⟩, ⟨24, true, (352611/1000000)⟩, ⟨237, true, (93441/1000000)⟩, ⟨17, true, (261683/1000000)⟩, ⟨236, true, (93337/1000000)⟩, ⟨246, false, (503923/1000000)⟩, ⟨156, true, (295633/1000000)⟩, ⟨567, true, (47273/500000)⟩, ⟨356, true, (237589/1000000)⟩, ⟨134, false, (716299/1000000)⟩, ⟨258, true, (229651/1000000)⟩, ⟨128, true, (171843/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨18, true, (74541/250000)⟩, ⟨59, true, (123/1000)⟩, ⟨48, true, (15557/40000)⟩, ⟨13, true, (147757/500000)⟩, ⟨25, true, (179617/500000)⟩, ⟨57, false, (421947/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 15, 17, 20, 23, 24, 26, 28, 29, 33, 34, 35, 37, 39, 58, 59, 60, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 98, 99, 100, 101, 102, 103, 104] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 57, [66, 16, 24, 57, 40], ⟨235, true, (95149/1000000)⟩⟩, ⟨.polynomial 2, [8, 55, 65, 57, 42], ⟨246, true, (83367/500000)⟩⟩, ⟨.polynomial 4, [60, 56, 12, 58, 13], ⟨123, true, (47887/500000)⟩⟩, ⟨.polynomial 5, [5, 50, 59, 52, 34], ⟨247, true, (1838/15625)⟩⟩, ⟨.polynomial 39, [5, 17, 53, 16, 30], ⟨157, true, (98873/1000000)⟩⟩, ⟨.polynomial 58, [28, 52, 14, 57, 41], ⟨137, true, (91997/500000)⟩⟩, ⟨.polynomial 40, [59, 66, 7, 68, 56, 67, 21], ⟨56, true, (108103/1000000)⟩⟩, ⟨.polynomial 11, [68, 24, 66, 63, 29, 61, 48], ⟨468, true, (1057/5000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (1057/5000)⟩, ⟨56, true, (108103/1000000)⟩, ⟨137, true, (91997/500000)⟩, ⟨157, true, (98873/1000000)⟩, ⟨247, true, (1838/15625)⟩, ⟨123, true, (47887/500000)⟩, ⟨246, true, (83367/500000)⟩, ⟨235, true, (95149/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 14, [13, 62, 58, 72, 37, 18, 46], ⟨256, true, (40237/250000)⟩⟩, ⟨.polynomial 59, [38, 55, 29, 58, 28, 56, 39], ⟨47, true, (59399/500000)⟩⟩, ⟨.polynomial 43, [17, 5, 10, 65, 75, 59, 42], ⟨57, true, (97113/1000000)⟩⟩, ⟨.polynomial 44, [77, 23, 10, 71, 16, 65, 53], ⟨136, true, (55837/500000)⟩⟩, ⟨.polynomial 45, [28, 72, 31, 66, 75, 24, 54], ⟨168, true, (34379/250000)⟩⟩, ⟨.polynomial 46, [61, 22, 32, 60, 35, 8, 50], ⟨178, true, (78859/500000)⟩⟩, ⟨.polynomial 16, [78, 75, 12], ⟨24, true, (176367/500000)⟩⟩, ⟨.polynomial 17, [79, 8, 6], ⟨25, true, (362051/1000000)⟩⟩]
def state15 : List Endpoint := [⟨25, true, (362051/1000000)⟩, ⟨24, true, (176367/500000)⟩, ⟨178, true, (78859/500000)⟩, ⟨168, true, (34379/250000)⟩, ⟨136, true, (55837/500000)⟩, ⟨57, true, (97113/1000000)⟩, ⟨47, true, (59399/500000)⟩, ⟨256, true, (40237/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [78, 9, 30], ⟨35, true, (109673/250000)⟩⟩, ⟨.polynomial 48, [79, 77, 5], ⟨13, true, (148837/500000)⟩⟩, ⟨.polynomial 49, [8, 7, 67], ⟨45, true, (308911/1000000)⟩⟩, ⟨.polynomial 20, [80, 78, 11], ⟨48, true, (1987/5000)⟩⟩, ⟨.polynomial 51, [80, 79, 7], ⟨18, true, (80879/250000)⟩⟩, ⟨.polynomial 23, [17, 76, 70], ⟨245, true, (18977/62500)⟩⟩, ⟨.polynomial 52, [71, 69, 17], ⟨145, true, (284873/1000000)⟩⟩, ⟨.polynomial 60, [8, 58], ⟨28, true, (93101/1000000)⟩⟩]
def state16 : List Endpoint := [⟨28, true, (93101/1000000)⟩, ⟨145, true, (284873/1000000)⟩, ⟨245, true, (18977/62500)⟩, ⟨18, true, (80879/250000)⟩, ⟨48, true, (1987/5000)⟩, ⟨45, true, (308911/1000000)⟩, ⟨13, true, (148837/500000)⟩, ⟨35, true, (109673/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 55, [4, 67], ⟨248, true, (64679/500000)⟩⟩, ⟨.polynomial 24, [4, 66], ⟨128, true, (93227/500000)⟩⟩, ⟨.polynomial 25, [29, 53], ⟨278, true, (30259/200000)⟩⟩, ⟨.polynomial 26, [5, 55], ⟨258, true, (229727/1000000)⟩⟩, ⟨.polynomial 28, [5], ⟨134, false, (715127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [70, 83, 89, 93, 14, 85], ⟨246, true, (4169/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [71, 84, 90, 94, 36, 88, 82], ⟨346, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [72, 85, 91, 95, 14, 30, 81], ⟨356, true, (1497/6250)⟩⟩]
def state17 : List Endpoint := [⟨356, true, (1497/6250)⟩, ⟨346, true, (116869/500000)⟩, ⟨246, true, (4169/25000)⟩, ⟨134, false, (715127/1000000)⟩, ⟨258, true, (229727/1000000)⟩, ⟨278, true, (30259/200000)⟩, ⟨128, true, (93227/500000)⟩, ⟨248, true, (64679/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [73, 86, 92, 96, 36, 40, 26], ⟨367, true, (20923/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [74, 87, 93, 97, 23, 29, 80], ⟨467, true, (103821/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [75, 88, 94, 98, 23, 89, 29], ⟨567, true, (47571/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [76, 89, 95, 99, 38, 8, 21], ⟨678, true, (19817/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 5, 97, 98, 65, 86, 13], ⟨156, true, (295763/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [72, 29, 96, 98, 80, 12], ⟨246, false, (503583/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [72, 25, 97, 98, 104, 35, 95], ⟨236, true, (46671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [72, 88, 94, 35, 104, 39, 68], ⟨17, true, (133381/500000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (133381/500000)⟩, ⟨236, true, (46671/500000)⟩, ⟨246, false, (503583/1000000)⟩, ⟨156, true, (295763/1000000)⟩, ⟨678, true, (19817/100000)⟩, ⟨567, true, (47571/500000)⟩, ⟨467, true, (103821/1000000)⟩, ⟨367, true, (20923/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨17, true, (133381/500000)⟩, ⟨236, true, (46671/500000)⟩, ⟨246, false, (503583/1000000)⟩, ⟨156, true, (295763/1000000)⟩, ⟨678, true, (19817/100000)⟩, ⟨567, true, (47571/500000)⟩, ⟨467, true, (103821/1000000)⟩, ⟨367, true, (20923/125000)⟩, ⟨356, true, (1497/6250)⟩, ⟨346, true, (116869/500000)⟩, ⟨246, true, (4169/25000)⟩, ⟨134, false, (715127/1000000)⟩, ⟨258, true, (229727/1000000)⟩, ⟨128, true, (93227/500000)⟩, ⟨28, true, (93101/1000000)⟩, ⟨145, true, (284873/1000000)⟩, ⟨245, true, (18977/62500)⟩, ⟨18, true, (80879/250000)⟩, ⟨48, true, (1987/5000)⟩, ⟨45, true, (308911/1000000)⟩, ⟨13, true, (148837/500000)⟩, ⟨25, true, (362051/1000000)⟩, ⟨56, true, (108103/1000000)⟩, ⟨157, true, (98873/1000000)⟩, ⟨123, true, (47887/500000)⟩, ⟨235, true, (95149/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨59, true, (123/1000)⟩, ⟨57, false, (421947/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 24, 33, 35, 37, 39, 58, 59, 61, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [35, 23, 51, 53, 65, 22, 64], ⟨67, true, (1193/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [36, 24, 52, 54, 63, 26, 25], ⟨237, true, (18759/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [37, 25, 53, 55, 18, 62], ⟨247, true, (23527/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [33, 8, 9, 56, 18, 6], ⟨157, true, (99233/1000000)⟩⟩, ⟨.polynomial 0, [71, 69, 14], ⟨24, true, (8819/25000)⟩⟩, ⟨.polynomial 33, [71, 70, 14], ⟨34, true, (209869/500000)⟩⟩, ⟨.polynomial 56, [72, 28, 14], ⟨35, true, (440623/1000000)⟩⟩, ⟨.polynomial 34, [73, 6, 14], ⟨37, true, (22239/62500)⟩⟩]
def state19 : List Endpoint := [⟨37, true, (22239/62500)⟩, ⟨35, true, (440623/1000000)⟩, ⟨34, true, (209869/500000)⟩, ⟨24, true, (8819/25000)⟩, ⟨157, true, (99233/1000000)⟩, ⟨247, true, (23527/200000)⟩, ⟨237, true, (18759/200000)⟩, ⟨67, true, (1193/12500)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 36, [7, 71, 12], ⟨78, true, (38661/100000)⟩⟩, ⟨.polynomial 37, [6, 68, 62], ⟨245, true, (60727/200000)⟩⟩, ⟨.polynomial 1, [63, 61, 6], ⟨145, true, (285233/1000000)⟩⟩, ⟨.polynomial 38, [6, 44, 79, 30, 57], ⟨14, true, (53509/200000)⟩⟩, ⟨.polynomial 57, [81, 24, 33, 73, 56], ⟨235, true, (1494/15625)⟩⟩, ⟨.polynomial 2, [8, 71, 80, 73, 58], ⟨246, true, (83383/500000)⟩⟩, ⟨.polynomial 4, [76, 72, 15, 74, 16], ⟨123, true, (95843/1000000)⟩⟩, ⟨.polynomial 39, [4, 20, 68, 18, 45], ⟨157, true, (19859/200000)⟩⟩]
def state20 : List Endpoint := [⟨157, true, (19859/200000)⟩, ⟨123, true, (95843/1000000)⟩, ⟨246, true, (83383/500000)⟩, ⟨235, true, (1494/15625)⟩, ⟨14, true, (53509/200000)⟩, ⟨145, true, (285233/1000000)⟩, ⟨245, true, (60727/200000)⟩, ⟨78, true, (38661/100000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [36, 67, 16, 72, 56], ⟨137, true, (46781/250000)⟩⟩, ⟨.polynomial 40, [74, 81, 6, 83, 71, 82, 28], ⟨56, true, (108349/1000000)⟩⟩, ⟨.polynomial 61, [3, 17, 76, 10, 19, 18, 49], ⟨136, true, (5623/50000)⟩⟩, ⟨.polynomial 11, [84, 32, 82, 79, 37, 77, 64], ⟨468, true, (108177/500000)⟩⟩, ⟨.polynomial 14, [13, 78, 74, 87, 53, 21, 62], ⟨256, true, (20169/125000)⟩⟩, ⟨.polynomial 59, [54, 71, 38, 74, 48, 72, 55], ⟨47, true, (121607/1000000)⟩⟩, ⟨.polynomial 43, [17, 6, 10, 81, 90, 75, 58], ⟨57, true, (97953/1000000)⟩⟩, ⟨.polynomial 45, [35, 87, 50, 81, 37, 26, 69], ⟨168, true, (137587/1000000)⟩⟩]
def state21 : List Endpoint := [⟨168, true, (137587/1000000)⟩, ⟨57, true, (97953/1000000)⟩, ⟨47, true, (121607/1000000)⟩, ⟨256, true, (20169/125000)⟩, ⟨468, true, (108177/500000)⟩, ⟨136, true, (5623/50000)⟩, ⟨56, true, (108349/1000000)⟩, ⟨137, true, (46781/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 46, [76, 24, 51, 75, 42, 8, 65], ⟨178, true, (7993/50000)⟩⟩, ⟨.polynomial 16, [92, 90, 11], ⟨24, true, (176383/500000)⟩⟩, ⟨.polynomial 17, [93, 8, 5], ⟨25, true, (362701/1000000)⟩⟩, ⟨.polynomial 47, [93, 9, 35], ⟨35, true, (440869/1000000)⟩⟩, ⟨.polynomial 48, [94, 92, 9], ⟨13, true, (14923/50000)⟩⟩, ⟨.polynomial 49, [7, 6, 82], ⟨45, true, (3907/12500)⟩⟩, ⟨.polynomial 20, [95, 93, 10], ⟨48, true, (201177/500000)⟩⟩, ⟨.polynomial 51, [95, 94, 7], ⟨18, true, (323587/1000000)⟩⟩]
def state22 : List Endpoint := [⟨18, true, (323587/1000000)⟩, ⟨48, true, (201177/500000)⟩, ⟨45, true, (3907/12500)⟩, ⟨13, true, (14923/50000)⟩, ⟨35, true, (440869/1000000)⟩, ⟨25, true, (362701/1000000)⟩, ⟨24, true, (176383/500000)⟩, ⟨178, true, (7993/50000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨18, true, (323587/1000000)⟩, ⟨48, true, (201177/500000)⟩, ⟨45, true, (3907/12500)⟩, ⟨13, true, (14923/50000)⟩, ⟨35, true, (440869/1000000)⟩, ⟨25, true, (362701/1000000)⟩, ⟨24, true, (176383/500000)⟩, ⟨178, true, (7993/50000)⟩, ⟨168, true, (137587/1000000)⟩, ⟨57, true, (97953/1000000)⟩, ⟨47, true, (121607/1000000)⟩, ⟨468, true, (108177/500000)⟩, ⟨56, true, (108349/1000000)⟩, ⟨137, true, (46781/250000)⟩, ⟨157, true, (19859/200000)⟩, ⟨123, true, (95843/1000000)⟩, ⟨235, true, (1494/15625)⟩, ⟨14, true, (53509/200000)⟩, ⟨245, true, (60727/200000)⟩, ⟨78, true, (38661/100000)⟩, ⟨37, true, (22239/62500)⟩, ⟨34, true, (209869/500000)⟩, ⟨247, true, (23527/200000)⟩, ⟨237, true, (18759/200000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨59, true, (123/1000)⟩, ⟨57, false, (421947/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 19, 20, 22, 23, 24, 26, 29, 30, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 52, [51, 49, 14], ⟨145, true, (57059/200000)⟩⟩, ⟨.polynomial 60, [7, 38], ⟨28, true, (93109/1000000)⟩⟩, ⟨.polynomial 55, [3, 47], ⟨248, true, (130971/1000000)⟩⟩, ⟨.polynomial 24, [3, 46], ⟨128, true, (37299/200000)⟩⟩, ⟨.polynomial 25, [23, 33], ⟨278, true, (160993/1000000)⟩⟩, ⟨.polynomial 26, [23, 35], ⟨258, true, (229729/1000000)⟩⟩, ⟨.polynomial 28, [5], ⟨134, false, (142941/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [50, 63, 69, 72, 13, 65], ⟨246, true, (166767/1000000)⟩⟩]
def state23 : List Endpoint := [⟨246, true, (166767/1000000)⟩, ⟨134, false, (142941/200000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨278, true, (160993/1000000)⟩, ⟨128, true, (37299/200000)⟩, ⟨248, true, (130971/1000000)⟩, ⟨28, true, (93109/1000000)⟩, ⟨145, true, (57059/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [51, 64, 70, 73, 29, 68, 62], ⟨346, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [52, 65, 71, 74, 13, 25, 61], ⟨356, true, (120127/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [53, 66, 72, 75, 30, 33, 23], ⟨367, true, (170047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [54, 67, 73, 76, 21, 33, 60], ⟨467, true, (13053/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [55, 68, 74, 77, 21, 69, 26], ⟨567, true, (95413/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [56, 69, 75, 78, 32, 8, 20], ⟨678, true, (104379/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [55, 5, 77, 78, 45, 66, 13], ⟨156, true, (29581/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [52, 26, 76, 78, 60, 12], ⟨246, false, (62923/125000)⟩⟩]
def state24 : List Endpoint := [⟨246, false, (62923/125000)⟩, ⟨156, true, (29581/100000)⟩, ⟨678, true, (104379/500000)⟩, ⟨567, true, (95413/1000000)⟩, ⟨467, true, (13053/125000)⟩, ⟨367, true, (170047/1000000)⟩, ⟨356, true, (120127/500000)⟩, ⟨346, true, (117113/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 24, 77, 78, 83, 31, 75], ⟨236, true, (93351/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [52, 68, 74, 39, 83, 34, 48], ⟨17, true, (271041/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [51, 32, 67, 69, 81, 30, 80], ⟨67, true, (2387/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [52, 33, 68, 70, 79, 35, 34], ⟨237, true, (46941/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [48, 7, 8, 71, 19, 5], ⟨157, true, (49727/500000)⟩⟩, ⟨.polynomial 0, [86, 84, 13], ⟨24, true, (352767/1000000)⟩⟩, ⟨.polynomial 33, [86, 85, 13], ⟨34, true, (210113/500000)⟩⟩, ⟨.polynomial 56, [87, 35, 13], ⟨35, true, (441603/1000000)⟩⟩]
def state25 : List Endpoint := [⟨35, true, (441603/1000000)⟩, ⟨34, true, (210113/500000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨157, true, (49727/500000)⟩, ⟨237, true, (46941/500000)⟩, ⟨67, true, (2387/25000)⟩, ⟨17, true, (271041/1000000)⟩, ⟨236, true, (93351/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [88, 5, 13], ⟨37, true, (358527/1000000)⟩⟩, ⟨.polynomial 36, [6, 86, 11], ⟨78, true, (198619/500000)⟩⟩, ⟨.polynomial 1, [77, 75, 5], ⟨145, true, (142727/500000)⟩⟩, ⟨.polynomial 38, [5, 58, 93, 29, 71], ⟨14, true, (269023/1000000)⟩⟩, ⟨.polynomial 57, [95, 22, 33, 87, 70], ⟨235, true, (47861/500000)⟩⟩, ⟨.polynomial 4, [89, 85, 12, 87, 13], ⟨123, true, (5993/62500)⟩⟩, ⟨.polynomial 39, [3, 17, 81, 15, 58], ⟨157, true, (49741/500000)⟩⟩, ⟨.polynomial 58, [34, 80, 13, 85, 69], ⟨137, true, (189633/1000000)⟩⟩]
def state26 : List Endpoint := [⟨137, true, (189633/1000000)⟩, ⟨157, true, (49741/500000)⟩, ⟨123, true, (5993/62500)⟩, ⟨235, true, (47861/500000)⟩, ⟨14, true, (269023/1000000)⟩, ⟨145, true, (142727/500000)⟩, ⟨78, true, (198619/500000)⟩, ⟨37, true, (358527/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨137, true, (189633/1000000)⟩, ⟨157, true, (49741/500000)⟩, ⟨123, true, (5993/62500)⟩, ⟨235, true, (47861/500000)⟩, ⟨14, true, (269023/1000000)⟩, ⟨145, true, (142727/500000)⟩, ⟨78, true, (198619/500000)⟩, ⟨37, true, (358527/1000000)⟩, ⟨35, true, (441603/1000000)⟩, ⟨34, true, (210113/500000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨237, true, (46941/500000)⟩, ⟨67, true, (2387/25000)⟩, ⟨17, true, (271041/1000000)⟩, ⟨236, true, (93351/1000000)⟩, ⟨156, true, (29581/100000)⟩, ⟨356, true, (120127/500000)⟩, ⟨134, false, (142941/200000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨128, true, (37299/200000)⟩, ⟨28, true, (93109/1000000)⟩, ⟨18, true, (323587/1000000)⟩, ⟨48, true, (201177/500000)⟩, ⟨247, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨59, true, (123/1000)⟩, ⟨57, false, (421947/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 22, 25, 26, 28, 30, 32, 33, 54, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [54, 61, 5, 63, 51, 62, 17], ⟨56, true, (54221/500000)⟩⟩, ⟨.polynomial 61, [3, 13, 56, 8, 15, 14, 30], ⟨136, true, (3549/31250)⟩⟩, ⟨.polynomial 11, [64, 21, 62, 59, 24, 57, 44], ⟨468, true, (108713/500000)⟩⟩, ⟨.polynomial 14, [11, 58, 54, 67, 33, 17, 42], ⟨256, true, (80747/500000)⟩⟩, ⟨.polynomial 59, [34, 51, 25, 54, 29, 52, 35], ⟨47, true, (24323/200000)⟩⟩, ⟨.polynomial 43, [15, 6, 9, 61, 70, 55, 38], ⟨57, true, (49093/500000)⟩⟩, ⟨.polynomial 45, [24, 67, 31, 61, 26, 21, 49], ⟨168, true, (137597/1000000)⟩⟩, ⟨.polynomial 46, [56, 20, 32, 55, 29, 8, 45], ⟨178, true, (161259/1000000)⟩⟩]
def state27 : List Endpoint := [⟨178, true, (161259/1000000)⟩, ⟨168, true, (137597/1000000)⟩, ⟨57, true, (49093/500000)⟩, ⟨47, true, (24323/200000)⟩, ⟨256, true, (80747/500000)⟩, ⟨468, true, (108713/500000)⟩, ⟨136, true, (3549/31250)⟩, ⟨56, true, (54221/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 17, [72, 7, 4], ⟨25, true, (45367/125000)⟩⟩, ⟨.polynomial 47, [72, 8, 25], ⟨35, true, (13803/31250)⟩⟩, ⟨.polynomial 48, [73, 71, 8], ⟨13, true, (18723/62500)⟩⟩, ⟨.polynomial 49, [6, 5, 61], ⟨45, true, (312801/1000000)⟩⟩, ⟨.polynomial 20, [74, 72, 9], ⟨48, true, (201713/500000)⟩⟩, ⟨.polynomial 51, [74, 73, 6], ⟨18, true, (323597/1000000)⟩⟩, ⟨.polynomial 52, [64, 62, 15], ⟨145, true, (142741/500000)⟩⟩, ⟨.polynomial 55, [2, 59], ⟨248, true, (3283/25000)⟩⟩]
def state28 : List Endpoint := [⟨248, true, (3283/25000)⟩, ⟨145, true, (142741/500000)⟩, ⟨18, true, (323597/1000000)⟩, ⟨48, true, (201713/500000)⟩, ⟨45, true, (312801/1000000)⟩, ⟨13, true, (18723/62500)⟩, ⟨35, true, (13803/31250)⟩, ⟨25, true, (45367/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [2, 58], ⟨128, true, (186501/1000000)⟩⟩, ⟨.polynomial 25, [23, 46], ⟨278, true, (82709/500000)⟩⟩, ⟨.polynomial 28, [3], ⟨134, false, (357259/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [61, 74, 80, 83, 28, 78, 72], ⟨346, true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [62, 75, 81, 84, 10, 23, 71], ⟨356, true, (60123/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [63, 76, 82, 85, 28, 32, 21], ⟨367, true, (34243/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 4,7, false⟩, [64, 77, 83, 86, 17, 45, 70], ⟨467, true, (52213/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [65, 78, 84, 87, 17, 79, 24], ⟨567, true, (95503/1000000)⟩⟩]
def state29 : List Endpoint := [⟨567, true, (95503/1000000)⟩, ⟨467, true, (52213/500000)⟩, ⟨367, true, (34243/200000)⟩, ⟨356, true, (60123/250000)⟩, ⟨346, true, (234331/1000000)⟩, ⟨134, false, (357259/500000)⟩, ⟨278, true, (82709/500000)⟩, ⟨128, true, (186501/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [66, 79, 85, 88, 30, 6, 16], ⟨678, true, (212787/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [65, 5, 87, 88, 55, 76, 10], ⟨156, true, (29583/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [62, 23, 86, 88, 70, 10], ⟨246, false, (25167/50000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [62, 20, 87, 88, 93, 29, 85], ⟨236, true, (23339/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [62, 78, 84, 51, 93, 32, 58], ⟨17, true, (68017/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 30, 77, 79, 91, 28, 90], ⟨67, true, (19099/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [62, 31, 78, 80, 89, 33, 32], ⟨237, true, (46953/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [59, 7, 8, 81, 16, 5], ⟨157, true, (99537/1000000)⟩⟩]
def state30 : List Endpoint := [⟨157, true, (99537/1000000)⟩, ⟨237, true, (46953/500000)⟩, ⟨67, true, (19099/200000)⟩, ⟨17, true, (68017/250000)⟩, ⟨236, true, (23339/250000)⟩, ⟨246, false, (25167/50000)⟩, ⟨156, true, (29583/100000)⟩, ⟨678, true, (212787/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 33, [95, 94, 12], ⟨34, true, (420331/1000000)⟩⟩, ⟨.polynomial 56, [96, 32, 12], ⟨35, true, (220967/500000)⟩⟩, ⟨.polynomial 34, [97, 4, 12], ⟨37, true, (35971/100000)⟩⟩, ⟨.polynomial 36, [5, 95, 10], ⟨78, true, (200641/500000)⟩⟩, ⟨.polynomial 1, [86, 84, 4], ⟨145, true, (285537/1000000)⟩⟩, ⟨.polynomial 38, [47, 67, 102, 25, 80], ⟨14, true, (841/3125)⟩⟩, ⟨.polynomial 57, [104, 56, 29, 96, 79], ⟨235, true, (1197/12500)⟩⟩, ⟨.polynomial 4, [98, 94, 11, 96, 12], ⟨123, true, (95901/1000000)⟩⟩]
def state31 : List Endpoint := [⟨123, true, (95901/1000000)⟩, ⟨235, true, (1197/12500)⟩, ⟨14, true, (841/3125)⟩, ⟨145, true, (285537/1000000)⟩, ⟨78, true, (200641/500000)⟩, ⟨37, true, (35971/100000)⟩, ⟨35, true, (220967/500000)⟩, ⟨34, true, (420331/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨123, true, (95901/1000000)⟩, ⟨235, true, (1197/12500)⟩, ⟨14, true, (841/3125)⟩, ⟨145, true, (285537/1000000)⟩, ⟨78, true, (200641/500000)⟩, ⟨37, true, (35971/100000)⟩, ⟨35, true, (220967/500000)⟩, ⟨34, true, (420331/1000000)⟩, ⟨237, true, (46953/500000)⟩, ⟨67, true, (19099/200000)⟩, ⟨17, true, (68017/250000)⟩, ⟨236, true, (23339/250000)⟩, ⟨156, true, (29583/100000)⟩, ⟨567, true, (95503/1000000)⟩, ⟨467, true, (52213/500000)⟩, ⟨356, true, (60123/250000)⟩, ⟨134, false, (357259/500000)⟩, ⟨128, true, (186501/1000000)⟩, ⟨18, true, (323597/1000000)⟩, ⟨48, true, (201713/500000)⟩, ⟨13, true, (18723/62500)⟩, ⟨24, true, (352767/1000000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨28, true, (93109/1000000)⟩, ⟨247, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨59, true, (123/1000)⟩, ⟨57, false, (421947/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 16, 17, 19, 21, 23, 26, 27, 29, 50, 58, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 39, [3, 13, 51, 12, 29], ⟨157, true, (49773/500000)⟩⟩, ⟨.polynomial 58, [21, 50, 11, 55, 39], ⟨137, true, (47587/250000)⟩⟩, ⟨.polynomial 40, [57, 64, 5, 66, 54, 65, 18], ⟨56, true, (108481/1000000)⟩⟩, ⟨.polynomial 61, [3, 12, 59, 8, 14, 13, 33], ⟨136, true, (356/3125)⟩⟩, ⟨.polynomial 11, [67, 21, 65, 62, 23, 60, 47], ⟨468, true, (217657/1000000)⟩⟩, ⟨.polynomial 14, [11, 61, 57, 70, 36, 16, 45], ⟨256, true, (161543/1000000)⟩⟩, ⟨.polynomial 59, [37, 54, 24, 57, 32, 55, 38], ⟨47, true, (7601/62500)⟩⟩, ⟨.polynomial 43, [28, 6, 9, 64, 73, 58, 41], ⟨57, true, (49111/500000)⟩⟩]
def state32 : List Endpoint := [⟨57, true, (49111/500000)⟩, ⟨47, true, (7601/62500)⟩, ⟨256, true, (161543/1000000)⟩, ⟨468, true, (217657/1000000)⟩, ⟨136, true, (356/3125)⟩, ⟨56, true, (108481/1000000)⟩, ⟨137, true, (47587/250000)⟩, ⟨157, true, (49773/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [30, 70, 34, 64, 31, 20, 52], ⟨168, true, (86/625)⟩⟩, ⟨.polynomial 46, [59, 19, 35, 58, 28, 8, 48], ⟨178, true, (161589/1000000)⟩⟩, ⟨.polynomial 17, [75, 7, 4], ⟨25, true, (22689/62500)⟩⟩, ⟨.polynomial 47, [75, 8, 26], ⟨35, true, (441973/1000000)⟩⟩, ⟨.polynomial 48, [76, 74, 8], ⟨13, true, (3749/12500)⟩⟩, ⟨.polynomial 49, [6, 5, 64], ⟨45, true, (156419/500000)⟩⟩, ⟨.polynomial 20, [77, 75, 9], ⟨48, true, (403657/1000000)⟩⟩, ⟨.polynomial 51, [77, 76, 6], ⟨18, true, (809/2500)⟩⟩]
def state33 : List Endpoint := [⟨18, true, (809/2500)⟩, ⟨48, true, (403657/1000000)⟩, ⟨45, true, (156419/500000)⟩, ⟨13, true, (3749/12500)⟩, ⟨35, true, (441973/1000000)⟩, ⟨25, true, (22689/62500)⟩, ⟨178, true, (161589/1000000)⟩, ⟨168, true, (86/625)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 52, [67, 65, 15], ⟨145, true, (142773/500000)⟩⟩, ⟨.polynomial 55, [2, 62], ⟨248, true, (26279/200000)⟩⟩, ⟨.polynomial 24, [2, 61], ⟨128, true, (93251/500000)⟩⟩, ⟨.polynomial 25, [23, 49], ⟨278, true, (83551/500000)⟩⟩, ⟨.polynomial 28, [3], ⟨134, false, (357227/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [64, 77, 83, 86, 28, 81, 75], ⟨346, true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [65, 78, 84, 87, 10, 23, 74], ⟨356, true, (240573/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [66, 79, 85, 88, 28, 31, 21], ⟨367, true, (42909/250000)⟩⟩]
def state34 : List Endpoint := [⟨367, true, (42909/250000)⟩, ⟨356, true, (240573/1000000)⟩, ⟨346, true, (234353/1000000)⟩, ⟨134, false, (357227/500000)⟩, ⟨278, true, (83551/500000)⟩, ⟨128, true, (93251/500000)⟩, ⟨248, true, (26279/200000)⟩, ⟨145, true, (142773/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [67, 80, 86, 89, 16, 81, 23], ⟨567, true, (3821/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [68, 81, 87, 90, 29, 5, 15], ⟨678, true, (42841/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [67, 4, 89, 90, 57, 78, 9], ⟨156, true, (147919/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [64, 22, 88, 90, 72, 9], ⟨246, false, (503331/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [64, 19, 89, 90, 95, 28, 87], ⟨236, true, (46679/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [64, 80, 86, 53, 95, 31, 60], ⟨17, true, (34017/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 29, 79, 81, 93, 27, 92], ⟨67, true, (95501/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [64, 30, 80, 82, 91, 32, 31], ⟨237, true, (46957/500000)⟩⟩]
def state35 : List Endpoint := [⟨237, true, (46957/500000)⟩, ⟨67, true, (95501/1000000)⟩, ⟨17, true, (34017/125000)⟩, ⟨236, true, (46679/500000)⟩, ⟨246, false, (503331/1000000)⟩, ⟨156, true, (147919/500000)⟩, ⟨678, true, (42841/200000)⟩, ⟨567, true, (3821/40000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨237, true, (46957/500000)⟩, ⟨67, true, (95501/1000000)⟩, ⟨17, true, (34017/125000)⟩, ⟨236, true, (46679/500000)⟩, ⟨246, false, (503331/1000000)⟩, ⟨156, true, (147919/500000)⟩, ⟨678, true, (42841/200000)⟩, ⟨567, true, (3821/40000)⟩, ⟨367, true, (42909/250000)⟩, ⟨356, true, (240573/1000000)⟩, ⟨346, true, (234353/1000000)⟩, ⟨134, false, (357227/500000)⟩, ⟨128, true, (93251/500000)⟩, ⟨145, true, (142773/500000)⟩, ⟨18, true, (809/2500)⟩, ⟨48, true, (403657/1000000)⟩, ⟨45, true, (156419/500000)⟩, ⟨13, true, (3749/12500)⟩, ⟨25, true, (22689/62500)⟩, ⟨56, true, (108481/1000000)⟩, ⟨467, true, (52213/500000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨28, true, (93109/1000000)⟩, ⟨247, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨59, true, (123/1000)⟩, ⟨57, false, (421947/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨145, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 29, 46, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [29, 7, 20, 50, 13, 5], ⟨157, true, (99561/1000000)⟩⟩, ⟨.polynomial 33, [64, 63, 11], ⟨34, true, (420353/1000000)⟩⟩, ⟨.polynomial 56, [65, 21, 11], ⟨35, true, (221027/500000)⟩⟩, ⟨.polynomial 34, [66, 4, 11], ⟨37, true, (360137/1000000)⟩⟩, ⟨.polynomial 36, [5, 64, 10], ⟨78, true, (201353/500000)⟩⟩, ⟨.polynomial 1, [55, 53, 4], ⟨145, true, (285561/1000000)⟩⟩, ⟨.polynomial 38, [27, 37, 71, 22, 49], ⟨14, true, (53827/200000)⟩⟩, ⟨.polynomial 57, [73, 29, 25, 65, 48], ⟨235, true, (47887/500000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (47887/500000)⟩, ⟨14, true, (53827/200000)⟩, ⟨145, true, (285561/1000000)⟩, ⟨78, true, (201353/500000)⟩, ⟨37, true, (360137/1000000)⟩, ⟨35, true, (221027/500000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨157, true, (99561/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 4, [67, 63, 11, 65, 12], ⟨123, true, (2997/31250)⟩⟩, ⟨.polynomial 39, [3, 16, 59, 14, 38], ⟨157, true, (99563/1000000)⟩⟩, ⟨.polynomial 58, [27, 58, 12, 63, 47], ⟨137, true, (19043/100000)⟩⟩, ⟨.polynomial 40, [65, 72, 5, 74, 62, 73, 22], ⟨56, true, (54247/500000)⟩⟩, ⟨.polynomial 61, [3, 13, 67, 8, 15, 14, 42], ⟨136, true, (113999/1000000)⟩⟩, ⟨.polynomial 11, [75, 25, 73, 70, 28, 68, 55], ⟨468, true, (217707/1000000)⟩⟩, ⟨.polynomial 14, [11, 69, 65, 78, 45, 17, 53], ⟨256, true, (161561/1000000)⟩⟩, ⟨.polynomial 59, [46, 62, 29, 65, 41, 63, 47], ⟨47, true, (121617/1000000)⟩⟩]
def state37 : List Endpoint := [⟨47, true, (121617/1000000)⟩, ⟨256, true, (161561/1000000)⟩, ⟨468, true, (217707/1000000)⟩, ⟨136, true, (113999/1000000)⟩, ⟨56, true, (54247/500000)⟩, ⟨137, true, (19043/100000)⟩, ⟨157, true, (99563/1000000)⟩, ⟨123, true, (2997/31250)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 43, [37, 6, 9, 72, 81, 66, 50], ⟨57, true, (98231/1000000)⟩⟩, ⟨.polynomial 45, [39, 78, 43, 72, 40, 22, 60], ⟨168, true, (137601/1000000)⟩⟩, ⟨.polynomial 46, [67, 20, 44, 66, 33, 8, 56], ⟨178, true, (161641/1000000)⟩⟩, ⟨.polynomial 17, [83, 7, 4], ⟨25, true, (72611/200000)⟩⟩, ⟨.polynomial 47, [83, 8, 29], ⟨35, true, (442067/1000000)⟩⟩, ⟨.polynomial 48, [84, 82, 8], ⟨13, true, (299999/1000000)⟩⟩, ⟨.polynomial 49, [6, 5, 72], ⟨45, true, (19553/62500)⟩⟩, ⟨.polynomial 20, [85, 83, 9], ⟨48, true, (403707/1000000)⟩⟩]
def state38 : List Endpoint := [⟨48, true, (403707/1000000)⟩, ⟨45, true, (19553/62500)⟩, ⟨13, true, (299999/1000000)⟩, ⟨35, true, (442067/1000000)⟩, ⟨25, true, (72611/200000)⟩, ⟨178, true, (161641/1000000)⟩, ⟨168, true, (137601/1000000)⟩, ⟨57, true, (98231/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 51, [85, 84, 6], ⟨18, true, (323601/1000000)⟩⟩, ⟨.polynomial 52, [75, 73, 15], ⟨145, true, (285563/1000000)⟩⟩, ⟨.polynomial 55, [2, 70], ⟨248, true, (131411/1000000)⟩⟩, ⟨.polynomial 24, [2, 69], ⟨128, true, (186503/1000000)⟩⟩, ⟨.polynomial 25, [23, 58], ⟨278, true, (33539/200000)⟩⟩, ⟨.polynomial 28, [3], ⟨134, false, (714437/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [72, 85, 91, 94, 28, 89, 83], ⟨346, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [73, 86, 92, 95, 10, 23, 82], ⟨356, true, (240601/1000000)⟩⟩]
def state39 : List Endpoint := [⟨356, true, (240601/1000000)⟩, ⟨346, true, (117179/500000)⟩, ⟨134, false, (714437/1000000)⟩, ⟨278, true, (33539/200000)⟩, ⟨128, true, (186503/1000000)⟩, ⟨248, true, (131411/1000000)⟩, ⟨145, true, (285563/1000000)⟩, ⟨18, true, (323601/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [74, 87, 93, 96, 28, 32, 21], ⟨367, true, (687/4000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [75, 88, 94, 97, 16, 89, 23], ⟨567, true, (9553/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [76, 89, 95, 98, 29, 5, 15], ⟨678, true, (214667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 4, 97, 98, 66, 86, 9], ⟨156, true, (295839/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [72, 22, 96, 98, 80, 9], ⟨246, false, (503329/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [72, 87, 93, 61, 102, 30, 68], ⟨17, true, (136073/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [71, 28, 86, 88, 100, 26, 99], ⟨67, true, (95503/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [72, 29, 87, 89, 98, 31, 30], ⟨237, true, (93917/1000000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (93917/1000000)⟩, ⟨67, true, (95503/1000000)⟩, ⟨17, true, (136073/500000)⟩, ⟨246, false, (503329/1000000)⟩, ⟨156, true, (295839/1000000)⟩, ⟨678, true, (214667/1000000)⟩, ⟨567, true, (9553/100000)⟩, ⟨367, true, (687/4000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨237, true, (93917/1000000)⟩, ⟨67, true, (95503/1000000)⟩, ⟨17, true, (136073/500000)⟩, ⟨246, false, (503329/1000000)⟩, ⟨156, true, (295839/1000000)⟩, ⟨678, true, (214667/1000000)⟩, ⟨567, true, (9553/100000)⟩, ⟨367, true, (687/4000)⟩, ⟨356, true, (240601/1000000)⟩, ⟨346, true, (117179/500000)⟩, ⟨134, false, (714437/1000000)⟩, ⟨128, true, (186503/1000000)⟩, ⟨145, true, (285563/1000000)⟩, ⟨48, true, (403707/1000000)⟩, ⟨45, true, (19553/62500)⟩, ⟨13, true, (299999/1000000)⟩, ⟨25, true, (72611/200000)⟩, ⟨56, true, (54247/500000)⟩, ⟨236, true, (46679/500000)⟩, ⟨467, true, (52213/500000)⟩, ⟨24, true, (352767/1000000)⟩, ⟨258, true, (229729/1000000)⟩, ⟨247, true, (23527/200000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨59, true, (123/1000)⟩, ⟨57, false, (421947/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 17, 18, 20, 28, 43, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [27, 6, 19, 45, 12, 4], ⟨157, true, (49783/500000)⟩⟩, ⟨.polynomial 33, [59, 58, 10], ⟨34, true, (210179/500000)⟩⟩, ⟨.polynomial 56, [60, 19, 10], ⟨35, true, (88419/200000)⟩⟩, ⟨.polynomial 34, [61, 4, 10], ⟨37, true, (360253/1000000)⟩⟩, ⟨.polynomial 36, [5, 59, 9], ⟨78, true, (40317/100000)⟩⟩, ⟨.polynomial 1, [50, 48, 4], ⟨145, true, (142783/500000)⟩⟩, ⟨.polynomial 38, [26, 35, 66, 20, 45], ⟨14, true, (269139/1000000)⟩⟩, ⟨.polynomial 57, [68, 28, 23, 60, 44], ⟨235, true, (95779/1000000)⟩⟩]
def state41 : List Endpoint := [⟨235, true, (95779/1000000)⟩, ⟨14, true, (269139/1000000)⟩, ⟨145, true, (142783/500000)⟩, ⟨78, true, (40317/100000)⟩, ⟨37, true, (360253/1000000)⟩, ⟨35, true, (88419/200000)⟩, ⟨34, true, (210179/500000)⟩, ⟨157, true, (49783/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 4, [62, 58, 26, 60, 11], ⟨123, true, (19181/200000)⟩⟩, ⟨.polynomial 62, [25, 50, 34, 60, 35], ⟨259, true, (107129/1000000)⟩⟩, ⟨.polynomial 39, [4, 16, 55, 14, 37], ⟨157, true, (99567/1000000)⟩⟩, ⟨.polynomial 58, [26, 54, 13, 59, 44], ⟨137, true, (95223/500000)⟩⟩, ⟨.polynomial 40, [61, 68, 6, 70, 58, 69, 22], ⟨56, true, (108497/1000000)⟩⟩, ⟨.polynomial 61, [4, 14, 63, 9, 31, 15, 41], ⟨136, true, (114019/1000000)⟩⟩, ⟨.polynomial 11, [71, 25, 69, 66, 27, 64, 52], ⟨468, true, (108859/500000)⟩⟩, ⟨.polynomial 14, [12, 65, 61, 74, 44, 33, 50], ⟨256, true, (161567/1000000)⟩⟩]
def state42 : List Endpoint := [⟨256, true, (161567/1000000)⟩, ⟨468, true, (108859/500000)⟩, ⟨136, true, (114019/1000000)⟩, ⟨56, true, (108497/1000000)⟩, ⟨137, true, (95223/500000)⟩, ⟨157, true, (99567/1000000)⟩, ⟨259, true, (107129/1000000)⟩, ⟨123, true, (19181/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 43, [36, 5, 9, 67, 76, 61, 47], ⟨57, true, (98233/1000000)⟩⟩, ⟨.polynomial 46, [61, 19, 41, 60, 30, 6, 51], ⟨178, true, (40413/250000)⟩⟩, ⟨.polynomial 17, [77, 5, 2], ⟨25, true, (45383/125000)⟩⟩, ⟨.polynomial 48, [77, 75, 5], ⟨13, true, (300019/1000000)⟩⟩, ⟨.polynomial 20, [77, 75, 5], ⟨48, true, (201859/500000)⟩⟩, ⟨.polynomial 52, [66, 64, 10], ⟨145, true, (285567/1000000)⟩⟩, ⟨.polynomial 25, [17, 50], ⟨278, true, (10493/62500)⟩⟩, ⟨.polynomial 28, [1], ⟨134, false, (714433/1000000)⟩⟩]
def state43 : List Endpoint := [⟨134, false, (714433/1000000)⟩, ⟨278, true, (10493/62500)⟩, ⟨145, true, (285567/1000000)⟩, ⟨48, true, (201859/500000)⟩, ⟨13, true, (300019/1000000)⟩, ⟨25, true, (45383/125000)⟩, ⟨178, true, (40413/250000)⟩, ⟨57, true, (98233/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [62, 74, 80, 83, 22, 78, 72], ⟨346, true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [63, 75, 81, 84, 21, 25, 13], ⟨367, true, (8589/50000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [64, 76, 82, 85, 9, 77, 15], ⟨567, true, (23883/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,9, false⟩, [65, 77, 83, 86, 52, 17, 69], ⟨569, true, (102469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [66, 78, 84, 87, 23, 5, 10], ⟨678, true, (107407/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [65, 4, 86, 87, 58, 75, 7], ⟨156, true, (1849/6250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [62, 75, 81, 52, 90, 23, 59], ⟨17, true, (272149/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [61, 20, 74, 76, 51, 12, 91], ⟨27, true, (305343/1000000)⟩⟩]
def state44 : List Endpoint := [⟨27, true, (305343/1000000)⟩, ⟨17, true, (272149/1000000)⟩, ⟨156, true, (1849/6250)⟩, ⟨678, true, (107407/500000)⟩, ⟨569, true, (102469/1000000)⟩, ⟨567, true, (23883/250000)⟩, ⟨367, true, (8589/50000)⟩, ⟨346, true, (234359/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨27, true, (305343/1000000)⟩, ⟨17, true, (272149/1000000)⟩, ⟨156, true, (1849/6250)⟩, ⟨678, true, (107407/500000)⟩, ⟨569, true, (102469/1000000)⟩, ⟨567, true, (23883/250000)⟩, ⟨367, true, (8589/50000)⟩, ⟨134, false, (714433/1000000)⟩, ⟨145, true, (285567/1000000)⟩, ⟨48, true, (201859/500000)⟩, ⟨13, true, (300019/1000000)⟩, ⟨157, true, (99567/1000000)⟩, ⟨123, true, (19181/200000)⟩, ⟨235, true, (95779/1000000)⟩, ⟨67, true, (95503/1000000)⟩, ⟨128, true, (186503/1000000)⟩, ⟨236, true, (46679/500000)⟩, ⟨467, true, (52213/500000)⟩, ⟨149, true, (1/5)⟩, ⟨58, true, (99/200)⟩, ⟨456, false, (550313/1000000)⟩, ⟨27, false, (597/1000)⟩, ⟨145, false, (31657/55000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 21, 23, 24, 33, 43, 50, 51, 55, 56, 59, 60, 62, 65, 66, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [22, 11, 28, 30, 39, 13, 12], ⟨237, true, (46959/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, false⟩, [21, 6, 18, 31, 9, 3], ⟨157, true, (6223/62500)⟩⟩, ⟨.polynomial 34, [45, 16, 8], ⟨37, true, (360283/1000000)⟩⟩, ⟨.polynomial 36, [17, 43, 6], ⟨78, true, (403317/1000000)⟩⟩, ⟨.polynomial 1, [34, 32, 2], ⟨145, true, (4462/15625)⟩⟩, ⟨.polynomial 58, [15, 33, 6, 38, 28], ⟨137, true, (3809/20000)⟩⟩, ⟨.polynomial 40, [40, 47, 1, 49, 37, 48, 13], ⟨56, true, (54249/500000)⟩⟩, ⟨.polynomial 11, [49, 22, 47, 44, 16, 42, 32], ⟨468, true, (5443/25000)⟩⟩]
def state45 : List Endpoint := [⟨468, true, (5443/25000)⟩, ⟨56, true, (54249/500000)⟩, ⟨137, true, (3809/20000)⟩, ⟨145, true, (4462/15625)⟩, ⟨78, true, (403317/1000000)⟩, ⟨37, true, (360283/1000000)⟩, ⟨157, true, (6223/62500)⟩, ⟨237, true, (46959/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 46, [37, 9, 27, 36, 17, 6, 32], ⟨178, true, (32331/200000)⟩⟩, ⟨.polynomial 20, [51, 49, 1], ⟨48, true, (10093/25000)⟩⟩, ⟨.polynomial 55, [0, 36], ⟨248, true, (16427/125000)⟩⟩, ⟨.polynomial 25, [7, 32], ⟨278, true, (3359/20000)⟩⟩, ⟨.polynomial 28, [7], ⟨134, false, (11163/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [38, 48, 54, 57, 10, 12, 7], ⟨367, true, (42947/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [39, 49, 55, 58, 10, 2, 5], ⟨678, true, (214861/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [37, 13, 43, 45, 57, 8, 56], ⟨67, true, (5969/62500)⟩⟩]
def state46 : List Endpoint := [⟨67, true, (5969/62500)⟩, ⟨678, true, (214861/1000000)⟩, ⟨367, true, (42947/250000)⟩, ⟨134, false, (11163/15625)⟩, ⟨278, true, (3359/20000)⟩, ⟨248, true, (16427/125000)⟩, ⟨48, true, (10093/25000)⟩, ⟨178, true, (32331/200000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨67, true, (5969/62500)⟩, ⟨678, true, (214861/1000000)⟩, ⟨367, true, (42947/250000)⟩, ⟨134, false, (11163/15625)⟩, ⟨248, true, (16427/125000)⟩, ⟨48, true, (10093/25000)⟩, ⟨178, true, (32331/200000)⟩, ⟨468, true, (5443/25000)⟩, ⟨27, true, (305343/1000000)⟩, ⟨17, true, (272149/1000000)⟩, ⟨156, true, (1849/6250)⟩, ⟨569, true, (102469/1000000)⟩, ⟨123, true, (19181/200000)⟩, ⟨236, true, (46679/500000)⟩, ⟨149, true, (1/5)⟩, ⟨27, false, (597/1000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 5, 6, 7, 8, 16, 17, 18, 20, 28, 32, 34, 37, 41, 43, 44, 48, 51, 52, 54, 56, 57, 58, 59, 60, 61] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 34, [26, 0, 2], ⟨37, true, (90073/250000)⟩⟩, ⟨.polynomial 36, [1, 24, 2], ⟨78, true, (80673/200000)⟩⟩, ⟨.polynomial 61, [14, 2, 22, 1, 15, 11, 17], ⟨136, true, (57013/500000)⟩⟩, ⟨.polynomial 25, [1, 18], ⟨278, true, (16797/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 7,8, true⟩, [20, 24, 28, 31, 2, 0, 10], ⟨678, true, (53719/250000)⟩⟩]
def state47 : List Endpoint := [⟨678, true, (53719/250000)⟩, ⟨278, true, (16797/100000)⟩, ⟨136, true, (57013/500000)⟩, ⟨78, true, (80673/200000)⟩, ⟨37, true, (90073/250000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-10093/25000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-16427/125000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((11163/15625),[])]
def factor6 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-46679/500000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-5443/25000),[])]
def factor10 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-102469/1000000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-57013/500000),[])]
def factor12 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-305343/1000000),[])]
def factor13 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-272149/1000000),[])]
def factor14 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-1849/6250),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-53719/250000),[])]
def factor16 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor29 : Polynomial := [(1,[6]), (-1,[1])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (10093/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((10093/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (16427/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((16427/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (11163/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((11163/15625):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (46679/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((46679/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (5443/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((5443/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (102469/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((102469/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (57013/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((57013/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (305343/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((305343/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (272149/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((272149/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (1849/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((1849/6250):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (53719/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((53719/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((46949/250000),(48971/125000)), ((370523/1000000),(31657/55000)), ((151977/250000),(169391/200000)), ((21089/40000),(795457/1000000)), ((454523/1000000),(169391/200000)), ((76029/125000),(17429/20000)), ((31/251),(322411/1000000)), ((223953/1000000),(214461/500000)), ((497489/1000000),(220/251)), ((630229/1000000),(220/251)), ((76409/100000),1), ((46949/250000),(18911/40000)), ((136033/1000000),(31657/55000)), ((38477/50000),1)]

def box0 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((567233/1000000),(220/251)), ((21089/40000),(220/251)), ((23343/55000),(220/251)), ((76029/125000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((32623/50000),1), ((45951/250000),(18911/40000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(48971/125000)⟩, ⟨0,1,true,(370523/1000000)⟩, ⟨0,5,true,(76029/125000)⟩, ⟨1,3,true,(21089/40000)⟩, ⟨1,11,false,(18911/40000)⟩, ⟨2,2,true,(567233/1000000)⟩, ⟨2,11,true,(45951/250000)⟩, ⟨3,10,true,(32623/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((567233/1000000),(865741/1000000)), ((21089/40000),(795457/1000000)), ((23343/55000),(220/251)), ((76029/125000),(220/251)), ((31/251),(337651/500000)), ((94259/500000),(863917/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((76409/100000),1), ((45951/250000),(18911/40000)), ((31/251),(31657/55000)), ((38477/50000),1)]
def cutGroup1 : List Cut := [⟨4,2,false,(865741/1000000)⟩, ⟨4,10,true,(76409/100000)⟩, ⟨5,3,false,(795457/1000000)⟩, ⟨6,13,true,(152321/200000)⟩, ⟨7,13,true,(38477/50000)⟩, ⟨8,7,true,(94259/500000)⟩, ⟨9,6,false,(337651/500000)⟩, ⟨10,7,false,(863917/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(48971/125000)), ((370523/1000000),(31657/55000)), ((567233/1000000),(865741/1000000)), ((21089/40000),(795457/1000000)), ((23343/55000),(220/251)), ((76029/125000),(220/251)), ((31/251),(549443/1000000)), ((223953/1000000),(616389/1000000)), ((14457/40000),(220/251)), ((630229/1000000),(220/251)), ((76409/100000),1), ((45951/250000),(18911/40000)), ((31/251),(31657/55000)), ((38477/50000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(549443/1000000)⟩, ⟨11,7,false,(123949/200000)⟩, ⟨12,9,true,(18069/62500)⟩, ⟨13,8,true,(14457/40000)⟩, ⟨14,7,false,(616389/1000000)⟩, ⟨15,9,true,(214811/500000)⟩, ⟨16,9,true,(630229/1000000)⟩, ⟨17,7,true,(223953/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((46949/250000),(48971/125000)), ((370523/1000000),(31657/55000)), ((151977/250000),(865741/1000000)), ((21089/40000),(795457/1000000)), ((23343/55000),(865741/1000000)), ((76029/125000),(220/251)), ((31/251),(322411/1000000)), ((223953/1000000),(214461/500000)), ((497489/1000000),(220/251)), ((630229/1000000),(220/251)), ((76409/100000),1), ((46949/250000),(18911/40000)), ((31/251),(31657/55000)), ((38477/50000),1)]
def cutGroup3 : List Cut := [⟨18,6,false,(322411/1000000)⟩, ⟨18,7,false,(131711/250000)⟩, ⟨19,7,false,(214461/500000)⟩, ⟨20,8,true,(497489/1000000)⟩, ⟨21,4,false,(865741/1000000)⟩, ⟨22,0,true,(46949/250000)⟩, ⟨22,2,true,(151977/250000)⟩, ⟨23,11,true,(46949/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨24,2,false,(169391/200000)⟩, ⟨25,4,false,(169391/200000)⟩, ⟨26,5,false,(17429/20000)⟩, ⟨27,12,true,(136033/1000000)⟩, ⟨28,4,true,(454523/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor29.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor29 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBFP hBHP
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  exact coordinate_false p hs hstate47

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpp
