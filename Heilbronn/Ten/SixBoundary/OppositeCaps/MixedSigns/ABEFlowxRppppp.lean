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

/-! The scalar contradiction of the AB/EF route rppppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppppp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (7,8,5) true, Bracket.fact (4,6,1) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 2, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (6,5,2) false) :: (Bracket.fact (7,8,2) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb21 := (Bracket.fact (0,8,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb22 := (Bracket.fact (9,2,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,5,8) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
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
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,3,5,1⟩
def clause : Clause := [[(-1,[23, 125]), (1,[25, 123]), (-1,[12, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,6⟩
def clause : Clause := [[(-1,[24, 126]), (1,[12, 246]), (-1,[26, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,0,5,1,7⟩
def clause : Clause := [[(1,[25, 127]), (-1,[12, 257]), (-1,[27, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,0,5,1,8⟩
def clause : Clause := [[(1,[25, 128]), (-1,[12, 258]), (-1,[28, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,6⟩
def clause : Clause := [[(1,[35, 156]), (-1,[15, 356]), (-1,[56, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (-1,[156, 23]), (-1,[126, 35]), (1,[256, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 5 6 8
def clause : Clause := [[(-1,[256, 38]), (-1,[568, 23]), (1,[268, 35]), (-1,[258, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 1 0 3 6 7
def clause : Clause := [[(-1,[36, 127]), (1,[367, 12]), (-1,[67, 123]), (-1,[37, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 1 0 3 6 8
def clause : Clause := [[(-1,[36, 128]), (1,[368, 12]), (-1,[68, 123]), (-1,[38, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 6 0 3 5 1
def clause : Clause := [[(-1,[35, 126]), (-1,[135, 26]), (-1,[15, 236]), (1,[13, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 0 3 5 1
def clause : Clause := [[(1,[35, 127]), (-1,[135, 27]), (-1,[15, 237]), (-1,[13, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 8 0 3 5 1
def clause : Clause := [[(1,[35, 128]), (-1,[135, 28]), (-1,[15, 238]), (-1,[13, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(-1,[27, 358]), (1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 5 1 0 3 6 8
def clause : Clause := [[(-1,[36, 158]), (-1,[368, 15]), (-1,[68, 135]), (1,[38, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 1 6 0 2 3 5
def clause : Clause := [[(-1,[23, 156]), (-1,[235, 16]), (-1,[35, 126]), (1,[25, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(-1,[26]), (-1,[68]), (1,[28]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.supportPent (0,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C32

namespace C33
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := [((249/1000),[]), (-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := earSupportTerms (3,5,1,6,2) true (1585081/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨0,2,5,1,6⟩
def clause : Clause := [[(1,[25, 16]), (-1,[12, 56]), (-1,[26, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨5,0,2,3,1⟩
def clause : Clause := [[(-1,[25, 135]), (1,[35, 125]), (-1,[15, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(-1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(-1,[235]), (-1,[256]), (1,[236]), (1,[356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,0,1,6,7⟩
def clause : Clause := [[(1,[12, 267]), (-1,[26, 127]), (-1,[27, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (2,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.supportPent (5,4,8,3,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 4 7 0 2 1 8
def clause : Clause := [[(-1,[12, 478]), (-1,[128, 47]), (1,[18, 247]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.supportPent (0,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C80

namespace C81
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,5,1,9)
def clause : Clause := [[(-1,[15]), (1,[19]), (1,[59]), (-1,[159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C34.terms (by simpa [C34.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C35.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 0) (by decide) hO
      change sarea (W 0) (W 2) (W 3) < 249/1000 at hcap
      norm_num [C35.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C36.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C36.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C37.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 3 5 1 6 2 true (651/1000) (38/125) (38/125) (1585081/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (3,5,1) true (651/1000) (23343/55000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,1,6) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,6,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,6,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 58, 47], ⟨368, false, (194791/500000)⟩⟩, ⟨.polynomial 1, [67, 54, 65, 60, 12], ⟨25, true, (153241/500000)⟩⟩, ⟨.polynomial 1, [68, 55, 66, 61, 18], ⟨13, true, (9161/31250)⟩⟩, ⟨.polynomial 2, [62, 52, 0, 54, 12], ⟨15, true, (109379/1000000)⟩⟩, ⟨.polynomial 3, [63, 51, 62, 56, 14], ⟨56, true, (157213/1000000)⟩⟩, ⟨.polynomial 4, [71, 45, 69, 50, 21], ⟨123, true, (9167/62500)⟩⟩, ⟨.polynomial 5, [71, 43, 69, 48, 21], ⟨246, true, (75469/500000)⟩⟩, ⟨.polynomial 6, [71, 46, 69, 47, 23], ⟨127, true, (8699/62500)⟩⟩]
def state0 : List Endpoint := [⟨127, true, (8699/62500)⟩, ⟨246, true, (75469/500000)⟩, ⟨123, true, (9167/62500)⟩, ⟨56, true, (157213/1000000)⟩, ⟨15, true, (109379/1000000)⟩, ⟨13, true, (9161/31250)⟩, ⟨25, true, (153241/500000)⟩, ⟨368, false, (194791/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [72, 46, 69, 48, 24], ⟨128, true, (26799/125000)⟩⟩, ⟨.polynomial 8, [68, 43, 65, 45, 22], ⟨358, true, (117951/1000000)⟩⟩, ⟨.polynomial 9, [8, 41, 69, 49, 14], ⟨57, true, (123567/1000000)⟩⟩, ⟨.polynomial 10, [7, 43, 6, 44, 23], ⟨156, true, (55471/500000)⟩⟩, ⟨.polynomial 11, [52, 70, 0, 78, 49, 71, 23], ⟨256, true, (18603/125000)⟩⟩, ⟨.polynomial 12, [0, 69, 31, 79, 51, 71, 25], ⟨268, true, (106579/1000000)⟩⟩, ⟨.polynomial 13, [59, 68, 45, 79, 53, 74, 22], ⟨237, true, (112813/1000000)⟩⟩, ⟨.polynomial 14, [75, 52, 70, 9, 73, 57, 30], ⟨346, true, (182411/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (182411/1000000)⟩, ⟨237, true, (112813/1000000)⟩, ⟨268, true, (106579/1000000)⟩, ⟨256, true, (18603/125000)⟩, ⟨156, true, (55471/500000)⟩, ⟨57, true, (123567/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨128, true, (26799/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [74, 8, 64, 10, 73, 53, 31], ⟨367, true, (60603/500000)⟩⟩, ⟨.polynomial 16, [75, 8, 64, 11, 73, 54, 32], ⟨368, true, (2146/15625)⟩⟩, ⟨.polynomial 17, [77, 55, 51, 81, 14, 62, 29], ⟨256, true, (17301/100000)⟩⟩, ⟨.polynomial 18, [52, 81, 15, 4, 16, 58, 31], ⟨127, true, (4507/25000)⟩⟩, ⟨.polynomial 19, [53, 81, 16, 63, 17, 58, 32], ⟨128, true, (240017/1000000)⟩⟩, ⟨.polynomial 20, [83, 11, 67, 66, 82, 52, 33], ⟨278, true, (96751/1000000)⟩⟩, ⟨.polynomial 21, [80, 42, 4, 18, 69, 55, 32], ⟨156, true, (61303/500000)⟩⟩, ⟨.polynomial 22, [89, 0, 68, 73, 82, 60, 39], ⟨136, true, (36917/250000)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (36917/250000)⟩, ⟨156, true, (61303/500000)⟩, ⟨278, true, (96751/1000000)⟩, ⟨128, true, (240017/1000000)⟩, ⟨127, true, (4507/25000)⟩, ⟨256, true, (17301/100000)⟩, ⟨368, true, (2146/15625)⟩, ⟨367, true, (60603/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [87, 79, 17], ⟨24, true, (168469/500000)⟩⟩, ⟨.polynomial 24, [88, 72, 11], ⟨28, true, (292579/1000000)⟩⟩, ⟨.polynomial 25, [84, 81, 10], ⟨34, true, (368411/1000000)⟩⟩, ⟨.polynomial 26, [85, 77, 3], ⟨13, true, (83417/250000)⟩⟩, ⟨.polynomial 27, [86, 76, 11], ⟨37, true, (153603/500000)⟩⟩, ⟨.polynomial 28, [87, 76, 11], ⟨38, true, (20209/62500)⟩⟩, ⟨.polynomial 29, [19, 76, 47], ⟨58, true, (309567/1000000)⟩⟩, ⟨.polynomial 30, [16, 70, 62], ⟨235, true, (298813/1000000)⟩⟩]
def state3 : List Endpoint := [⟨235, true, (298813/1000000)⟩, ⟨58, true, (309567/1000000)⟩, ⟨38, true, (20209/62500)⟩, ⟨37, true, (153603/500000)⟩, ⟨13, true, (83417/250000)⟩, ⟨34, true, (368411/1000000)⟩, ⟨28, true, (292579/1000000)⟩, ⟨24, true, (168469/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [71, 10, 49], ⟨258, true, (282751/1000000)⟩⟩, ⟨.polynomial 32, [4, 43], ⟨78, true, (134359/1000000)⟩⟩, ⟨.polynomial 33, [2, 37], ⟨234, true, (97267/1000000)⟩⟩, ⟨.polynomial 34, [99], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 35, [], ⟨23, false, (249/1000)⟩⟩, ⟨.polynomial 36, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 37, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [55, 20, 34, 102, 103, 3], ⟨16, true, (101173/1000000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (101173/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨234, true, (97267/1000000)⟩, ⟨78, true, (134359/1000000)⟩, ⟨258, true, (282751/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (101173/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨234, true, (97267/1000000)⟩, ⟨78, true, (134359/1000000)⟩, ⟨258, true, (282751/1000000)⟩, ⟨235, true, (298813/1000000)⟩, ⟨58, true, (309567/1000000)⟩, ⟨38, true, (20209/62500)⟩, ⟨37, true, (153603/500000)⟩, ⟨13, true, (83417/250000)⟩, ⟨34, true, (368411/1000000)⟩, ⟨28, true, (292579/1000000)⟩, ⟨24, true, (168469/500000)⟩, ⟨136, true, (36917/250000)⟩, ⟨128, true, (240017/1000000)⟩, ⟨127, true, (4507/25000)⟩, ⟨256, true, (17301/100000)⟩, ⟨237, true, (112813/1000000)⟩, ⟨57, true, (123567/1000000)⟩, ⟨358, true, (117951/1000000)⟩, ⟨56, true, (157213/1000000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 25, 29, 30, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 87, 88, 94, 95, 98, 99, 103, 104, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [39, 60, 0, 72, 40, 4], ⟨56, false, (334013/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [40, 61, 1, 73, 16, 64], ⟨246, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,8, false⟩, [41, 62, 2, 74, 16, 19], ⟨268, true, (28571/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [42, 63, 3, 75, 16, 8, 61], ⟨346, true, (14103/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [43, 64, 4, 76, 75, 12, 60], ⟨356, true, (102641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [44, 65, 5, 77, 16, 25, 59], ⟨367, true, (143589/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [45, 66, 6, 78, 27, 67, 51], ⟨567, true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 2,3, true⟩, [45, 4, 73, 79, 10, 9], ⟨236, false, (3262/15625)⟩⟩]
def state5 : List Endpoint := [⟨236, false, (3262/15625)⟩, ⟨567, true, (99559/1000000)⟩, ⟨367, true, (143589/1000000)⟩, ⟨356, true, (102641/250000)⟩, ⟨346, true, (14103/62500)⟩, ⟨268, true, (28571/250000)⟩, ⟨246, true, (163371/1000000)⟩, ⟨56, false, (334013/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [44, 3, 31, 78, 18, 30], ⟨368, true, (81987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [43, 0, 75, 79, 80, 18], ⟨56, true, (162151/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 2,5, true⟩, [44, 1, 76, 80, 50, 18, 17], ⟨256, false, (18653/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [45, 2, 77, 81, 47, 33], ⟨356, false, (143549/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [46, 3, 78, 82, 16, 68, 56], ⟨156, true, (121873/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,8, false⟩, [47, 4, 79, 83, 44, 38], ⟨568, false, (343127/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [47, 67, 35, 82, 28, 76, 21], ⟨278, true, (72737/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [48, 68, 36, 83, 81, 63, 57], ⟨678, true, (118069/1000000)⟩⟩]
def state6 : List Endpoint := [⟨678, true, (118069/1000000)⟩, ⟨278, true, (72737/500000)⟩, ⟨568, false, (343127/500000)⟩, ⟨156, true, (121873/500000)⟩, ⟨356, false, (143549/250000)⟩, ⟨256, false, (18653/50000)⟩, ⟨56, true, (162151/1000000)⟩, ⟨368, true, (81987/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [47, 57, 22, 37, 90, 24, 80], ⟨237, true, (124549/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,1, true⟩, [46, 72, 78, 0, 90, 29, 21], ⟨17, true, (285751/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,1), 7, 2,6, true⟩, [44, 63, 72, 73, 83, 37, 78], ⟨267, true, (101489/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [7, 12, 13, 74, 90, 9], ⟨57, true, (73297/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 13, 14, 75, 76, 7], ⟨157, true, (113067/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 2,3, false⟩, [7, 5, 62, 14, 29, 86, 85], ⟨237, true, (128409/1000000)⟩⟩, ⟨.polynomial 38, [93, 56], ⟨58, true, (24029/62500)⟩⟩, ⟨.polynomial 39, [11, 15], ⟨235, false, (330647/500000)⟩⟩]
def state7 : List Endpoint := [⟨235, false, (330647/500000)⟩, ⟨58, true, (24029/62500)⟩, ⟨237, true, (128409/1000000)⟩, ⟨157, true, (113067/1000000)⟩, ⟨57, true, (73297/500000)⟩, ⟨267, true, (101489/1000000)⟩, ⟨17, true, (285751/1000000)⟩, ⟨237, true, (124549/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [96, 93, 22], ⟨24, true, (349371/1000000)⟩⟩, ⟨.polynomial 41, [97, 15, 44], ⟨25, true, (428161/1000000)⟩⟩, ⟨.polynomial 42, [98, 26, 86], ⟨12, true, (287173/1000000)⟩⟩, ⟨.polynomial 43, [99, 94, 8], ⟨27, true, (287489/1000000)⟩⟩, ⟨.polynomial 44, [100, 94, 25], ⟨28, true, (75071/250000)⟩⟩, ⟨.polynomial 45, [99, 98, 25], ⟨34, true, (6432/15625)⟩⟩, ⟨.polynomial 46, [100, 30, 46], ⟨13, true, (341841/1000000)⟩⟩, ⟨.polynomial 47, [101, 98, 25], ⟨37, true, (329589/1000000)⟩⟩]
def state8 : List Endpoint := [⟨37, true, (329589/1000000)⟩, ⟨13, true, (341841/1000000)⟩, ⟨34, true, (6432/15625)⟩, ⟨28, true, (75071/250000)⟩, ⟨27, true, (287489/1000000)⟩, ⟨12, true, (287173/1000000)⟩, ⟨25, true, (428161/1000000)⟩, ⟨24, true, (349371/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨37, true, (329589/1000000)⟩, ⟨13, true, (341841/1000000)⟩, ⟨34, true, (6432/15625)⟩, ⟨28, true, (75071/250000)⟩, ⟨27, true, (287489/1000000)⟩, ⟨12, true, (287173/1000000)⟩, ⟨25, true, (428161/1000000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨235, false, (330647/500000)⟩, ⟨58, true, (24029/62500)⟩, ⟨237, true, (128409/1000000)⟩, ⟨157, true, (113067/1000000)⟩, ⟨57, true, (73297/500000)⟩, ⟨17, true, (285751/1000000)⟩, ⟨678, true, (118069/1000000)⟩, ⟨278, true, (72737/500000)⟩, ⟨156, true, (121873/500000)⟩, ⟨356, false, (143549/250000)⟩, ⟨256, false, (18653/50000)⟩, ⟨56, true, (162151/1000000)⟩, ⟨368, true, (81987/500000)⟩, ⟨236, false, (3262/15625)⟩, ⟨567, true, (99559/1000000)⟩, ⟨356, true, (102641/250000)⟩, ⟨56, false, (334013/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨78, true, (134359/1000000)⟩, ⟨127, true, (4507/25000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 27, 31, 33, 35, 36, 38, 50, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [69, 65, 20], ⟨38, true, (174987/500000)⟩⟩, ⟨.polynomial 48, [68, 13, 54], ⟨45, true, (166297/500000)⟩⟩, ⟨.polynomial 49, [69, 15, 52], ⟨14, true, (471751/1000000)⟩⟩, ⟨.polynomial 50, [13, 64, 58], ⟨235, true, (314409/1000000)⟩⟩, ⟨.polynomial 51, [65, 19, 48], ⟨258, true, (165737/500000)⟩⟩, ⟨.polynomial 52, [27, 49, 19], ⟨568, true, (77657/250000)⟩⟩, ⟨.polynomial 53, [11, 25, 77, 33, 49], ⟨16, true, (10509/100000)⟩⟩, ⟨.polynomial 3, [77, 72, 76, 16, 45], ⟨56, true, (174253/1000000)⟩⟩]
def state9 : List Endpoint := [⟨56, true, (174253/1000000)⟩, ⟨16, true, (10509/100000)⟩, ⟨568, true, (77657/250000)⟩, ⟨258, true, (165737/500000)⟩, ⟨235, true, (314409/1000000)⟩, ⟨14, true, (471751/1000000)⟩, ⟨45, true, (166297/500000)⟩, ⟨38, true, (174987/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [80, 64, 9, 4, 48], ⟨123, true, (33531/200000)⟩⟩, ⟨.polynomial 8, [79, 66, 8, 68, 50], ⟨358, true, (25679/200000)⟩⟩, ⟨.polynomial 55, [12, 62, 8, 67, 42], ⟨48, true, (120251/1000000)⟩⟩, ⟨.polynomial 56, [17, 67, 38, 7, 51], ⟨125, true, (61481/200000)⟩⟩, ⟨.polynomial 9, [18, 67, 82, 73, 20], ⟨57, true, (157813/1000000)⟩⟩, ⟨.polynomial 57, [82, 7, 78, 36, 37], ⟨368, true, (200803/1000000)⟩⟩, ⟨.polynomial 11, [2, 83, 30, 86, 74, 84, 53], ⟨256, true, (35091/200000)⟩⟩, ⟨.polynomial 12, [0, 14, 9, 87, 10, 84, 55], ⟨268, true, (138187/1000000)⟩⟩]
def state10 : List Endpoint := [⟨268, true, (138187/1000000)⟩, ⟨256, true, (35091/200000)⟩, ⟨368, true, (200803/1000000)⟩, ⟨57, true, (157813/1000000)⟩, ⟨125, true, (61481/200000)⟩, ⟨48, true, (120251/1000000)⟩, ⟨358, true, (25679/200000)⟩, ⟨123, true, (33531/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 13, [12, 83, 71, 23, 77, 18, 53], ⟨237, true, (36237/250000)⟩⟩, ⟨.polynomial 15, [86, 46, 83, 8, 17, 77, 59], ⟨367, true, (72691/500000)⟩⟩, ⟨.polynomial 58, [20, 78, 76, 89, 15, 82, 57], ⟨246, true, (92143/500000)⟩⟩, ⟨.polynomial 17, [89, 79, 75, 90, 46, 83, 37], ⟨13, true, (348361/1000000)⟩⟩, ⟨.polynomial 17, [90, 80, 76, 91, 47, 84, 59], ⟨256, true, (12307/62500)⟩⟩, ⟨.polynomial 18, [77, 25, 48, 4, 1, 82, 61], ⟨127, true, (22231/100000)⟩⟩, ⟨.polynomial 59, [28, 70, 17, 89, 25, 75, 57], ⟨247, true, (56231/500000)⟩⟩, ⟨.polynomial 60, [93, 71, 13, 90, 22, 76, 58], ⟨347, true, (124393/1000000)⟩⟩]
def state11 : List Endpoint := [⟨347, true, (124393/1000000)⟩, ⟨247, true, (56231/500000)⟩, ⟨127, true, (22231/100000)⟩, ⟨256, true, (12307/62500)⟩, ⟨13, true, (348361/1000000)⟩, ⟨246, true, (92143/500000)⟩, ⟨367, true, (72691/500000)⟩, ⟨237, true, (36237/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [96, 40, 20, 17, 94, 84, 67], ⟨136, true, (174277/1000000)⟩⟩, ⟨.polynomial 23, [96, 93, 6], ⟨24, true, (185143/500000)⟩⟩, ⟨.polynomial 61, [97, 18, 5], ⟨25, true, (92833/200000)⟩⟩, ⟨.polynomial 62, [98, 20, 87], ⟨12, true, (29109/100000)⟩⟩, ⟨.polynomial 24, [99, 93, 12], ⟨28, true, (324187/1000000)⟩⟩, ⟨.polynomial 27, [98, 95, 11], ⟨37, true, (165691/500000)⟩⟩, ⟨.polynomial 28, [99, 95, 16], ⟨38, true, (386803/1000000)⟩⟩, ⟨.polynomial 29, [18, 59, 75], ⟨58, true, (96293/250000)⟩⟩]
def state12 : List Endpoint := [⟨58, true, (96293/250000)⟩, ⟨38, true, (386803/1000000)⟩, ⟨37, true, (165691/500000)⟩, ⟨28, true, (324187/1000000)⟩, ⟨12, true, (29109/100000)⟩, ⟨25, true, (92833/200000)⟩, ⟨24, true, (185143/500000)⟩, ⟨136, true, (174277/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨58, true, (96293/250000)⟩, ⟨38, true, (386803/1000000)⟩, ⟨37, true, (165691/500000)⟩, ⟨28, true, (324187/1000000)⟩, ⟨12, true, (29109/100000)⟩, ⟨25, true, (92833/200000)⟩, ⟨24, true, (185143/500000)⟩, ⟨136, true, (174277/1000000)⟩, ⟨347, true, (124393/1000000)⟩, ⟨247, true, (56231/500000)⟩, ⟨127, true, (22231/100000)⟩, ⟨256, true, (12307/62500)⟩, ⟨237, true, (36237/250000)⟩, ⟨57, true, (157813/1000000)⟩, ⟨48, true, (120251/1000000)⟩, ⟨358, true, (25679/200000)⟩, ⟨56, true, (174253/1000000)⟩, ⟨568, true, (77657/250000)⟩, ⟨258, true, (165737/500000)⟩, ⟨14, true, (471751/1000000)⟩, ⟨34, true, (6432/15625)⟩, ⟨27, true, (287489/1000000)⟩, ⟨157, true, (113067/1000000)⟩, ⟨356, false, (143549/250000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 19, 21, 22, 24, 26, 27, 29, 34, 36, 43, 49, 53, 57, 58, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [24, 11, 23], ⟨235, false, (146513/250000)⟩⟩, ⟨.polynomial 30, [13, 56, 51], ⟨235, true, (82737/250000)⟩⟩, ⟨.polynomial 64, [11, 57, 50], ⟨245, true, (149231/500000)⟩⟩, ⟨.polynomial 32, [5, 37], ⟨78, true, (36233/250000)⟩⟩, ⟨.polynomial 33, [2, 33], ⟨234, true, (107727/1000000)⟩⟩, ⟨.polynomial 65, [2, 4], ⟨345, true, (3187/25000)⟩⟩, ⟨.polynomial 34, [10], ⟨15, true, (29109/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [46, 18, 23, 72, 11, 0], ⟨16, true, (22549/200000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (22549/200000)⟩, ⟨15, true, (29109/100000)⟩, ⟨345, true, (3187/25000)⟩, ⟨234, true, (107727/1000000)⟩, ⟨78, true, (36233/250000)⟩, ⟨245, true, (149231/500000)⟩, ⟨235, true, (82737/250000)⟩, ⟨235, false, (146513/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [46, 62, 0, 73, 47, 1], ⟨56, false, (331419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [47, 63, 1, 74, 30, 19], ⟨267, true, (6837/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [48, 64, 2, 75, 30, 5, 63], ⟨346, true, (240897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [49, 65, 3, 76, 75, 9, 62], ⟨356, true, (107227/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [50, 66, 4, 77, 14, 24, 61], ⟨367, true, (31533/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [51, 67, 5, 78, 26, 68, 35], ⟨567, true, (111213/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [50, 2, 30, 77, 15, 29], ⟨368, true, (202903/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 3, 31, 78, 29, 67, 62], ⟨468, true, (21267/200000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (21267/200000)⟩, ⟨368, true, (202903/1000000)⟩, ⟨567, true, (111213/1000000)⟩, ⟨367, true, (31533/200000)⟩, ⟨356, true, (107227/250000)⟩, ⟨346, true, (240897/1000000)⟩, ⟨267, true, (6837/62500)⟩, ⟨56, false, (331419/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [52, 66, 29, 18, 30, 68, 63], ⟨478, true, (95891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [51, 2, 76, 80, 81, 17], ⟨56, true, (174367/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [52, 3, 77, 81, 54, 33], ⟨356, false, (572509/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [53, 4, 78, 82, 80, 27, 2], ⟨467, true, (98539/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [54, 5, 79, 83, 13, 71, 62], ⟨156, true, (127593/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [54, 69, 34, 82, 24, 77, 39], ⟨278, true, (78151/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [55, 70, 35, 83, 81, 6, 39], ⟨678, true, (62691/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [22, 73, 78, 35, 49, 62], ⟨27, false, (510523/1000000)⟩⟩]
def state15 : List Endpoint := [⟨27, false, (510523/1000000)⟩, ⟨678, true, (62691/500000)⟩, ⟨278, true, (78151/500000)⟩, ⟨156, true, (127593/500000)⟩, ⟨467, true, (98539/1000000)⟩, ⟨356, false, (572509/1000000)⟩, ⟨56, true, (174367/1000000)⟩, ⟨478, true, (95891/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [23, 74, 79, 36, 29, 88], ⟨57, true, (45947/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [54, 73, 80, 34, 29, 44, 18], ⟨17, true, (315439/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 12, 13, 76, 77, 5], ⟨157, true, (61949/500000)⟩⟩, ⟨.polynomial 41, [92, 9, 38], ⟨25, true, (464279/1000000)⟩⟩, ⟨.polynomial 42, [93, 20, 82], ⟨12, true, (59749/200000)⟩⟩, ⟨.polynomial 43, [94, 89, 19], ⟨27, true, (9231/31250)⟩⟩, ⟨.polynomial 45, [93, 92, 19], ⟨34, true, (426897/1000000)⟩⟩, ⟨.polynomial 66, [94, 13, 19], ⟨35, true, (27851/40000)⟩⟩]
def state16 : List Endpoint := [⟨35, true, (27851/40000)⟩, ⟨34, true, (426897/1000000)⟩, ⟨27, true, (9231/31250)⟩, ⟨12, true, (59749/200000)⟩, ⟨25, true, (464279/1000000)⟩, ⟨157, true, (61949/500000)⟩, ⟨17, true, (315439/1000000)⟩, ⟨57, true, (45947/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [95, 24, 39], ⟨13, true, (190011/500000)⟩⟩, ⟨.polynomial 47, [96, 93, 20], ⟨37, true, (68733/200000)⟩⟩, ⟨.polynomial 0, [97, 93, 19], ⟨38, true, (388903/1000000)⟩⟩, ⟨.polynomial 49, [96, 9, 80], ⟨14, true, (501439/1000000)⟩⟩, ⟨.polynomial 67, [11, 32, 76], ⟨58, true, (10543/25000)⟩⟩, ⟨.polynomial 51, [92, 15, 77], ⟨258, true, (171151/500000)⟩⟩, ⟨.polynomial 68, [86, 18, 24], ⟨456, true, (9461/31250)⟩⟩, ⟨.polynomial 52, [25, 79, 16], ⟨568, true, (65919/200000)⟩⟩]
def state17 : List Endpoint := [⟨568, true, (65919/200000)⟩, ⟨456, true, (9461/31250)⟩, ⟨258, true, (171151/500000)⟩, ⟨58, true, (10543/25000)⟩, ⟨14, true, (501439/1000000)⟩, ⟨38, true, (388903/1000000)⟩, ⟨37, true, (68733/200000)⟩, ⟨13, true, (190011/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨568, true, (65919/200000)⟩, ⟨456, true, (9461/31250)⟩, ⟨258, true, (171151/500000)⟩, ⟨58, true, (10543/25000)⟩, ⟨14, true, (501439/1000000)⟩, ⟨38, true, (388903/1000000)⟩, ⟨37, true, (68733/200000)⟩, ⟨13, true, (190011/500000)⟩, ⟨35, true, (27851/40000)⟩, ⟨34, true, (426897/1000000)⟩, ⟨27, true, (9231/31250)⟩, ⟨12, true, (59749/200000)⟩, ⟨25, true, (464279/1000000)⟩, ⟨157, true, (61949/500000)⟩, ⟨27, false, (510523/1000000)⟩, ⟨156, true, (127593/500000)⟩, ⟨356, false, (572509/1000000)⟩, ⟨56, true, (174367/1000000)⟩, ⟨478, true, (95891/1000000)⟩, ⟨356, true, (107227/250000)⟩, ⟨56, false, (331419/1000000)⟩, ⟨15, true, (29109/100000)⟩, ⟨345, true, (3187/25000)⟩, ⟨78, true, (36233/250000)⟩, ⟨235, true, (82737/250000)⟩, ⟨235, false, (146513/250000)⟩, ⟨28, true, (324187/1000000)⟩, ⟨24, true, (185143/500000)⟩, ⟨127, true, (22231/100000)⟩, ⟨256, true, (12307/62500)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 19, 21, 22, 23, 28, 31, 33, 34, 36, 38, 39, 43, 46, 50, 51, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 53, [11, 17, 70, 21, 45], ⟨16, true, (14341/125000)⟩⟩, ⟨.polynomial 69, [71, 29, 11, 61, 45], ⟨267, true, (6943/62500)⟩⟩, ⟨.polynomial 54, [73, 59, 9, 26, 44], ⟨123, true, (94261/500000)⟩⟩, ⟨.polynomial 8, [11, 61, 8, 25, 46], ⟨358, true, (17027/125000)⟩⟩, ⟨.polynomial 9, [16, 60, 12, 65, 29], ⟨57, true, (184167/1000000)⟩⟩, ⟨.polynomial 57, [74, 5, 70, 24, 38], ⟨56, true, (181067/1000000)⟩⟩, ⟨.polynomial 57, [75, 6, 71, 25, 26], ⟨368, true, (53211/250000)⟩⟩, ⟨.polynomial 70, [12, 60, 10, 65, 41], ⟨48, true, (4093/31250)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (4093/31250)⟩, ⟨368, true, (53211/250000)⟩, ⟨56, true, (181067/1000000)⟩, ⟨57, true, (184167/1000000)⟩, ⟨358, true, (17027/125000)⟩, ⟨123, true, (94261/500000)⟩, ⟨267, true, (6943/62500)⟩, ⟨16, true, (14341/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 12, [37, 13, 8, 79, 10, 77, 50], ⟨268, true, (158661/1000000)⟩⟩, ⟨.polynomial 13, [33, 76, 65, 36, 70, 18, 48], ⟨237, true, (38013/250000)⟩⟩, ⟨.polynomial 15, [79, 38, 76, 7, 16, 70, 54], ⟨367, true, (161899/1000000)⟩⟩, ⟨.polynomial 58, [20, 71, 70, 81, 15, 75, 52], ⟨246, true, (95309/500000)⟩⟩, ⟨.polynomial 17, [20, 72, 69, 82, 33, 76, 53], ⟨256, true, (24867/125000)⟩⟩, ⟨.polynomial 18, [70, 23, 34, 3, 20, 74, 55], ⟨127, true, (46771/200000)⟩⟩, ⟨.polynomial 59, [26, 32, 16, 81, 40, 68, 51], ⟨247, true, (12151/100000)⟩⟩, ⟨.polynomial 22, [86, 30, 39, 14, 23, 75, 60], ⟨136, true, (183267/1000000)⟩⟩]
def state19 : List Endpoint := [⟨136, true, (183267/1000000)⟩, ⟨247, true, (12151/100000)⟩, ⟨127, true, (46771/200000)⟩, ⟨256, true, (24867/125000)⟩, ⟨246, true, (95309/500000)⟩, ⟨367, true, (161899/1000000)⟩, ⟨237, true, (38013/250000)⟩, ⟨268, true, (158661/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [86, 84, 4], ⟨24, true, (188309/500000)⟩⟩, ⟨.polynomial 61, [87, 11, 4], ⟨25, true, (473003/1000000)⟩⟩, ⟨.polynomial 62, [88, 17, 78], ⟨12, true, (37591/125000)⟩⟩, ⟨.polynomial 71, [89, 85, 17], ⟨27, true, (4642/15625)⟩⟩, ⟨.polynomial 24, [90, 85, 11], ⟨28, true, (344661/1000000)⟩⟩, ⟨.polynomial 72, [90, 15, 40], ⟨35, true, (28119/40000)⟩⟩, ⟨.polynomial 27, [91, 88, 11], ⟨37, true, (347899/1000000)⟩⟩, ⟨.polynomial 28, [92, 88, 16], ⟨38, true, (99711/250000)⟩⟩]
def state20 : List Endpoint := [⟨38, true, (99711/250000)⟩, ⟨37, true, (347899/1000000)⟩, ⟨35, true, (28119/40000)⟩, ⟨28, true, (344661/1000000)⟩, ⟨27, true, (4642/15625)⟩, ⟨12, true, (37591/125000)⟩, ⟨25, true, (473003/1000000)⟩, ⟨24, true, (188309/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [19, 47, 70], ⟨58, true, (422099/1000000)⟩⟩, ⟨.polynomial 63, [55, 12, 41], ⟨235, false, (582341/1000000)⟩⟩, ⟨.polynomial 30, [16, 87, 82], ⟨235, true, (84513/250000)⟩⟩, ⟨.polynomial 73, [6, 41], ⟨278, true, (172659/1000000)⟩⟩, ⟨.polynomial 32, [5, 68], ⟨78, true, (38039/250000)⟩⟩, ⟨.polynomial 33, [2, 64], ⟨234, true, (2751/25000)⟩⟩, ⟨.polynomial 74, [31, 46], ⟨345, true, (3333/25000)⟩⟩, ⟨.polynomial 34, [12], ⟨15, true, (37591/125000)⟩⟩]
def state21 : List Endpoint := [⟨15, true, (37591/125000)⟩, ⟨345, true, (3333/25000)⟩, ⟨234, true, (2751/25000)⟩, ⟨78, true, (38039/250000)⟩, ⟨278, true, (172659/1000000)⟩, ⟨235, true, (84513/250000)⟩, ⟨235, false, (582341/1000000)⟩, ⟨58, true, (422099/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨15, true, (37591/125000)⟩, ⟨345, true, (3333/25000)⟩, ⟨234, true, (2751/25000)⟩, ⟨78, true, (38039/250000)⟩, ⟨278, true, (172659/1000000)⟩, ⟨235, true, (84513/250000)⟩, ⟨235, false, (582341/1000000)⟩, ⟨58, true, (422099/1000000)⟩, ⟨38, true, (99711/250000)⟩, ⟨37, true, (347899/1000000)⟩, ⟨35, true, (28119/40000)⟩, ⟨28, true, (344661/1000000)⟩, ⟨27, true, (4642/15625)⟩, ⟨12, true, (37591/125000)⟩, ⟨25, true, (473003/1000000)⟩, ⟨24, true, (188309/500000)⟩, ⟨136, true, (183267/1000000)⟩, ⟨247, true, (12151/100000)⟩, ⟨127, true, (46771/200000)⟩, ⟨256, true, (24867/125000)⟩, ⟨237, true, (38013/250000)⟩, ⟨48, true, (4093/31250)⟩, ⟨368, true, (53211/250000)⟩, ⟨56, true, (181067/1000000)⟩, ⟨57, true, (184167/1000000)⟩, ⟨358, true, (17027/125000)⟩, ⟨568, true, (65919/200000)⟩, ⟨14, true, (501439/1000000)⟩, ⟨34, true, (426897/1000000)⟩, ⟨157, true, (61949/500000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 26, 27, 28, 32, 36, 41, 45, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [45, 19, 23, 70, 13, 0], ⟨16, true, (14931/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [45, 61, 0, 71, 46, 1], ⟨56, false, (329351/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [46, 62, 1, 72, 14, 20], ⟨267, true, (113929/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [47, 63, 2, 73, 31, 5, 62], ⟨346, true, (245489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [48, 64, 3, 74, 14, 9, 61], ⟨356, true, (434889/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [49, 65, 4, 75, 14, 25, 60], ⟨367, true, (16397/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [50, 66, 5, 76, 30, 67, 35], ⟨567, true, (14899/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [49, 2, 30, 76, 28, 65, 60], ⟨468, true, (55921/500000)⟩⟩]
def state22 : List Endpoint := [⟨468, true, (55921/500000)⟩, ⟨567, true, (14899/125000)⟩, ⟨367, true, (16397/100000)⟩, ⟨356, true, (434889/1000000)⟩, ⟨346, true, (245489/1000000)⟩, ⟨267, true, (113929/1000000)⟩, ⟨56, false, (329351/1000000)⟩, ⟨16, true, (14931/125000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [50, 64, 32, 17, 29, 66, 61], ⟨478, true, (97029/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [49, 31, 74, 78, 19, 16], ⟨56, true, (22723/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [50, 32, 75, 79, 52, 35], ⟨356, false, (114249/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [51, 33, 76, 80, 11, 68, 59], ⟨156, true, (32599/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [51, 66, 36, 79, 77, 4, 38], ⟨678, true, (129917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [19, 69, 74, 33, 45, 58], ⟨27, false, (25469/50000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [20, 70, 75, 34, 85, 56], ⟨37, false, (58169/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [21, 71, 76, 35, 29, 25], ⟨57, true, (187803/1000000)⟩⟩]
def state23 : List Endpoint := [⟨57, true, (187803/1000000)⟩, ⟨37, false, (58169/100000)⟩, ⟨27, false, (25469/50000)⟩, ⟨678, true, (129917/1000000)⟩, ⟨156, true, (32599/125000)⟩, ⟨356, false, (114249/200000)⟩, ⟨56, true, (22723/125000)⟩, ⟨478, true, (97029/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [51, 70, 77, 33, 29, 43, 16], ⟨17, true, (16389/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 10, 11, 73, 25, 54, 82], ⟨78, false, (113139/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 11, 12, 74, 75, 6], ⟨157, true, (131013/1000000)⟩⟩, ⟨.polynomial 41, [89, 9, 38], ⟨25, true, (11843/25000)⟩⟩, ⟨.polynomial 42, [90, 19, 80], ⟨12, true, (38181/125000)⟩⟩, ⟨.polynomial 43, [91, 87, 18], ⟨27, true, (299929/1000000)⟩⟩, ⟨.polynomial 45, [91, 90, 18], ⟨34, true, (431489/1000000)⟩⟩, ⟨.polynomial 66, [92, 13, 18], ⟨35, true, (709673/1000000)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (709673/1000000)⟩, ⟨34, true, (431489/1000000)⟩, ⟨27, true, (299929/1000000)⟩, ⟨12, true, (38181/125000)⟩, ⟨25, true, (11843/25000)⟩, ⟨157, true, (131013/1000000)⟩, ⟨78, false, (113139/250000)⟩, ⟨17, true, (16389/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 46, [93, 23, 40], ⟨13, true, (79143/200000)⟩⟩, ⟨.polynomial 47, [94, 91, 19], ⟨37, true, (34997/100000)⟩⟩, ⟨.polynomial 49, [93, 9, 77], ⟨14, true, (25689/50000)⟩⟩, ⟨.polynomial 67, [11, 30, 73], ⟨58, true, (432959/1000000)⟩⟩, ⟨.polynomial 51, [89, 32, 74], ⟨258, true, (358659/1000000)⟩⟩, ⟨.polynomial 52, [22, 75, 16], ⟨568, true, (342109/1000000)⟩⟩, ⟨.polynomial 53, [9, 20, 100, 30, 75], ⟨16, true, (30251/250000)⟩⟩, ⟨.polynomial 69, [101, 49, 9, 91, 75], ⟨267, true, (57269/500000)⟩⟩]
def state25 : List Endpoint := [⟨267, true, (57269/500000)⟩, ⟨16, true, (30251/250000)⟩, ⟨568, true, (342109/1000000)⟩, ⟨258, true, (358659/1000000)⟩, ⟨58, true, (432959/1000000)⟩, ⟨14, true, (25689/50000)⟩, ⟨37, true, (34997/100000)⟩, ⟨13, true, (79143/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨267, true, (57269/500000)⟩, ⟨16, true, (30251/250000)⟩, ⟨568, true, (342109/1000000)⟩, ⟨258, true, (358659/1000000)⟩, ⟨58, true, (432959/1000000)⟩, ⟨14, true, (25689/50000)⟩, ⟨37, true, (34997/100000)⟩, ⟨13, true, (79143/200000)⟩, ⟨35, true, (709673/1000000)⟩, ⟨34, true, (431489/1000000)⟩, ⟨27, true, (299929/1000000)⟩, ⟨25, true, (11843/25000)⟩, ⟨157, true, (131013/1000000)⟩, ⟨78, false, (113139/250000)⟩, ⟨37, false, (58169/100000)⟩, ⟨27, false, (25469/50000)⟩, ⟨156, true, (32599/125000)⟩, ⟨356, false, (114249/200000)⟩, ⟨478, true, (97029/1000000)⟩, ⟨356, true, (434889/1000000)⟩, ⟨56, false, (329351/1000000)⟩, ⟨15, true, (37591/125000)⟩, ⟨345, true, (3333/25000)⟩, ⟨235, true, (84513/250000)⟩, ⟨235, false, (582341/1000000)⟩, ⟨38, true, (99711/250000)⟩, ⟨28, true, (344661/1000000)⟩, ⟨24, true, (188309/500000)⟩, ⟨127, true, (46771/200000)⟩, ⟨256, true, (24867/125000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 20, 21, 23, 27, 30, 32, 33, 37, 38, 40, 43, 47, 50, 51, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 54, [70, 56, 7, 23, 42], ⟨123, true, (98827/500000)⟩⟩, ⟨.polynomial 8, [9, 58, 26, 23, 44], ⟨358, true, (70993/500000)⟩⟩, ⟨.polynomial 9, [13, 57, 10, 62, 26], ⟨57, true, (47247/250000)⟩⟩, ⟨.polynomial 57, [71, 5, 67, 22, 36], ⟨56, true, (92741/500000)⟩⟩, ⟨.polynomial 57, [72, 6, 68, 23, 24], ⟨368, true, (219403/1000000)⟩⟩, ⟨.polynomial 70, [30, 58, 9, 62, 39], ⟨48, true, (134399/1000000)⟩⟩, ⟨.polynomial 12, [35, 31, 8, 76, 9, 74, 48], ⟨268, true, (164879/1000000)⟩⟩, ⟨.polynomial 13, [30, 73, 62, 34, 67, 16, 46], ⟨237, true, (77241/500000)⟩⟩]
def state26 : List Endpoint := [⟨237, true, (77241/500000)⟩, ⟨268, true, (164879/1000000)⟩, ⟨48, true, (134399/1000000)⟩, ⟨368, true, (219403/1000000)⟩, ⟨56, true, (92741/500000)⟩, ⟨57, true, (47247/250000)⟩, ⟨358, true, (70993/500000)⟩, ⟨123, true, (98827/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 75, [61, 14, 6, 74, 65, 5, 21], ⟨345, true, (139933/1000000)⟩⟩, ⟨.polynomial 15, [77, 37, 74, 8, 15, 68, 53], ⟨367, true, (167689/1000000)⟩⟩, ⟨.polynomial 58, [19, 69, 68, 79, 15, 73, 51], ⟨246, true, (48251/250000)⟩⟩, ⟨.polynomial 17, [19, 70, 67, 80, 32, 74, 52], ⟨256, true, (101091/500000)⟩⟩, ⟨.polynomial 18, [68, 22, 33, 4, 19, 72, 54], ⟨127, true, (120111/500000)⟩⟩, ⟨.polynomial 59, [24, 31, 16, 79, 39, 67, 50], ⟨247, true, (63533/500000)⟩⟩, ⟨.polynomial 22, [84, 30, 37, 15, 22, 73, 59], ⟨136, true, (38017/200000)⟩⟩, ⟨.polynomial 23, [84, 82, 4], ⟨24, true, (94751/250000)⟩⟩]
def state27 : List Endpoint := [⟨24, true, (94751/250000)⟩, ⟨136, true, (38017/200000)⟩, ⟨247, true, (63533/500000)⟩, ⟨127, true, (120111/500000)⟩, ⟨256, true, (101091/500000)⟩, ⟨246, true, (48251/250000)⟩, ⟨367, true, (167689/1000000)⟩, ⟨345, true, (139933/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 61, [85, 12, 4], ⟨25, true, (60083/125000)⟩⟩, ⟨.polynomial 62, [86, 18, 76], ⟨12, true, (76751/250000)⟩⟩, ⟨.polynomial 71, [87, 83, 18], ⟨27, true, (150269/500000)⟩⟩, ⟨.polynomial 24, [88, 83, 12], ⟨28, true, (350879/1000000)⟩⟩, ⟨.polynomial 72, [88, 16, 39], ⟨35, true, (713371/1000000)⟩⟩, ⟨.polynomial 27, [89, 86, 11], ⟨37, true, (353689/1000000)⟩⟩, ⟨.polynomial 28, [90, 86, 17], ⟨38, true, (405403/1000000)⟩⟩, ⟨.polynomial 63, [53, 11, 40], ⟨235, false, (577831/1000000)⟩⟩]
def state28 : List Endpoint := [⟨235, false, (577831/1000000)⟩, ⟨38, true, (405403/1000000)⟩, ⟨37, true, (353689/1000000)⟩, ⟨35, true, (713371/1000000)⟩, ⟨28, true, (350879/1000000)⟩, ⟨27, true, (150269/500000)⟩, ⟨12, true, (76751/250000)⟩, ⟨25, true, (60083/125000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [16, 84, 79], ⟨235, true, (170241/500000)⟩⟩, ⟨.polynomial 73, [5, 40], ⟨278, true, (88083/500000)⟩⟩, ⟨.polynomial 76, [3, 40], ⟨378, true, (87443/500000)⟩⟩, ⟨.polynomial 32, [5, 67], ⟨78, true, (154689/1000000)⟩⟩, ⟨.polynomial 33, [3, 63], ⟨234, true, (110831/1000000)⟩⟩, ⟨.polynomial 34, [11], ⟨15, true, (76751/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [75, 18, 26, 99, 12, 0], ⟨16, true, (24781/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [75, 90, 0, 100, 76, 1], ⟨56, false, (82001/250000)⟩⟩]
def state29 : List Endpoint := [⟨56, false, (82001/250000)⟩, ⟨16, true, (24781/200000)⟩, ⟨15, true, (76751/250000)⟩, ⟨234, true, (110831/1000000)⟩, ⟨78, true, (154689/1000000)⟩, ⟨378, true, (87443/500000)⟩, ⟨278, true, (88083/500000)⟩, ⟨235, true, (170241/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [76, 91, 1, 101, 13, 19], ⟨267, true, (23207/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [77, 92, 2, 102, 42, 4, 91], ⟨346, true, (123463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [78, 93, 3, 103, 13, 9, 90], ⟨356, true, (438507/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [79, 94, 4, 104, 32, 95, 47], ⟨567, true, (121753/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [78, 1, 32, 104, 30, 93, 89], ⟨468, true, (113711/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [79, 92, 34, 15, 31, 94, 90], ⟨478, true, (6087/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [78, 33, 102, 106, 80, 36], ⟨356, false, (570313/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [79, 34, 103, 107, 9, 95, 87], ⟨156, true, (264641/1000000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (264641/1000000)⟩, ⟨356, false, (570313/1000000)⟩, ⟨478, true, (6087/62500)⟩, ⟨468, true, (113711/1000000)⟩, ⟨567, true, (121753/1000000)⟩, ⟨356, true, (438507/1000000)⟩, ⟨346, true, (123463/500000)⟩, ⟨267, true, (23207/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨156, true, (264641/1000000)⟩, ⟨356, false, (570313/1000000)⟩, ⟨478, true, (6087/62500)⟩, ⟨468, true, (113711/1000000)⟩, ⟨567, true, (121753/1000000)⟩, ⟨356, true, (438507/1000000)⟩, ⟨346, true, (123463/500000)⟩, ⟨267, true, (23207/200000)⟩, ⟨56, false, (82001/250000)⟩, ⟨16, true, (24781/200000)⟩, ⟨15, true, (76751/250000)⟩, ⟨78, true, (154689/1000000)⟩, ⟨378, true, (87443/500000)⟩, ⟨278, true, (88083/500000)⟩, ⟨235, true, (170241/500000)⟩, ⟨235, false, (577831/1000000)⟩, ⟨38, true, (405403/1000000)⟩, ⟨37, true, (353689/1000000)⟩, ⟨35, true, (713371/1000000)⟩, ⟨28, true, (350879/1000000)⟩, ⟨12, true, (76751/250000)⟩, ⟨25, true, (60083/125000)⟩, ⟨24, true, (94751/250000)⟩, ⟨136, true, (38017/200000)⟩, ⟨247, true, (63533/500000)⟩, ⟨127, true, (120111/500000)⟩, ⟨256, true, (101091/500000)⟩, ⟨367, true, (167689/1000000)⟩, ⟨345, true, (139933/1000000)⟩, ⟨237, true, (77241/500000)⟩, ⟨56, true, (92741/500000)⟩, ⟨57, true, (47247/250000)⟩, ⟨568, true, (342109/1000000)⟩, ⟨14, true, (25689/50000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 36, 37, 42, 45, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [43, 58, 31, 70, 68, 3, 32], ⟨678, true, (16531/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [16, 60, 65, 30, 37, 50], ⟨27, false, (50797/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [17, 61, 66, 31, 76, 48], ⟨37, false, (579389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [18, 62, 67, 32, 24, 21], ⟨57, true, (12011/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [43, 62, 68, 28, 24, 37, 14], ⟨17, true, (334873/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 9, 32, 64, 21, 46, 73], ⟨78, false, (6949/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 10, 33, 65, 7], ⟨367, false, (8889/25000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 11, 34, 66, 67, 7], ⟨157, true, (133761/1000000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (133761/1000000)⟩, ⟨367, false, (8889/25000)⟩, ⟨78, false, (6949/15625)⟩, ⟨17, true, (334873/1000000)⟩, ⟨57, true, (12011/62500)⟩, ⟨37, false, (579389/1000000)⟩, ⟨27, false, (50797/100000)⟩, ⟨678, true, (16531/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 42, [81, 17, 71], ⟨12, true, (61981/200000)⟩⟩, ⟨.polynomial 43, [82, 78, 16], ⟨27, true, (60407/200000)⟩⟩, ⟨.polynomial 45, [82, 81, 16], ⟨34, true, (216463/500000)⟩⟩, ⟨.polynomial 66, [83, 41, 16], ⟨35, true, (716989/1000000)⟩⟩, ⟨.polynomial 46, [84, 21, 35], ⟨13, true, (40699/100000)⟩⟩, ⟨.polynomial 49, [83, 8, 68], ⟨14, true, (520873/1000000)⟩⟩, ⟨.polynomial 67, [10, 25, 64], ⟨58, true, (87973/200000)⟩⟩, ⟨.polynomial 51, [79, 28, 65], ⟨258, true, (181083/500000)⟩⟩]
def state32 : List Endpoint := [⟨258, true, (181083/500000)⟩, ⟨58, true, (87973/200000)⟩, ⟨14, true, (520873/1000000)⟩, ⟨13, true, (40699/100000)⟩, ⟨35, true, (716989/1000000)⟩, ⟨34, true, (216463/500000)⟩, ⟨27, true, (60407/200000)⟩, ⟨12, true, (61981/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 52, [20, 66, 15], ⟨568, true, (347001/1000000)⟩⟩, ⟨.polynomial 53, [8, 47, 90, 27, 66], ⟨16, true, (24937/200000)⟩⟩, ⟨.polynomial 69, [91, 43, 8, 81, 66], ⟨267, true, (116357/1000000)⟩⟩, ⟨.polynomial 54, [93, 79, 6, 33, 65], ⟨123, true, (203131/1000000)⟩⟩, ⟨.polynomial 8, [8, 81, 36, 48, 67], ⟨358, true, (147033/1000000)⟩⟩, ⟨.polynomial 9, [42, 80, 9, 85, 36], ⟨57, true, (96379/500000)⟩⟩, ⟨.polynomial 57, [94, 5, 90, 27, 59], ⟨56, true, (93757/500000)⟩⟩, ⟨.polynomial 57, [95, 6, 91, 28, 31], ⟨368, true, (222717/1000000)⟩⟩]
def state33 : List Endpoint := [⟨368, true, (222717/1000000)⟩, ⟨56, true, (93757/500000)⟩, ⟨57, true, (96379/500000)⟩, ⟨358, true, (147033/1000000)⟩, ⟨123, true, (203131/1000000)⟩, ⟨267, true, (116357/1000000)⟩, ⟨16, true, (24937/200000)⟩, ⟨568, true, (347001/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 77, [83, 23, 36, 28, 17], ⟨578, true, (23619/250000)⟩⟩, ⟨.polynomial 70, [41, 82, 10, 86, 63], ⟨48, true, (68287/500000)⟩⟩, ⟨.polynomial 12, [52, 42, 9, 100, 10, 98, 72], ⟨268, true, (4219/25000)⟩⟩, ⟨.polynomial 13, [41, 97, 86, 49, 91, 16, 70], ⟨237, true, (6213/40000)⟩⟩, ⟨.polynomial 75, [85, 45, 7, 98, 89, 6, 22], ⟨345, true, (29003/200000)⟩⟩, ⟨.polynomial 15, [101, 54, 98, 9, 46, 92, 77], ⟨367, true, (42757/250000)⟩⟩, ⟨.polynomial 58, [19, 93, 92, 103, 16, 97, 75], ⟨246, true, (97103/500000)⟩⟩, ⟨.polynomial 17, [19, 94, 91, 104, 41, 98, 76], ⟨256, true, (204097/1000000)⟩⟩]
def state34 : List Endpoint := [⟨256, true, (204097/1000000)⟩, ⟨246, true, (97103/500000)⟩, ⟨367, true, (42757/250000)⟩, ⟨345, true, (29003/200000)⟩, ⟨237, true, (6213/40000)⟩, ⟨268, true, (4219/25000)⟩, ⟨48, true, (68287/500000)⟩, ⟨578, true, (23619/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨256, true, (204097/1000000)⟩, ⟨246, true, (97103/500000)⟩, ⟨367, true, (42757/250000)⟩, ⟨345, true, (29003/200000)⟩, ⟨237, true, (6213/40000)⟩, ⟨268, true, (4219/25000)⟩, ⟨48, true, (68287/500000)⟩, ⟨578, true, (23619/250000)⟩, ⟨368, true, (222717/1000000)⟩, ⟨56, true, (93757/500000)⟩, ⟨57, true, (96379/500000)⟩, ⟨358, true, (147033/1000000)⟩, ⟨267, true, (116357/1000000)⟩, ⟨16, true, (24937/200000)⟩, ⟨258, true, (181083/500000)⟩, ⟨14, true, (520873/1000000)⟩, ⟨13, true, (40699/100000)⟩, ⟨35, true, (716989/1000000)⟩, ⟨34, true, (216463/500000)⟩, ⟨27, true, (60407/200000)⟩, ⟨12, true, (61981/200000)⟩, ⟨157, true, (133761/1000000)⟩, ⟨37, false, (579389/1000000)⟩, ⟨27, false, (50797/100000)⟩, ⟨678, true, (16531/125000)⟩, ⟨156, true, (264641/1000000)⟩, ⟨356, false, (570313/1000000)⟩, ⟨478, true, (6087/62500)⟩, ⟨567, true, (121753/1000000)⟩, ⟨356, true, (438507/1000000)⟩, ⟨15, true, (76751/250000)⟩, ⟨78, true, (154689/1000000)⟩, ⟨235, true, (170241/500000)⟩, ⟨28, true, (350879/1000000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 29, 30, 31, 32, 33, 34, 36, 37, 42, 43, 46, 51, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 18, [59, 19, 30, 4, 16, 63, 46], ⟨127, true, (762/3125)⟩⟩, ⟨.polynomial 19, [60, 34, 31, 66, 17, 15, 47], ⟨128, true, (74129/200000)⟩⟩, ⟨.polynomial 78, [22, 29, 0, 71, 35, 56, 42], ⟨247, true, (129197/1000000)⟩⟩, ⟨.polynomial 22, [76, 28, 35, 16, 20, 65, 52], ⟨136, true, (24229/125000)⟩⟩, ⟨.polynomial 23, [76, 74, 5], ⟨24, true, (190103/500000)⟩⟩, ⟨.polynomial 61, [77, 14, 5], ⟨25, true, (484611/1000000)⟩⟩, ⟨.polynomial 62, [78, 19, 68], ⟨12, true, (62137/200000)⟩⟩, ⟨.polynomial 71, [79, 75, 19], ⟨27, true, (302357/1000000)⟩⟩]
def state35 : List Endpoint := [⟨27, true, (302357/1000000)⟩, ⟨12, true, (62137/200000)⟩, ⟨25, true, (484611/1000000)⟩, ⟨24, true, (190103/500000)⟩, ⟨136, true, (24229/125000)⟩, ⟨247, true, (129197/1000000)⟩, ⟨128, true, (74129/200000)⟩, ⟨127, true, (762/3125)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 24, [80, 75, 13], ⟨28, true, (8869/25000)⟩⟩, ⟨.polynomial 72, [80, 18, 38], ⟨35, true, (719021/1000000)⟩⟩, ⟨.polynomial 27, [81, 78, 12], ⟨37, true, (89257/250000)⟩⟩, ⟨.polynomial 28, [82, 78, 19], ⟨38, true, (408717/1000000)⟩⟩, ⟨.polynomial 29, [22, 43, 19], ⟨58, true, (441923/1000000)⟩⟩, ⟨.polynomial 63, [47, 13, 39], ⟨235, false, (71873/125000)⟩⟩, ⟨.polynomial 30, [18, 77, 72], ⟨235, true, (13653/40000)⟩⟩, ⟨.polynomial 79, [43, 22, 39], ⟨568, true, (348477/1000000)⟩⟩]
def state36 : List Endpoint := [⟨568, true, (348477/1000000)⟩, ⟨235, true, (13653/40000)⟩, ⟨235, false, (71873/125000)⟩, ⟨58, true, (441923/1000000)⟩, ⟨38, true, (408717/1000000)⟩, ⟨37, true, (89257/250000)⟩, ⟨35, true, (719021/1000000)⟩, ⟨28, true, (8869/25000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 73, [7, 39], ⟨278, true, (44651/250000)⟩⟩, ⟨.polynomial 76, [5, 39], ⟨378, true, (88617/500000)⟩⟩, ⟨.polynomial 32, [7, 62], ⟨78, true, (156149/1000000)⟩⟩, ⟨.polynomial 33, [4, 58], ⟨234, true, (22221/200000)⟩⟩, ⟨.polynomial 34, [13], ⟨15, true, (62137/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [70, 21, 30, 93, 14, 0], ⟨16, true, (63153/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [70, 84, 0, 94, 71, 1], ⟨56, false, (65443/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [71, 85, 1, 95, 15, 22], ⟨267, true, (58601/500000)⟩⟩]
def state37 : List Endpoint := [⟨267, true, (58601/500000)⟩, ⟨56, false, (65443/200000)⟩, ⟨16, true, (63153/500000)⟩, ⟨15, true, (62137/200000)⟩, ⟨234, true, (22221/200000)⟩, ⟨78, true, (156149/1000000)⟩, ⟨378, true, (88617/500000)⟩, ⟨278, true, (44651/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [72, 86, 2, 96, 42, 4, 85], ⟨346, true, (247391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [73, 87, 3, 97, 15, 10, 84], ⟨356, true, (2201/5000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [74, 88, 4, 98, 36, 89, 47], ⟨567, true, (7697/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [73, 1, 36, 98, 33, 87, 83], ⟨468, true, (28721/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [74, 86, 38, 17, 34, 88, 84], ⟨478, true, (97623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [73, 37, 96, 100, 19, 16], ⟨56, true, (9379/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [74, 38, 97, 101, 76, 41], ⟨356, false, (569497/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [75, 39, 98, 102, 10, 90, 82], ⟨156, true, (133419/500000)⟩⟩]
def state38 : List Endpoint := [⟨156, true, (133419/500000)⟩, ⟨356, false, (569497/1000000)⟩, ⟨56, true, (9379/50000)⟩, ⟨478, true, (97623/1000000)⟩, ⟨468, true, (28721/250000)⟩, ⟨567, true, (7697/62500)⟩, ⟨356, true, (2201/5000)⟩, ⟨346, true, (247391/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [75, 89, 42, 101, 99, 4, 16], ⟨678, true, (133547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [19, 91, 96, 37, 69, 82], ⟨27, false, (126767/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [20, 92, 97, 38, 107, 80], ⟨37, false, (288959/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [21, 93, 98, 39, 29, 25], ⟨57, true, (194679/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [75, 93, 99, 33, 29, 51, 15], ⟨17, true, (169507/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 10, 39, 95, 25, 78, 104], ⟨78, false, (440251/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 11, 40, 96, 7], ⟨367, false, (70669/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 12, 41, 97, 98, 7], ⟨157, true, (67677/500000)⟩⟩]
def state39 : List Endpoint := [⟨157, true, (67677/500000)⟩, ⟨367, false, (70669/200000)⟩, ⟨78, false, (440251/1000000)⟩, ⟨17, true, (169507/500000)⟩, ⟨57, true, (194679/1000000)⟩, ⟨37, false, (288959/500000)⟩, ⟨27, false, (126767/250000)⟩, ⟨678, true, (133547/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨157, true, (67677/500000)⟩, ⟨367, false, (70669/200000)⟩, ⟨78, false, (440251/1000000)⟩, ⟨17, true, (169507/500000)⟩, ⟨57, true, (194679/1000000)⟩, ⟨37, false, (288959/500000)⟩, ⟨27, false, (126767/250000)⟩, ⟨678, true, (133547/1000000)⟩, ⟨156, true, (133419/500000)⟩, ⟨356, false, (569497/1000000)⟩, ⟨56, true, (9379/50000)⟩, ⟨478, true, (97623/1000000)⟩, ⟨567, true, (7697/62500)⟩, ⟨356, true, (2201/5000)⟩, ⟨346, true, (247391/1000000)⟩, ⟨267, true, (58601/500000)⟩, ⟨56, false, (65443/200000)⟩, ⟨16, true, (63153/500000)⟩, ⟨15, true, (62137/200000)⟩, ⟨78, true, (156149/1000000)⟩, ⟨378, true, (88617/500000)⟩, ⟨278, true, (44651/250000)⟩, ⟨235, true, (13653/40000)⟩, ⟨235, false, (71873/125000)⟩, ⟨38, true, (408717/1000000)⟩, ⟨37, true, (89257/250000)⟩, ⟨28, true, (8869/25000)⟩, ⟨24, true, (190103/500000)⟩, ⟨136, true, (24229/125000)⟩, ⟨127, true, (762/3125)⟩, ⟨256, true, (204097/1000000)⟩, ⟨345, true, (29003/200000)⟩, ⟨578, true, (23619/250000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 28, 29, 31, 35, 36, 39, 40, 43, 47, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 41, [71, 10, 30], ⟨25, true, (484677/1000000)⟩⟩, ⟨.polynomial 42, [72, 18, 62], ⟨12, true, (156153/500000)⟩⟩, ⟨.polynomial 43, [73, 69, 17], ⟨27, true, (151601/500000)⟩⟩, ⟨.polynomial 45, [73, 72, 17], ⟨34, true, (433391/1000000)⟩⟩, ⟨.polynomial 66, [74, 14, 17], ⟨35, true, (36039/50000)⟩⟩, ⟨.polynomial 46, [75, 22, 33], ⟨13, true, (206569/500000)⟩⟩, ⟨.polynomial 49, [74, 9, 59], ⟨14, true, (262507/500000)⟩⟩, ⟨.polynomial 67, [11, 26, 39], ⟨58, true, (55663/125000)⟩⟩]
def state40 : List Endpoint := [⟨58, true, (55663/125000)⟩, ⟨14, true, (262507/500000)⟩, ⟨13, true, (206569/500000)⟩, ⟨35, true, (36039/50000)⟩, ⟨34, true, (433391/1000000)⟩, ⟨27, true, (151601/500000)⟩, ⟨12, true, (156153/500000)⟩, ⟨25, true, (484677/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 51, [70, 29, 40], ⟨258, true, (1144/3125)⟩⟩, ⟨.polynomial 52, [21, 41, 16], ⟨568, true, (14047/40000)⟩⟩, ⟨.polynomial 53, [8, 20, 81, 28, 58], ⟨16, true, (15847/125000)⟩⟩, ⟨.polynomial 69, [82, 40, 8, 72, 58], ⟨267, true, (117383/1000000)⟩⟩, ⟨.polynomial 54, [84, 70, 6, 34, 57], ⟨123, true, (205917/1000000)⟩⟩, ⟨.polynomial 8, [8, 72, 37, 44, 59], ⟨358, true, (1881/12500)⟩⟩, ⟨.polynomial 9, [13, 71, 9, 76, 37], ⟨57, true, (97487/500000)⟩⟩, ⟨.polynomial 57, [85, 5, 81, 28, 51], ⟨56, true, (94457/500000)⟩⟩]
def state41 : List Endpoint := [⟨56, true, (94457/500000)⟩, ⟨57, true, (97487/500000)⟩, ⟨358, true, (1881/12500)⟩, ⟨123, true, (205917/1000000)⟩, ⟨267, true, (117383/1000000)⟩, ⟨16, true, (15847/125000)⟩, ⟨568, true, (14047/40000)⟩, ⟨258, true, (1144/3125)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 57, [86, 6, 82, 29, 32], ⟨368, true, (112461/500000)⟩⟩, ⟨.polynomial 77, [74, 24, 37, 29, 18], ⟨578, true, (96921/1000000)⟩⟩, ⟨.polynomial 70, [42, 73, 10, 77, 55], ⟨48, true, (34497/250000)⟩⟩, ⟨.polynomial 12, [49, 43, 9, 91, 10, 89, 64], ⟨268, true, (42819/250000)⟩⟩, ⟨.polynomial 13, [42, 88, 77, 47, 82, 16, 62], ⟨237, true, (155663/1000000)⟩⟩, ⟨.polynomial 75, [76, 46, 7, 89, 80, 6, 23], ⟨345, true, (74197/500000)⟩⟩, ⟨.polynomial 15, [92, 51, 89, 9, 47, 83, 69], ⟨367, true, (173119/1000000)⟩⟩, ⟨.polynomial 58, [19, 84, 83, 94, 16, 88, 67], ⟨246, true, (38971/200000)⟩⟩]
def state42 : List Endpoint := [⟨246, true, (38971/200000)⟩, ⟨367, true, (173119/1000000)⟩, ⟨345, true, (74197/500000)⟩, ⟨237, true, (155663/1000000)⟩, ⟨268, true, (42819/250000)⟩, ⟨48, true, (34497/250000)⟩, ⟨578, true, (96921/1000000)⟩, ⟨368, true, (112461/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 17, [19, 85, 82, 95, 42, 89, 68], ⟨256, true, (4103/20000)⟩⟩, ⟨.polynomial 18, [83, 22, 43, 4, 19, 87, 70], ⟨127, true, (245829/1000000)⟩⟩, ⟨.polynomial 19, [84, 52, 44, 90, 20, 17, 71], ⟨128, true, (3773/10000)⟩⟩, ⟨.polynomial 78, [25, 38, 0, 95, 53, 80, 66], ⟨247, true, (16363/125000)⟩⟩, ⟨.polynomial 22, [100, 36, 50, 17, 23, 89, 76], ⟨136, true, (97913/500000)⟩⟩, ⟨.polynomial 23, [100, 98, 5], ⟨24, true, (76171/200000)⟩⟩, ⟨.polynomial 61, [101, 14, 5], ⟨25, true, (60883/125000)⟩⟩, ⟨.polynomial 62, [102, 20, 92], ⟨12, true, (39097/125000)⟩⟩]
def state43 : List Endpoint := [⟨12, true, (39097/125000)⟩, ⟨25, true, (60883/125000)⟩, ⟨24, true, (76171/200000)⟩, ⟨136, true, (97913/500000)⟩, ⟨247, true, (16363/125000)⟩, ⟨128, true, (3773/10000)⟩, ⟨127, true, (245829/1000000)⟩, ⟨256, true, (4103/20000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨12, true, (39097/125000)⟩, ⟨25, true, (60883/125000)⟩, ⟨24, true, (76171/200000)⟩, ⟨136, true, (97913/500000)⟩, ⟨247, true, (16363/125000)⟩, ⟨127, true, (245829/1000000)⟩, ⟨256, true, (4103/20000)⟩, ⟨367, true, (173119/1000000)⟩, ⟨345, true, (74197/500000)⟩, ⟨237, true, (155663/1000000)⟩, ⟨268, true, (42819/250000)⟩, ⟨48, true, (34497/250000)⟩, ⟨578, true, (96921/1000000)⟩, ⟨368, true, (112461/500000)⟩, ⟨56, true, (94457/500000)⟩, ⟨57, true, (97487/500000)⟩, ⟨358, true, (1881/12500)⟩, ⟨267, true, (117383/1000000)⟩, ⟨14, true, (262507/500000)⟩, ⟨34, true, (433391/1000000)⟩, ⟨157, true, (67677/500000)⟩, ⟨37, false, (288959/500000)⟩, ⟨27, false, (126767/250000)⟩, ⟨678, true, (133547/1000000)⟩, ⟨356, false, (569497/1000000)⟩, ⟨567, true, (7697/62500)⟩, ⟨356, true, (2201/5000)⟩, ⟨78, true, (156149/1000000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 25, 28, 32, 37, 38, 39, 41, 44, 45, 51, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 71, [66, 62, 17], ⟨27, true, (303383/1000000)⟩⟩, ⟨.polynomial 24, [67, 62, 11], ⟨28, true, (89319/250000)⟩⟩, ⟨.polynomial 72, [67, 16, 28], ⟨35, true, (361057/500000)⟩⟩, ⟨.polynomial 27, [68, 65, 10], ⟨37, true, (359119/1000000)⟩⟩, ⟨.polynomial 28, [69, 65, 17], ⟨38, true, (205461/500000)⟩⟩, ⟨.polynomial 29, [20, 32, 17], ⟨58, true, (112011/250000)⟩⟩, ⟨.polynomial 63, [34, 12, 30], ⟨235, false, (114623/200000)⟩⟩, ⟨.polynomial 30, [16, 64, 59], ⟨235, true, (341663/1000000)⟩⟩]
def state44 : List Endpoint := [⟨235, true, (341663/1000000)⟩, ⟨235, false, (114623/200000)⟩, ⟨58, true, (112011/250000)⟩, ⟨38, true, (205461/500000)⟩, ⟨37, true, (359119/1000000)⟩, ⟨35, true, (361057/500000)⟩, ⟨28, true, (89319/250000)⟩, ⟨27, true, (303383/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 79, [33, 20, 31], ⟨568, true, (17681/50000)⟩⟩, ⟨.polynomial 73, [7, 31], ⟨278, true, (36037/200000)⟩⟩, ⟨.polynomial 76, [5, 31], ⟨378, true, (178781/1000000)⟩⟩, ⟨.polynomial 32, [7, 49], ⟨78, true, (157063/1000000)⟩⟩, ⟨.polynomial 33, [4, 45], ⟨234, true, (22243/200000)⟩⟩, ⟨.polynomial 34, [13], ⟨15, true, (39097/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [57, 20, 28, 80, 14, 0], ⟨16, true, (127791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [57, 71, 0, 81, 58, 1], ⟨56, false, (163383/500000)⟩⟩]
def state45 : List Endpoint := [⟨56, false, (163383/500000)⟩, ⟨16, true, (127791/1000000)⟩, ⟨15, true, (39097/125000)⟩, ⟨234, true, (22243/200000)⟩, ⟨78, true, (157063/1000000)⟩, ⟨378, true, (178781/1000000)⟩, ⟨278, true, (36037/200000)⟩, ⟨568, true, (17681/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [58, 72, 1, 82, 15, 21], ⟨267, true, (117849/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [59, 73, 2, 83, 36, 4, 72], ⟨346, true, (123777/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [60, 74, 3, 84, 15, 10, 71], ⟨356, true, (441057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [61, 75, 4, 85, 34, 76, 39], ⟨567, true, (123969/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 1, 34, 85, 31, 74, 70], ⟨468, true, (57819/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [61, 73, 36, 17, 32, 75, 71], ⟨478, true, (97773/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [60, 35, 83, 87, 19, 16], ⟨56, true, (189069/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [61, 36, 84, 88, 63, 39], ⟨356, false, (28447/50000)⟩⟩]
def state46 : List Endpoint := [⟨356, false, (28447/50000)⟩, ⟨56, true, (189069/1000000)⟩, ⟨478, true, (97773/1000000)⟩, ⟨468, true, (57819/500000)⟩, ⟨567, true, (123969/1000000)⟩, ⟨356, true, (441057/1000000)⟩, ⟨346, true, (123777/500000)⟩, ⟨267, true, (117849/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [62, 37, 85, 89, 10, 77, 69], ⟨156, true, (268183/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [62, 76, 40, 88, 86, 4, 16], ⟨678, true, (134523/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [19, 78, 83, 35, 56, 69], ⟨27, false, (63309/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [20, 79, 84, 36, 94, 67], ⟨37, false, (36059/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [21, 80, 85, 37, 29, 25], ⟨57, true, (98107/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [62, 80, 86, 33, 29, 47, 15], ⟨17, true, (341381/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 10, 37, 82, 25, 65, 91], ⟨78, false, (218749/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 11, 38, 83, 7], ⟨367, false, (351971/1000000)⟩⟩]
def state47 : List Endpoint := [⟨367, false, (351971/1000000)⟩, ⟨78, false, (218749/500000)⟩, ⟨17, true, (341381/1000000)⟩, ⟨57, true, (98107/500000)⟩, ⟨37, false, (36059/62500)⟩, ⟨27, false, (63309/125000)⟩, ⟨678, true, (134523/1000000)⟩, ⟨156, true, (268183/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 12, 39, 84, 85, 7], ⟨157, true, (34079/250000)⟩⟩, ⟨.polynomial 41, [99, 10, 39], ⟨25, true, (487219/1000000)⟩⟩, ⟨.polynomial 42, [100, 19, 90], ⟨12, true, (313791/1000000)⟩⟩, ⟨.polynomial 43, [101, 97, 18], ⟨27, true, (303849/1000000)⟩⟩, ⟨.polynomial 45, [101, 100, 18], ⟨34, true, (216777/500000)⟩⟩, ⟨.polynomial 66, [102, 14, 18], ⟨35, true, (361563/500000)⟩⟩, ⟨.polynomial 46, [103, 23, 41], ⟨13, true, (416617/1000000)⟩⟩, ⟨.polynomial 49, [102, 9, 87], ⟨14, true, (527381/1000000)⟩⟩]
def state48 : List Endpoint := [⟨14, true, (527381/1000000)⟩, ⟨13, true, (416617/1000000)⟩, ⟨35, true, (361563/500000)⟩, ⟨34, true, (216777/500000)⟩, ⟨27, true, (303849/1000000)⟩, ⟨12, true, (313791/1000000)⟩, ⟨25, true, (487219/1000000)⟩, ⟨157, true, (34079/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨14, true, (527381/1000000)⟩, ⟨13, true, (416617/1000000)⟩, ⟨35, true, (361563/500000)⟩, ⟨34, true, (216777/500000)⟩, ⟨27, true, (303849/1000000)⟩, ⟨12, true, (313791/1000000)⟩, ⟨25, true, (487219/1000000)⟩, ⟨157, true, (34079/250000)⟩, ⟨367, false, (351971/1000000)⟩, ⟨78, false, (218749/500000)⟩, ⟨57, true, (98107/500000)⟩, ⟨37, false, (36059/62500)⟩, ⟨27, false, (63309/125000)⟩, ⟨678, true, (134523/1000000)⟩, ⟨156, true, (268183/1000000)⟩, ⟨356, false, (28447/50000)⟩, ⟨56, true, (189069/1000000)⟩, ⟨478, true, (97773/1000000)⟩, ⟨567, true, (123969/1000000)⟩, ⟨356, true, (441057/1000000)⟩, ⟨56, false, (163383/500000)⟩, ⟨15, true, (39097/125000)⟩, ⟨78, true, (157063/1000000)⟩, ⟨378, true, (178781/1000000)⟩, ⟨278, true, (36037/200000)⟩, ⟨235, true, (341663/1000000)⟩, ⟨235, false, (114623/200000)⟩, ⟨38, true, (205461/500000)⟩, ⟨37, true, (359119/1000000)⟩, ⟨28, true, (89319/250000)⟩, ⟨24, true, (76171/200000)⟩, ⟨127, true, (245829/1000000)⟩, ⟨256, true, (4103/20000)⟩, ⟨345, true, (74197/500000)⟩, ⟨578, true, (96921/1000000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 26, 28, 29, 30, 32, 33, 35, 36, 38, 42, 45, 46, 48, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 67, [10, 22, 34], ⟨58, true, (225099/500000)⟩⟩, ⟨.polynomial 51, [65, 25, 35], ⟨258, true, (185053/500000)⟩⟩, ⟨.polynomial 52, [20, 36, 15], ⟨568, true, (355413/1000000)⟩⟩, ⟨.polynomial 53, [8, 19, 76, 24, 53], ⟨16, true, (128139/1000000)⟩⟩, ⟨.polynomial 69, [77, 35, 8, 67, 53], ⟨267, true, (117949/1000000)⟩⟩, ⟨.polynomial 54, [79, 65, 6, 30, 52], ⟨123, true, (25929/125000)⟩⟩, ⟨.polynomial 8, [8, 67, 33, 39, 54], ⟨358, true, (6111/40000)⟩⟩, ⟨.polynomial 9, [13, 66, 9, 71, 33], ⟨57, true, (49101/250000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (49101/250000)⟩, ⟨358, true, (6111/40000)⟩, ⟨123, true, (25929/125000)⟩, ⟨267, true, (117949/1000000)⟩, ⟨16, true, (128139/1000000)⟩, ⟨568, true, (355413/1000000)⟩, ⟨258, true, (185053/500000)⟩, ⟨58, true, (225099/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 57, [80, 5, 76, 27, 46], ⟨56, true, (190131/1000000)⟩⟩, ⟨.polynomial 57, [81, 6, 77, 28, 29], ⟨368, true, (226681/1000000)⟩⟩, ⟨.polynomial 77, [69, 23, 33, 28, 18], ⟨578, true, (98513/1000000)⟩⟩, ⟨.polynomial 70, [38, 68, 10, 72, 50], ⟨48, true, (2174/15625)⟩⟩, ⟨.polynomial 12, [44, 39, 9, 86, 10, 84, 59], ⟨268, true, (4329/25000)⟩⟩, ⟨.polynomial 13, [38, 83, 72, 43, 77, 16, 57], ⟨237, true, (77909/500000)⟩⟩, ⟨.polynomial 75, [71, 42, 7, 84, 75, 6, 23], ⟨345, true, (37641/250000)⟩⟩, ⟨.polynomial 15, [87, 46, 84, 9, 43, 78, 64], ⟨367, true, (174319/1000000)⟩⟩]
def state50 : List Endpoint := [⟨367, true, (174319/1000000)⟩, ⟨345, true, (37641/250000)⟩, ⟨237, true, (77909/500000)⟩, ⟨268, true, (4329/25000)⟩, ⟨48, true, (2174/15625)⟩, ⟨578, true, (98513/1000000)⟩, ⟨368, true, (226681/1000000)⟩, ⟨56, true, (190131/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 58, [19, 79, 78, 89, 16, 83, 62], ⟨246, true, (195211/1000000)⟩⟩, ⟨.polynomial 17, [19, 80, 77, 90, 38, 84, 63], ⟨256, true, (8231/40000)⟩⟩, ⟨.polynomial 18, [78, 22, 39, 4, 19, 82, 65], ⟨127, true, (123469/500000)⟩⟩, ⟨.polynomial 19, [79, 48, 40, 85, 20, 17, 66], ⟨128, true, (382107/1000000)⟩⟩, ⟨.polynomial 78, [25, 37, 0, 90, 49, 75, 61], ⟨247, true, (4127/31250)⟩⟩, ⟨.polynomial 22, [95, 35, 46, 17, 23, 84, 71], ⟨136, true, (197061/1000000)⟩⟩, ⟨.polynomial 23, [95, 93, 5], ⟨24, true, (381211/1000000)⟩⟩, ⟨.polynomial 61, [96, 14, 5], ⟨25, true, (244453/500000)⟩⟩]
def state51 : List Endpoint := [⟨25, true, (244453/500000)⟩, ⟨24, true, (381211/1000000)⟩, ⟨136, true, (197061/1000000)⟩, ⟨247, true, (4127/31250)⟩, ⟨128, true, (382107/1000000)⟩, ⟨127, true, (123469/500000)⟩, ⟨256, true, (8231/40000)⟩, ⟨246, true, (195211/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨25, true, (244453/500000)⟩, ⟨24, true, (381211/1000000)⟩, ⟨136, true, (197061/1000000)⟩, ⟨247, true, (4127/31250)⟩, ⟨127, true, (123469/500000)⟩, ⟨256, true, (8231/40000)⟩, ⟨367, true, (174319/1000000)⟩, ⟨345, true, (37641/250000)⟩, ⟨237, true, (77909/500000)⟩, ⟨268, true, (4329/25000)⟩, ⟨48, true, (2174/15625)⟩, ⟨578, true, (98513/1000000)⟩, ⟨368, true, (226681/1000000)⟩, ⟨56, true, (190131/1000000)⟩, ⟨57, true, (49101/250000)⟩, ⟨358, true, (6111/40000)⟩, ⟨267, true, (117949/1000000)⟩, ⟨16, true, (128139/1000000)⟩, ⟨14, true, (527381/1000000)⟩, ⟨34, true, (216777/500000)⟩, ⟨157, true, (34079/250000)⟩, ⟨37, false, (36059/62500)⟩, ⟨27, false, (63309/125000)⟩, ⟨678, true, (134523/1000000)⟩, ⟨356, false, (28447/50000)⟩, ⟨567, true, (123969/1000000)⟩, ⟨356, true, (441057/1000000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 24, 27, 31, 35, 36, 37, 39, 42, 43, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 62, [65, 17, 55], ⟨12, true, (314139/1000000)⟩⟩, ⟨.polynomial 71, [66, 62, 17], ⟨27, true, (303949/1000000)⟩⟩, ⟨.polynomial 24, [67, 62, 11], ⟨28, true, (8979/25000)⟩⟩, ⟨.polynomial 72, [67, 16, 29], ⟨35, true, (181047/250000)⟩⟩, ⟨.polynomial 27, [68, 65, 10], ⟨37, true, (360319/1000000)⟩⟩, ⟨.polynomial 28, [69, 65, 17], ⟨38, true, (412681/1000000)⟩⟩, ⟨.polynomial 63, [33, 11, 30], ⟨235, false, (571933/1000000)⟩⟩, ⟨.polynomial 30, [15, 63, 58], ⟨235, true, (170909/500000)⟩⟩]
def state52 : List Endpoint := [⟨235, true, (170909/500000)⟩, ⟨235, false, (571933/1000000)⟩, ⟨38, true, (412681/1000000)⟩, ⟨37, true, (360319/1000000)⟩, ⟨35, true, (181047/250000)⟩, ⟨28, true, (8979/25000)⟩, ⟨27, true, (303949/1000000)⟩, ⟨12, true, (314139/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 79, [33, 19, 31], ⟨568, true, (71401/200000)⟩⟩, ⟨.polynomial 73, [6, 31], ⟨278, true, (36269/200000)⟩⟩, ⟨.polynomial 76, [4, 31], ⟨378, true, (8997/50000)⟩⟩, ⟨.polynomial 32, [6, 48], ⟨78, true, (39397/250000)⟩⟩, ⟨.polynomial 33, [4, 44], ⟨234, true, (55633/500000)⟩⟩, ⟨.polynomial 34, [12], ⟨15, true, (314139/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [56, 19, 27, 79, 13, 0], ⟨16, true, (64451/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [56, 70, 0, 80, 57, 1], ⟨56, false, (326473/1000000)⟩⟩]
def state53 : List Endpoint := [⟨56, false, (326473/1000000)⟩, ⟨16, true, (64451/500000)⟩, ⟨15, true, (314139/1000000)⟩, ⟨234, true, (55633/500000)⟩, ⟨78, true, (39397/250000)⟩, ⟨378, true, (8997/50000)⟩, ⟨278, true, (36269/200000)⟩, ⟨568, true, (71401/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [57, 71, 1, 81, 14, 20], ⟨267, true, (1847/15625)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [58, 72, 2, 82, 36, 4, 71], ⟨346, true, (123809/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [59, 73, 3, 83, 14, 10, 70], ⟨356, true, (44159/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [60, 74, 4, 84, 33, 75, 39], ⟨567, true, (124483/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 1, 33, 84, 30, 73, 69], ⟨468, true, (116243/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [60, 72, 35, 16, 31, 74, 70], ⟨478, true, (19579/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [59, 34, 82, 86, 61, 37], ⟨356, false, (56857/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [60, 35, 83, 87, 9, 75, 67], ⟨156, true, (269147/1000000)⟩⟩]
def state54 : List Endpoint := [⟨156, true, (269147/1000000)⟩, ⟨356, false, (56857/100000)⟩, ⟨478, true, (19579/200000)⟩, ⟨468, true, (116243/1000000)⟩, ⟨567, true, (124483/1000000)⟩, ⟨356, true, (44159/100000)⟩, ⟨346, true, (123809/500000)⟩, ⟨267, true, (1847/15625)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [60, 74, 38, 86, 84, 3, 15], ⟨678, true, (135199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [18, 76, 81, 33, 54, 67], ⟨27, false, (506093/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [19, 77, 82, 34, 92, 65], ⟨37, false, (23053/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [20, 78, 83, 35, 27, 23], ⟨57, true, (24657/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [60, 78, 84, 31, 27, 46, 14], ⟨17, true, (2143/6250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 9, 35, 80, 23, 63, 89], ⟨78, false, (435663/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 10, 36, 81, 7], ⟨367, false, (351087/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 11, 37, 82, 83, 7], ⟨157, true, (68473/500000)⟩⟩]
def state55 : List Endpoint := [⟨157, true, (68473/500000)⟩, ⟨367, false, (351087/1000000)⟩, ⟨78, false, (435663/1000000)⟩, ⟨17, true, (2143/6250)⟩, ⟨57, true, (24657/125000)⟩, ⟨37, false, (23053/40000)⟩, ⟨27, false, (506093/1000000)⟩, ⟨678, true, (135199/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 42, [97, 17, 87], ⟨12, true, (157451/500000)⟩⟩, ⟨.polynomial 43, [98, 94, 16], ⟨27, true, (19013/62500)⟩⟩, ⟨.polynomial 45, [98, 97, 16], ⟨34, true, (216809/500000)⟩⟩, ⟨.polynomial 66, [99, 48, 16], ⟨35, true, (724721/1000000)⟩⟩, ⟨.polynomial 46, [100, 21, 38], ⟨13, true, (418963/1000000)⟩⟩, ⟨.polynomial 49, [99, 8, 84], ⟨14, true, (6611/12500)⟩⟩, ⟨.polynomial 67, [10, 26, 49], ⟨58, true, (453357/1000000)⟩⟩, ⟨.polynomial 51, [95, 29, 50], ⟨258, true, (186429/500000)⟩⟩]
def state56 : List Endpoint := [⟨258, true, (186429/500000)⟩, ⟨58, true, (453357/1000000)⟩, ⟨14, true, (6611/12500)⟩, ⟨13, true, (418963/1000000)⟩, ⟨35, true, (724721/1000000)⟩, ⟨34, true, (216809/500000)⟩, ⟨27, true, (19013/62500)⟩, ⟨12, true, (157451/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨258, true, (186429/500000)⟩, ⟨58, true, (453357/1000000)⟩, ⟨14, true, (6611/12500)⟩, ⟨13, true, (418963/1000000)⟩, ⟨35, true, (724721/1000000)⟩, ⟨34, true, (216809/500000)⟩, ⟨27, true, (19013/62500)⟩, ⟨12, true, (157451/500000)⟩, ⟨157, true, (68473/500000)⟩, ⟨367, false, (351087/1000000)⟩, ⟨78, false, (435663/1000000)⟩, ⟨37, false, (23053/40000)⟩, ⟨27, false, (506093/1000000)⟩, ⟨678, true, (135199/1000000)⟩, ⟨156, true, (269147/1000000)⟩, ⟨356, false, (56857/100000)⟩, ⟨478, true, (19579/200000)⟩, ⟨567, true, (124483/1000000)⟩, ⟨356, true, (44159/100000)⟩, ⟨56, false, (326473/1000000)⟩, ⟨15, true, (314139/1000000)⟩, ⟨378, true, (8997/50000)⟩, ⟨235, true, (170909/500000)⟩, ⟨235, false, (571933/1000000)⟩, ⟨38, true, (412681/1000000)⟩, ⟨37, true, (360319/1000000)⟩, ⟨28, true, (8979/25000)⟩, ⟨25, true, (244453/500000)⟩, ⟨24, true, (381211/1000000)⟩, ⟨127, true, (123469/500000)⟩, ⟨256, true, (8231/40000)⟩, ⟨345, true, (37641/250000)⟩, ⟨578, true, (98513/1000000)⟩, ⟨56, true, (190131/1000000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 20, 21, 24, 26, 29, 32, 33, 34, 35, 37, 40, 41, 44, 45, 47, 51, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 52, [17, 32, 13], ⟨568, true, (71639/200000)⟩⟩, ⟨.polynomial 53, [8, 34, 73, 21, 50], ⟨16, true, (16139/125000)⟩⟩, ⟨.polynomial 69, [74, 31, 8, 64, 50], ⟨267, true, (14783/125000)⟩⟩, ⟨.polynomial 54, [76, 62, 6, 25, 49], ⟨123, true, (208421/1000000)⟩⟩, ⟨.polynomial 8, [8, 64, 28, 35, 51], ⟨358, true, (15433/100000)⟩⟩, ⟨.polynomial 9, [32, 63, 9, 68, 28], ⟨57, true, (197343/1000000)⟩⟩, ⟨.polynomial 57, [77, 5, 73, 24, 43], ⟨56, true, (95461/500000)⟩⟩, ⟨.polynomial 57, [78, 6, 74, 25, 26], ⟨368, true, (56957/250000)⟩⟩]
def state57 : List Endpoint := [⟨368, true, (56957/250000)⟩, ⟨56, true, (95461/500000)⟩, ⟨57, true, (197343/1000000)⟩, ⟨358, true, (15433/100000)⟩, ⟨123, true, (208421/1000000)⟩, ⟨267, true, (14783/125000)⟩, ⟨16, true, (16139/125000)⟩, ⟨568, true, (71639/200000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 77, [66, 21, 29, 25, 17], ⟨578, true, (99613/1000000)⟩⟩, ⟨.polynomial 70, [33, 65, 10, 69, 47], ⟨48, true, (13993/100000)⟩⟩, ⟨.polynomial 12, [40, 34, 9, 83, 10, 81, 56], ⟨268, true, (174453/1000000)⟩⟩, ⟨.polynomial 13, [33, 80, 69, 39, 74, 16, 54], ⟨237, true, (31179/200000)⟩⟩, ⟨.polynomial 75, [68, 37, 7, 81, 72, 6, 22], ⟨345, true, (151987/1000000)⟩⟩, ⟨.polynomial 15, [84, 42, 81, 9, 38, 75, 61], ⟨367, true, (175027/1000000)⟩⟩, ⟨.polynomial 58, [19, 76, 75, 86, 16, 80, 59], ⟨246, true, (24429/125000)⟩⟩, ⟨.polynomial 17, [19, 77, 74, 87, 35, 81, 60], ⟨256, true, (12887/62500)⟩⟩]
def state58 : List Endpoint := [⟨256, true, (12887/62500)⟩, ⟨246, true, (24429/125000)⟩, ⟨367, true, (175027/1000000)⟩, ⟨345, true, (151987/1000000)⟩, ⟨237, true, (31179/200000)⟩, ⟨268, true, (174453/1000000)⟩, ⟨48, true, (13993/100000)⟩, ⟨578, true, (99613/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 18, [75, 22, 36, 4, 19, 79, 62], ⟨127, true, (247631/1000000)⟩⟩, ⟨.polynomial 19, [76, 43, 37, 82, 20, 17, 63], ⟨128, true, (38547/100000)⟩⟩, ⟨.polynomial 78, [25, 34, 0, 87, 44, 72, 58], ⟨247, true, (132907/1000000)⟩⟩, ⟨.polynomial 22, [92, 33, 41, 17, 23, 81, 68], ⟨136, true, (49479/250000)⟩⟩, ⟨.polynomial 23, [92, 90, 5], ⟨24, true, (47679/125000)⟩⟩, ⟨.polynomial 61, [93, 14, 5], ⟨25, true, (245057/500000)⟩⟩, ⟨.polynomial 62, [94, 20, 84], ⟨12, true, (39389/125000)⟩⟩, ⟨.polynomial 71, [95, 91, 20], ⟨27, true, (38033/125000)⟩⟩]
def state59 : List Endpoint := [⟨27, true, (38033/125000)⟩, ⟨12, true, (39389/125000)⟩, ⟨25, true, (245057/500000)⟩, ⟨24, true, (47679/125000)⟩, ⟨136, true, (49479/250000)⟩, ⟨247, true, (132907/1000000)⟩, ⟨128, true, (38547/100000)⟩, ⟨127, true, (247631/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 24, [96, 91, 13], ⟨28, true, (360453/1000000)⟩⟩, ⟨.polynomial 72, [96, 18, 43], ⟨35, true, (90689/125000)⟩⟩, ⟨.polynomial 27, [97, 94, 12], ⟨37, true, (361027/1000000)⟩⟩, ⟨.polynomial 28, [98, 94, 19], ⟨38, true, (103457/250000)⟩⟩, ⟨.polynomial 63, [62, 12, 43], ⟨235, false, (285573/500000)⟩⟩, ⟨.polynomial 30, [17, 92, 87], ⟨235, true, (68379/200000)⟩⟩, ⟨.polynomial 79, [47, 21, 43], ⟨568, true, (71859/200000)⟩⟩, ⟨.polynomial 73, [6, 43], ⟨278, true, (182131/1000000)⟩⟩]
def state60 : List Endpoint := [⟨278, true, (182131/1000000)⟩, ⟨568, true, (71859/200000)⟩, ⟨235, true, (68379/200000)⟩, ⟨235, false, (285573/500000)⟩, ⟨38, true, (103457/250000)⟩, ⟨37, true, (361027/1000000)⟩, ⟨35, true, (90689/125000)⟩, ⟨28, true, (360453/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨278, true, (182131/1000000)⟩, ⟨568, true, (71859/200000)⟩, ⟨235, true, (68379/200000)⟩, ⟨235, false, (285573/500000)⟩, ⟨38, true, (103457/250000)⟩, ⟨37, true, (361027/1000000)⟩, ⟨35, true, (90689/125000)⟩, ⟨28, true, (360453/1000000)⟩, ⟨27, true, (38033/125000)⟩, ⟨12, true, (39389/125000)⟩, ⟨25, true, (245057/500000)⟩, ⟨24, true, (47679/125000)⟩, ⟨136, true, (49479/250000)⟩, ⟨247, true, (132907/1000000)⟩, ⟨127, true, (247631/1000000)⟩, ⟨256, true, (12887/62500)⟩, ⟨367, true, (175027/1000000)⟩, ⟨345, true, (151987/1000000)⟩, ⟨237, true, (31179/200000)⟩, ⟨48, true, (13993/100000)⟩, ⟨578, true, (99613/1000000)⟩, ⟨368, true, (56957/250000)⟩, ⟨56, true, (95461/500000)⟩, ⟨57, true, (197343/1000000)⟩, ⟨358, true, (15433/100000)⟩, ⟨14, true, (6611/12500)⟩, ⟨34, true, (216809/500000)⟩, ⟨157, true, (68473/500000)⟩, ⟨37, false, (23053/40000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 24, 25, 26, 27, 34, 37, 40, 43, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 76, [4, 28], ⟨378, true, (18069/100000)⟩⟩, ⟨.polynomial 32, [6, 40], ⟨78, true, (78949/500000)⟩⟩, ⟨.polynomial 33, [4, 36], ⟨234, true, (111291/1000000)⟩⟩, ⟨.polynomial 34, [12], ⟨15, true, (39389/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [48, 19, 26, 71, 13, 0], ⟨16, true, (64831/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [48, 62, 0, 72, 49, 1], ⟨56, false, (65253/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [49, 63, 1, 73, 14, 20], ⟨267, true, (4737/40000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [50, 64, 2, 74, 33, 4, 63], ⟨346, true, (123823/500000)⟩⟩]
def state61 : List Endpoint := [⟨346, true, (123823/500000)⟩, ⟨267, true, (4737/40000)⟩, ⟨56, false, (65253/200000)⟩, ⟨16, true, (64831/500000)⟩, ⟨15, true, (39389/125000)⟩, ⟨234, true, (111291/1000000)⟩, ⟨78, true, (78949/500000)⟩, ⟨378, true, (18069/100000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [51, 65, 3, 75, 14, 10, 62], ⟨356, true, (441919/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [52, 66, 4, 76, 32, 67, 36], ⟨567, true, (124819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 1, 32, 76, 29, 65, 61], ⟨468, true, (116661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [52, 64, 34, 16, 30, 66, 62], ⟨478, true, (97979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [51, 33, 74, 78, 53, 36], ⟨356, false, (284159/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [52, 34, 75, 79, 9, 67, 59], ⟨156, true, (134907/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [52, 66, 37, 78, 76, 3, 15], ⟨678, true, (135659/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [18, 68, 73, 33, 46, 59], ⟨27, false, (505839/1000000)⟩⟩]
def state62 : List Endpoint := [⟨27, false, (505839/1000000)⟩, ⟨678, true, (135659/1000000)⟩, ⟨156, true, (134907/500000)⟩, ⟨356, false, (284159/500000)⟩, ⟨478, true, (97979/1000000)⟩, ⟨468, true, (116661/1000000)⟩, ⟨567, true, (124819/1000000)⟩, ⟨356, true, (441919/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [19, 69, 74, 34, 84, 57], ⟨37, false, (575911/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [20, 70, 75, 35, 27, 23], ⟨57, true, (197941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [52, 70, 76, 31, 27, 43, 14], ⟨17, true, (85981/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 9, 35, 72, 23, 55, 81], ⟨78, false, (217227/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 10, 36, 73, 7], ⟨367, false, (350499/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 11, 37, 74, 75, 7], ⟨157, true, (137367/1000000)⟩⟩, ⟨.polynomial 42, [89, 17, 79], ⟨12, true, (157831/500000)⟩⟩, ⟨.polynomial 43, [90, 86, 16], ⟨27, true, (12177/40000)⟩⟩]
def state63 : List Endpoint := [⟨27, true, (12177/40000)⟩, ⟨12, true, (157831/500000)⟩, ⟨157, true, (137367/1000000)⟩, ⟨367, false, (350499/1000000)⟩, ⟨78, false, (217227/500000)⟩, ⟨17, true, (85981/250000)⟩, ⟨57, true, (197941/1000000)⟩, ⟨37, false, (575911/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 45, [90, 89, 16], ⟨34, true, (216823/500000)⟩⟩, ⟨.polynomial 66, [91, 47, 16], ⟨35, true, (725841/1000000)⟩⟩, ⟨.polynomial 46, [92, 21, 38], ⟨13, true, (210289/500000)⟩⟩, ⟨.polynomial 49, [91, 8, 76], ⟨14, true, (132481/250000)⟩⟩, ⟨.polynomial 67, [10, 26, 48], ⟨58, true, (113863/250000)⟩⟩, ⟨.polynomial 51, [87, 29, 49], ⟨258, true, (46843/125000)⟩⟩, ⟨.polynomial 52, [20, 50, 15], ⟨568, true, (360091/1000000)⟩⟩, ⟨.polynomial 53, [8, 53, 98, 27, 75], ⟨16, true, (64907/500000)⟩⟩]
def state64 : List Endpoint := [⟨16, true, (64907/500000)⟩, ⟨568, true, (360091/1000000)⟩, ⟨258, true, (46843/125000)⟩, ⟨58, true, (113863/250000)⟩, ⟨14, true, (132481/250000)⟩, ⟨13, true, (210289/500000)⟩, ⟨35, true, (725841/1000000)⟩, ⟨34, true, (216823/500000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 69, [99, 46, 8, 89, 75], ⟨267, true, (118459/1000000)⟩⟩, ⟨.polynomial 54, [101, 87, 6, 35, 74], ⟨123, true, (3267/15625)⟩⟩, ⟨.polynomial 8, [8, 89, 38, 51, 76], ⟨358, true, (155361/1000000)⟩⟩, ⟨.polynomial 9, [45, 88, 9, 93, 38], ⟨57, true, (98997/500000)⟩⟩, ⟨.polynomial 57, [102, 5, 98, 27, 68], ⟨56, true, (191453/1000000)⟩⟩, ⟨.polynomial 57, [103, 6, 99, 28, 31], ⟨368, true, (3572/15625)⟩⟩, ⟨.polynomial 77, [91, 23, 37, 28, 17], ⟨578, true, (50171/500000)⟩⟩, ⟨.polynomial 70, [43, 90, 10, 94, 72], ⟨48, true, (70227/500000)⟩⟩]
def state65 : List Endpoint := [⟨48, true, (70227/500000)⟩, ⟨578, true, (50171/500000)⟩, ⟨368, true, (3572/15625)⟩, ⟨56, true, (191453/1000000)⟩, ⟨57, true, (98997/500000)⟩, ⟨358, true, (155361/1000000)⟩, ⟨123, true, (3267/15625)⟩, ⟨267, true, (118459/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨48, true, (70227/500000)⟩, ⟨578, true, (50171/500000)⟩, ⟨368, true, (3572/15625)⟩, ⟨56, true, (191453/1000000)⟩, ⟨57, true, (98997/500000)⟩, ⟨358, true, (155361/1000000)⟩, ⟨123, true, (3267/15625)⟩, ⟨267, true, (118459/1000000)⟩, ⟨16, true, (64907/500000)⟩, ⟨568, true, (360091/1000000)⟩, ⟨258, true, (46843/125000)⟩, ⟨14, true, (132481/250000)⟩, ⟨13, true, (210289/500000)⟩, ⟨35, true, (725841/1000000)⟩, ⟨34, true, (216823/500000)⟩, ⟨27, true, (12177/40000)⟩, ⟨12, true, (157831/500000)⟩, ⟨157, true, (137367/1000000)⟩, ⟨78, false, (217227/500000)⟩, ⟨17, true, (85981/250000)⟩, ⟨37, false, (575911/1000000)⟩, ⟨27, false, (505839/1000000)⟩, ⟨678, true, (135659/1000000)⟩, ⟨156, true, (134907/500000)⟩, ⟨356, false, (284159/500000)⟩, ⟨478, true, (97979/1000000)⟩, ⟨567, true, (124819/1000000)⟩, ⟨356, true, (441919/1000000)⟩, ⟨15, true, (39389/125000)⟩, ⟨235, true, (68379/200000)⟩, ⟨38, true, (103457/250000)⟩, ⟨37, true, (361027/1000000)⟩, ⟨28, true, (360453/1000000)⟩, ⟨24, true, (47679/125000)⟩, ⟨127, true, (247631/1000000)⟩, ⟨256, true, (12887/62500)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 30, 31, 36, 42, 44, 45, 47, 51, 54, 55, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 12, [35, 30, 9, 74, 10, 72, 47], ⟨268, true, (4383/25000)⟩⟩, ⟨.polynomial 13, [30, 71, 60, 34, 65, 15, 45], ⟨237, true, (155939/1000000)⟩⟩, ⟨.polynomial 75, [59, 33, 7, 72, 63, 6, 20], ⟨345, true, (152921/1000000)⟩⟩, ⟨.polynomial 15, [75, 37, 72, 9, 34, 66, 52], ⟨367, true, (175471/1000000)⟩⟩, ⟨.polynomial 58, [18, 67, 66, 77, 15, 71, 50], ⟨246, true, (195583/1000000)⟩⟩, ⟨.polynomial 17, [18, 68, 65, 78, 33, 72, 51], ⟨256, true, (206487/1000000)⟩⟩, ⟨.polynomial 18, [66, 21, 34, 4, 18, 70, 53], ⟨127, true, (7753/31250)⟩⟩, ⟨.polynomial 19, [67, 39, 35, 73, 19, 17, 54], ⟨128, true, (387791/1000000)⟩⟩]
def state66 : List Endpoint := [⟨128, true, (387791/1000000)⟩, ⟨127, true, (7753/31250)⟩, ⟨256, true, (206487/1000000)⟩, ⟨246, true, (195583/1000000)⟩, ⟨367, true, (175471/1000000)⟩, ⟨345, true, (152921/1000000)⟩, ⟨237, true, (155939/1000000)⟩, ⟨268, true, (4383/25000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 78, [24, 33, 0, 78, 40, 63, 49], ⟨247, true, (8343/62500)⟩⟩, ⟨.polynomial 60, [22, 34, 14, 79, 39, 67, 51], ⟨347, true, (141531/1000000)⟩⟩, ⟨.polynomial 22, [84, 33, 39, 18, 23, 73, 60], ⟨136, true, (198519/1000000)⟩⟩, ⟨.polynomial 23, [84, 82, 6], ⟨24, true, (381583/1000000)⟩⟩, ⟨.polynomial 61, [85, 15, 6], ⟨25, true, (24547/50000)⟩⟩, ⟨.polynomial 62, [86, 21, 76], ⟨12, true, (157907/500000)⟩⟩, ⟨.polynomial 71, [87, 83, 21], ⟨27, true, (304459/1000000)⟩⟩, ⟨.polynomial 24, [88, 83, 14], ⟨28, true, (9033/25000)⟩⟩]
def state67 : List Endpoint := [⟨28, true, (9033/25000)⟩, ⟨27, true, (304459/1000000)⟩, ⟨12, true, (157907/500000)⟩, ⟨25, true, (24547/50000)⟩, ⟨24, true, (381583/1000000)⟩, ⟨136, true, (198519/1000000)⟩, ⟨347, true, (141531/1000000)⟩, ⟨247, true, (8343/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 72, [88, 19, 43], ⟨35, true, (181593/250000)⟩⟩, ⟨.polynomial 27, [89, 86, 13], ⟨37, true, (361471/1000000)⟩⟩, ⟨.polynomial 28, [90, 86, 20], ⟨38, true, (25913/62500)⟩⟩, ⟨.polynomial 63, [55, 13, 43], ⟨235, false, (570599/1000000)⟩⟩, ⟨.polynomial 30, [18, 84, 79], ⟨235, true, (341939/1000000)⟩⟩, ⟨.polynomial 79, [47, 22, 43], ⟨568, true, (18041/50000)⟩⟩, ⟨.polynomial 73, [6, 43], ⟨278, true, (182659/1000000)⟩⟩, ⟨.polynomial 76, [4, 43], ⟨378, true, (181199/1000000)⟩⟩]
def state68 : List Endpoint := [⟨378, true, (181199/1000000)⟩, ⟨278, true, (182659/1000000)⟩, ⟨568, true, (18041/50000)⟩, ⟨235, true, (341939/1000000)⟩, ⟨235, false, (570599/1000000)⟩, ⟨38, true, (25913/62500)⟩, ⟨37, true, (361471/1000000)⟩, ⟨35, true, (181593/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 32, [6, 69], ⟨78, true, (39523/250000)⟩⟩, ⟨.polynomial 80, [44, 62], ⟨79, true, (65053/250000)⟩⟩, ⟨.polynomial 33, [5, 66], ⟨234, true, (22261/200000)⟩⟩, ⟨.polynomial 34, [13], ⟨15, true, (157907/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [78, 22, 31, 101, 14, 0], ⟨16, true, (65097/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [78, 92, 0, 102, 79, 1], ⟨56, false, (163057/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [79, 93, 1, 103, 15, 23], ⟨267, true, (59283/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [80, 94, 2, 104, 45, 4, 93], ⟨346, true, (12383/50000)⟩⟩]
def state69 : List Endpoint := [⟨346, true, (12383/50000)⟩, ⟨267, true, (59283/500000)⟩, ⟨56, false, (163057/500000)⟩, ⟨16, true, (65097/500000)⟩, ⟨15, true, (157907/500000)⟩, ⟨234, true, (22261/200000)⟩, ⟨79, true, (65053/250000)⟩, ⟨78, true, (39523/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨346, true, (12383/50000)⟩, ⟨267, true, (59283/500000)⟩, ⟨56, false, (163057/500000)⟩, ⟨16, true, (65097/500000)⟩, ⟨15, true, (157907/500000)⟩, ⟨79, true, (65053/250000)⟩, ⟨78, true, (39523/250000)⟩, ⟨378, true, (181199/1000000)⟩, ⟨278, true, (182659/1000000)⟩, ⟨568, true, (18041/50000)⟩, ⟨235, true, (341939/1000000)⟩, ⟨235, false, (570599/1000000)⟩, ⟨38, true, (25913/62500)⟩, ⟨37, true, (361471/1000000)⟩, ⟨35, true, (181593/250000)⟩, ⟨28, true, (9033/25000)⟩, ⟨12, true, (157907/500000)⟩, ⟨25, true, (24547/50000)⟩, ⟨24, true, (381583/1000000)⟩, ⟨136, true, (198519/1000000)⟩, ⟨347, true, (141531/1000000)⟩, ⟨247, true, (8343/62500)⟩, ⟨127, true, (7753/31250)⟩, ⟨256, true, (206487/1000000)⟩, ⟨367, true, (175471/1000000)⟩, ⟨345, true, (152921/1000000)⟩, ⟨237, true, (155939/1000000)⟩, ⟨48, true, (70227/500000)⟩, ⟨578, true, (50171/500000)⟩, ⟨368, true, (3572/15625)⟩, ⟨56, true, (191453/1000000)⟩, ⟨57, true, (98997/500000)⟩, ⟨358, true, (155361/1000000)⟩, ⟨14, true, (132481/250000)⟩, ⟨157, true, (137367/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 28, 29, 30, 32, 33, 34, 35, 36, 37, 43, 49, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [47, 60, 3, 70, 14, 10, 58], ⟨356, true, (27633/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [48, 61, 4, 71, 32, 62, 35], ⟨567, true, (125049/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 1, 32, 71, 29, 61, 57], ⟨468, true, (116937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [48, 60, 34, 16, 30, 62, 58], ⟨478, true, (19607/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [47, 33, 69, 73, 49, 36], ⟨356, false, (71019/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [48, 34, 70, 74, 72, 25, 1], ⟨467, true, (50827/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [49, 35, 71, 75, 10, 64, 56], ⟨156, true, (135143/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [49, 63, 38, 74, 72, 4, 16], ⟨678, true, (67983/500000)⟩⟩]
def state70 : List Endpoint := [⟨678, true, (67983/500000)⟩, ⟨156, true, (135143/500000)⟩, ⟨467, true, (50827/500000)⟩, ⟨356, false, (71019/125000)⟩, ⟨478, true, (19607/200000)⟩, ⟨468, true, (116937/1000000)⟩, ⟨567, true, (125049/1000000)⟩, ⟨356, true, (27633/62500)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [19, 65, 69, 34, 79, 53], ⟨37, false, (575623/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [20, 66, 70, 35, 26, 23], ⟨57, true, (39681/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [48, 66, 71, 31, 26, 43, 14], ⟨17, true, (10771/31250)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [6, 9, 35, 68, 6], ⟨367, false, (350103/1000000)⟩⟩, ⟨.polynomial 42, [82, 15, 72], ⟨12, true, (158097/500000)⟩⟩, ⟨.polynomial 43, [83, 79, 14], ⟨27, true, (152283/500000)⟩⟩, ⟨.polynomial 45, [83, 82, 14], ⟨34, true, (21683/50000)⟩⟩, ⟨.polynomial 66, [84, 45, 14], ⟨35, true, (726581/1000000)⟩⟩]
def state71 : List Endpoint := [⟨35, true, (726581/1000000)⟩, ⟨34, true, (21683/50000)⟩, ⟨27, true, (152283/500000)⟩, ⟨12, true, (158097/500000)⟩, ⟨367, false, (350103/1000000)⟩, ⟨17, true, (10771/31250)⟩, ⟨57, true, (39681/200000)⟩, ⟨37, false, (575623/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 46, [85, 19, 35], ⟨13, true, (421713/1000000)⟩⟩, ⟨.polynomial 49, [84, 6, 70], ⟨14, true, (33167/62500)⟩⟩, ⟨.polynomial 81, [85, 23, 69], ⟨49, true, (111553/250000)⟩⟩, ⟨.polynomial 67, [9, 25, 47], ⟨58, true, (456839/1000000)⟩⟩, ⟨.polynomial 51, [81, 28, 48], ⟨258, true, (376001/1000000)⟩⟩, ⟨.polynomial 68, [77, 15, 19], ⟨456, true, (319703/1000000)⟩⟩, ⟨.polynomial 52, [20, 50, 14], ⟨568, true, (361357/1000000)⟩⟩, ⟨.polynomial 53, [10, 53, 93, 27, 71], ⟨16, true, (130299/1000000)⟩⟩]
def state72 : List Endpoint := [⟨16, true, (130299/1000000)⟩, ⟨568, true, (361357/1000000)⟩, ⟨456, true, (319703/1000000)⟩, ⟨258, true, (376001/1000000)⟩, ⟨58, true, (456839/1000000)⟩, ⟨49, true, (111553/250000)⟩, ⟨14, true, (33167/62500)⟩, ⟨13, true, (421713/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 69, [94, 46, 10, 84, 71], ⟨267, true, (118589/1000000)⟩⟩, ⟨.polynomial 54, [96, 83, 8, 35, 70], ⟨123, true, (209551/1000000)⟩⟩, ⟨.polynomial 8, [10, 85, 38, 51, 72], ⟨358, true, (78023/500000)⟩⟩, ⟨.polynomial 9, [44, 84, 11, 88, 38], ⟨57, true, (198439/1000000)⟩⟩, ⟨.polynomial 57, [97, 5, 93, 27, 64], ⟨56, true, (38361/200000)⟩⟩, ⟨.polynomial 57, [98, 6, 94, 28, 31], ⟨368, true, (114567/500000)⟩⟩, ⟨.polynomial 77, [87, 22, 37, 28, 18], ⟨578, true, (100837/1000000)⟩⟩, ⟨.polynomial 70, [43, 86, 11, 90, 68], ⟨48, true, (35201/250000)⟩⟩]
def state73 : List Endpoint := [⟨48, true, (35201/250000)⟩, ⟨578, true, (100837/1000000)⟩, ⟨368, true, (114567/500000)⟩, ⟨56, true, (38361/200000)⟩, ⟨57, true, (198439/1000000)⟩, ⟨358, true, (78023/500000)⟩, ⟨123, true, (209551/1000000)⟩, ⟨267, true, (118589/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def kept74 : List Endpoint := [⟨48, true, (35201/250000)⟩, ⟨578, true, (100837/1000000)⟩, ⟨368, true, (114567/500000)⟩, ⟨56, true, (38361/200000)⟩, ⟨57, true, (198439/1000000)⟩, ⟨358, true, (78023/500000)⟩, ⟨123, true, (209551/1000000)⟩, ⟨267, true, (118589/1000000)⟩, ⟨16, true, (130299/1000000)⟩, ⟨568, true, (361357/1000000)⟩, ⟨456, true, (319703/1000000)⟩, ⟨258, true, (376001/1000000)⟩, ⟨49, true, (111553/250000)⟩, ⟨14, true, (33167/62500)⟩, ⟨13, true, (421713/1000000)⟩, ⟨35, true, (726581/1000000)⟩, ⟨34, true, (21683/50000)⟩, ⟨12, true, (158097/500000)⟩, ⟨17, true, (10771/31250)⟩, ⟨37, false, (575623/1000000)⟩, ⟨678, true, (67983/500000)⟩, ⟨156, true, (135143/500000)⟩, ⟨478, true, (19607/200000)⟩, ⟨567, true, (125049/1000000)⟩, ⟨356, true, (27633/62500)⟩, ⟨15, true, (157907/500000)⟩, ⟨78, true, (39523/250000)⟩, ⟨235, true, (341939/1000000)⟩, ⟨38, true, (25913/62500)⟩, ⟨37, true, (361471/1000000)⟩, ⟨28, true, (9033/25000)⟩, ⟨24, true, (381583/1000000)⟩, ⟨127, true, (7753/31250)⟩, ⟨256, true, (206487/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked74 : references state73 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 21, 23, 24, 25, 28, 30, 31, 36, 38, 42, 44, 45, 47, 50, 54, 55, 67, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103] = some kept74 := by decide +kernel

def steps74 : List Step := [⟨.polynomial 12, [33, 28, 9, 64, 11, 62, 42], ⟨268, true, (175911/1000000)⟩⟩, ⟨.polynomial 13, [28, 62, 52, 32, 56, 17, 40], ⟨237, true, (2437/15625)⟩⟩, ⟨.polynomial 15, [64, 34, 62, 8, 31, 56, 45], ⟨367, true, (35153/200000)⟩⟩, ⟨.polynomial 17, [18, 57, 55, 66, 28, 61, 44], ⟨256, true, (20669/100000)⟩⟩, ⟨.polynomial 19, [56, 34, 29, 61, 18, 15, 46], ⟨128, true, (6084/15625)⟩⟩, ⟨.polynomial 78, [22, 27, 0, 66, 35, 52, 41], ⟨247, true, (133883/1000000)⟩⟩, ⟨.polynomial 60, [21, 28, 11, 67, 34, 56, 43], ⟨347, true, (17727/125000)⟩⟩, ⟨.polynomial 22, [71, 28, 34, 15, 22, 61, 51], ⟨136, true, (198931/1000000)⟩⟩]
def state74 : List Endpoint := [⟨136, true, (198931/1000000)⟩, ⟨347, true, (17727/125000)⟩, ⟨247, true, (133883/1000000)⟩, ⟨128, true, (6084/15625)⟩, ⟨256, true, (20669/100000)⟩, ⟨367, true, (35153/200000)⟩, ⟨237, true, (2437/15625)⟩, ⟨268, true, (175911/1000000)⟩] ++ kept74
theorem checked74 : replayWithCorners facts clauses kept74 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 62, [71, 16, 62], ⟨12, true, (316299/1000000)⟩⟩, ⟨.polynomial 71, [72, 69, 16], ⟨27, true, (304589/1000000)⟩⟩, ⟨.polynomial 24, [73, 69, 9], ⟨28, true, (361911/1000000)⟩⟩, ⟨.polynomial 72, [73, 14, 35], ⟨35, true, (726933/1000000)⟩⟩, ⟨.polynomial 27, [74, 72, 9], ⟨37, true, (72353/200000)⟩⟩, ⟨.polynomial 28, [75, 72, 15], ⟨38, true, (207567/500000)⟩⟩, ⟨.polynomial 82, [39, 48, 59], ⟨59, true, (79907/500000)⟩⟩, ⟨.polynomial 29, [19, 41, 16], ⟨58, true, (57171/125000)⟩⟩]
def state75 : List Endpoint := [⟨58, true, (57171/125000)⟩, ⟨59, true, (79907/500000)⟩, ⟨38, true, (207567/500000)⟩, ⟨37, true, (72353/200000)⟩, ⟨35, true, (726933/1000000)⟩, ⟨28, true, (361911/1000000)⟩, ⟨27, true, (304589/1000000)⟩, ⟨12, true, (316299/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 30, [14, 71, 67], ⟨235, true, (21373/62500)⟩⟩, ⟨.polynomial 64, [11, 72, 67], ⟨245, true, (319883/1000000)⟩⟩, ⟨.polynomial 79, [41, 19, 38], ⟨568, true, (90463/250000)⟩⟩, ⟨.polynomial 76, [5, 38], ⟨378, true, (36309/200000)⟩⟩, ⟨.polynomial 34, [11], ⟨15, true, (316299/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [65, 17, 24, 84, 12, 0], ⟨16, true, (26111/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,2, true⟩, [65, 76, 0, 85, 65], ⟨26, false, (52463/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [66, 77, 1, 86, 11, 6, 75], ⟨356, true, (88453/200000)⟩⟩]
def state76 : List Endpoint := [⟨356, true, (88453/200000)⟩, ⟨26, false, (52463/250000)⟩, ⟨16, true, (26111/200000)⟩, ⟨15, true, (316299/1000000)⟩, ⟨378, true, (36309/200000)⟩, ⟨568, true, (90463/250000)⟩, ⟨245, true, (319883/1000000)⟩, ⟨235, true, (21373/62500)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨356, true, (88453/200000)⟩, ⟨26, false, (52463/250000)⟩, ⟨16, true, (26111/200000)⟩, ⟨15, true, (316299/1000000)⟩, ⟨378, true, (36309/200000)⟩, ⟨568, true, (90463/250000)⟩, ⟨245, true, (319883/1000000)⟩, ⟨235, true, (21373/62500)⟩, ⟨58, true, (57171/125000)⟩, ⟨59, true, (79907/500000)⟩, ⟨38, true, (207567/500000)⟩, ⟨37, true, (72353/200000)⟩, ⟨35, true, (726933/1000000)⟩, ⟨28, true, (361911/1000000)⟩, ⟨27, true, (304589/1000000)⟩, ⟨12, true, (316299/1000000)⟩, ⟨136, true, (198931/1000000)⟩, ⟨347, true, (17727/125000)⟩, ⟨247, true, (133883/1000000)⟩, ⟨237, true, (2437/15625)⟩, ⟨48, true, (35201/250000)⟩, ⟨368, true, (114567/500000)⟩, ⟨56, true, (38361/200000)⟩, ⟨57, true, (198439/1000000)⟩, ⟨456, true, (319703/1000000)⟩, ⟨49, true, (111553/250000)⟩, ⟨14, true, (33167/62500)⟩, ⟨34, true, (21683/50000)⟩, ⟨17, true, (10771/31250)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 24, 26, 27, 28, 34, 36, 37, 40, 42, 59, 62, 63, 64, 66, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82, 83, 84, 85, 86] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [33, 0, 22, 49, 20, 41, 38], ⟨468, true, (117121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [34, 41, 24, 12, 21, 42, 39], ⟨478, true, (12259/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [34, 23, 48, 51, 50, 19, 0], ⟨467, true, (50853/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [34, 42, 26, 51, 49, 2, 8], ⟨678, true, (136173/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [34, 40, 32, 52, 13, 41, 38], ⟨579, true, (25313/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [34, 44, 48, 23, 20, 31, 8], ⟨17, true, (43149/125000)⟩⟩]
def state77 : List Endpoint := [⟨17, true, (43149/125000)⟩, ⟨579, true, (25313/250000)⟩, ⟨678, true, (136173/1000000)⟩, ⟨467, true, (50853/500000)⟩, ⟨478, true, (12259/125000)⟩, ⟨468, true, (117121/1000000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-361911/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-316299/1000000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-207567/500000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-21683/50000),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-726933/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-35201/250000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-57171/125000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-111553/250000),[])]
def factor8 : Polynomial := [(1,[2]), (-1,[1]), ((-21373/62500),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [((680117/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((52463/250000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-114567/500000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((680297/1000000),[]), (1,[3, 6])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-26111/200000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-198931/1000000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-38361/200000),[])]
def factor22 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-304589/1000000),[])]
def factor23 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-2437/15625),[])]
def factor24 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-36309/200000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-12259/125000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-25313/250000),[])]
def factor27 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-43149/125000),[])]
def factor28 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-136173/1000000),[])]
def factor30 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-50853/500000),[])]
def factor31 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5]),(-1,[3])]
def factor38 : Polynomial := [(1,[4]),(-1,[1])]
def factor39 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (361911/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((361911/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (316299/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((316299/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (207567/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((207567/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (21683/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((21683/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (726933/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((726933/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (35201/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((35201/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (57171/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((57171/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (111553/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((111553/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (21373/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((21373/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (319883/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((319883/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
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
  · have he := hb (⟨458, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, false, (52463/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((52463/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (114567/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((114567/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (319703/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((319703/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (26111/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((26111/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (198931/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((198931/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (38361/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((38361/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (304589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((304589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (2437/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((2437/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (36309/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((36309/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (12259/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((12259/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (25313/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((25313/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (43149/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((43149/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (136173/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((136173/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (50853/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((50853/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.1
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((271101/1000000),(65393/200000)), ((21829/50000),(50841/100000)), ((381013/500000),(78591/100000)), ((163671/200000),(822937/1000000)), ((635493/1000000),(324371/500000)), ((163671/200000),(822937/1000000)), ((25291/125000),(271927/1000000)), ((3898/15625),(286757/1000000)), ((520089/1000000),(661103/1000000)), ((309959/500000),(390159/500000)), ((196843/200000),1), ((427557/1000000),(94231/200000)), ((31/251),(27351/200000)), ((16807/20000),1)]

def box0 : Box := [((31/251),(65393/200000)), ((210029/500000),(31657/55000)), ((26171/40000),(220/251)), ((568361/1000000),(220/251)), ((23343/55000),(220/251)), ((134607/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((314387/500000),1), ((427557/1000000),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(314387/500000)⟩, ⟨1,0,false,(65393/200000)⟩, ⟨1,1,true,(210029/500000)⟩, ⟨1,5,true,(134607/200000)⟩, ⟨2,11,true,(427557/1000000)⟩, ⟨3,3,true,(224347/500000)⟩, ⟨4,2,true,(26171/40000)⟩, ⟨5,3,true,(568361/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(65393/200000)), ((210029/500000),(534527/1000000)), ((381013/500000),(198211/250000)), ((587917/1000000),(220/251)), ((23343/55000),(431199/500000)), ((134607/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((40453/50000),1), ((427557/1000000),(31657/55000)), ((31/251),(31657/55000)), ((31233/50000),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(669043/1000000)⟩, ⟨7,13,true,(31233/50000)⟩, ⟨8,1,false,(534527/1000000)⟩, ⟨8,2,true,(381013/500000)⟩, ⟨9,3,true,(587917/1000000)⟩, ⟨9,10,true,(40453/50000)⟩, ⟨10,4,false,(431199/500000)⟩, ⟨11,2,false,(198211/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(65393/200000)), ((210029/500000),(534527/1000000)), ((381013/500000),(198211/250000)), ((163671/200000),(220/251)), ((23343/55000),(797187/1000000)), ((134607/200000),(861953/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((196843/200000),1), ((427557/1000000),(7589/15625)), ((31/251),(512753/1000000)), ((16807/20000),1)]
def cutGroup2 : List Cut := [⟨11,3,true,(163671/200000)⟩, ⟨11,10,true,(196843/200000)⟩, ⟨11,11,false,(7589/15625)⟩, ⟨12,4,false,(797187/1000000)⟩, ⟨13,13,true,(391991/500000)⟩, ⟨14,5,false,(861953/1000000)⟩, ⟨14,12,false,(512753/1000000)⟩, ⟨14,13,true,(16807/20000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(65393/200000)), ((210029/500000),(534527/1000000)), ((381013/500000),(198211/250000)), ((163671/200000),(220/251)), ((23343/55000),(358941/500000)), ((134607/200000),(861953/1000000)), ((44199/250000),(332583/1000000)), ((3898/15625),(418839/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((196843/200000),1), ((427557/1000000),(7589/15625)), ((31/251),(512753/1000000)), ((16807/20000),1)]
def cutGroup3 : List Cut := [⟨15,7,false,(730409/1000000)⟩, ⟨16,7,true,(3898/15625)⟩, ⟨17,6,false,(648137/1000000)⟩, ⟨18,4,false,(358941/500000)⟩, ⟨18,7,false,(539521/1000000)⟩, ⟨19,6,true,(44199/250000)⟩, ⟨20,6,false,(332583/1000000)⟩, ⟨20,7,false,(418839/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(65393/200000)), ((210029/500000),(534527/1000000)), ((381013/500000),(198211/250000)), ((163671/200000),(220/251)), ((23343/55000),(358941/500000)), ((134607/200000),(861953/1000000)), ((25291/125000),(332583/1000000)), ((3898/15625),(80489/200000)), ((7304/15625),(781547/1000000)), ((26149/62500),(852993/1000000)), ((196843/200000),1), ((427557/1000000),(7589/15625)), ((31/251),(512753/1000000)), ((16807/20000),1)]
def cutGroup4 : List Cut := [⟨21,6,true,(25291/125000)⟩, ⟨21,7,false,(80489/200000)⟩, ⟨22,9,true,(360651/1000000)⟩, ⟨23,9,true,(26149/62500)⟩, ⟨24,8,false,(51579/62500)⟩, ⟨25,8,false,(781547/1000000)⟩, ⟨26,9,false,(852993/1000000)⟩, ⟨27,8,true,(7304/15625)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((271101/1000000),(65393/200000)), ((21829/50000),(534527/1000000)), ((381013/500000),(198211/250000)), ((163671/200000),(220/251)), ((23343/55000),(358941/500000)), ((681367/1000000),(861953/1000000)), ((25291/125000),(332583/1000000)), ((3898/15625),(286757/1000000)), ((7304/15625),(781547/1000000)), ((25841/50000),(390159/500000)), ((196843/200000),1), ((427557/1000000),(7589/15625)), ((31/251),(512753/1000000)), ((16807/20000),1)]
def cutGroup5 : List Cut := [⟨28,9,true,(424491/1000000)⟩, ⟨29,9,true,(29961/62500)⟩, ⟨30,9,true,(25841/50000)⟩, ⟨31,9,false,(390159/500000)⟩, ⟨32,0,true,(271101/1000000)⟩, ⟨32,7,false,(286757/1000000)⟩, ⟨33,1,true,(21829/50000)⟩, ⟨33,5,true,(681367/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((271101/1000000),(65393/200000)), ((21829/50000),(534527/1000000)), ((381013/500000),(198211/250000)), ((163671/200000),(861953/1000000)), ((21829/50000),(324371/500000)), ((163671/200000),(861953/1000000)), ((25291/125000),(271927/1000000)), ((3898/15625),(286757/1000000)), ((520089/1000000),(661103/1000000)), ((309959/500000),(390159/500000)), ((196843/200000),1), ((427557/1000000),(7589/15625)), ((31/251),(512753/1000000)), ((16807/20000),1)]
def cutGroup6 : List Cut := [⟨33,6,false,(271927/1000000)⟩, ⟨34,8,false,(661103/1000000)⟩, ⟨35,9,true,(309959/500000)⟩, ⟨36,4,false,(324371/500000)⟩, ⟨36,8,true,(520089/1000000)⟩, ⟨37,3,false,(861953/1000000)⟩, ⟨37,5,true,(163671/200000)⟩, ⟨38,4,true,(21829/50000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨39,1,false,(50841/100000)⟩, ⟨40,2,false,(78591/100000)⟩, ⟨40,11,false,(94231/200000)⟩, ⟨41,3,false,(822937/1000000)⟩, ⟨41,4,true,(635493/1000000)⟩, ⟨41,12,false,(27351/200000)⟩, ⟨42,5,false,(822937/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor43.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor43 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAPR hBHP hCFQ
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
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
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hkept74 := retain_endpoints hstate73 retainChecked74
  have hstate74 := replayWithCorners_sound hs hx hr hkept74 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  exact coordinate_false p hs hstate77

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppppp
