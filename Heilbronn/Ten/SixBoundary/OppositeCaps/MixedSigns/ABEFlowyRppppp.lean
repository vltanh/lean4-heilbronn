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
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rppppp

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

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,1) 6
def clause : Clause := [[(1,[12]), (-1,[26]), (-1,[126]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,2,8) 6
def clause : Clause := [[(1,[28]), (-1,[26]), (-1,[268]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨0,2,5,1,6⟩
def clause : Clause := [[(1,[25, 16]), (-1,[12, 56]), (-1,[26, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨3,0,2,5,1⟩
def clause : Clause := [[(-1,[23, 135]), (1,[35, 123]), (-1,[13, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨5,0,2,3,1⟩
def clause : Clause := [[(-1,[25, 135]), (1,[35, 125]), (-1,[15, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(-1,[36, 568]), (1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(-1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 4 7 0 2 5 8
def clause : Clause := [[(-1,[25, 478]), (-1,[258, 47]), (1,[58, 247]), (-1,[28, 457])]]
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
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,0,1,6,7⟩
def clause : Clause := [[(1,[12, 267]), (-1,[26, 127]), (-1,[27, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (2,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (3,8,4,7,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 4 7 0 2 1 8
def clause : Clause := [[(-1,[12, 478]), (-1,[128, 47]), (1,[18, 247]), (-1,[28, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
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
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,5,1,9)
def clause : Clause := [[(-1,[15]), (1,[19]), (1,[59]), (-1,[159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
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
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,8,4,7,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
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

def steps8 : List Step := [⟨.polynomial 40, [91, 17], ⟨35, true, (699409/1000000)⟩⟩, ⟨.polynomial 41, [97, 94, 23], ⟨24, true, (349371/1000000)⟩⟩, ⟨.polynomial 42, [98, 16, 45], ⟨25, true, (428161/1000000)⟩⟩, ⟨.polynomial 43, [99, 27, 87], ⟨12, true, (287173/1000000)⟩⟩, ⟨.polynomial 44, [100, 95, 9], ⟨27, true, (287489/1000000)⟩⟩, ⟨.polynomial 45, [101, 95, 26], ⟨28, true, (75071/250000)⟩⟩, ⟨.polynomial 46, [100, 99, 26], ⟨34, true, (6432/15625)⟩⟩, ⟨.polynomial 47, [101, 31, 47], ⟨13, true, (341841/1000000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (341841/1000000)⟩, ⟨34, true, (6432/15625)⟩, ⟨28, true, (75071/250000)⟩, ⟨27, true, (287489/1000000)⟩, ⟨12, true, (287173/1000000)⟩, ⟨25, true, (428161/1000000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨35, true, (699409/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨13, true, (341841/1000000)⟩, ⟨34, true, (6432/15625)⟩, ⟨28, true, (75071/250000)⟩, ⟨27, true, (287489/1000000)⟩, ⟨12, true, (287173/1000000)⟩, ⟨25, true, (428161/1000000)⟩, ⟨24, true, (349371/1000000)⟩, ⟨35, true, (699409/1000000)⟩, ⟨235, false, (330647/500000)⟩, ⟨58, true, (24029/62500)⟩, ⟨237, true, (128409/1000000)⟩, ⟨157, true, (113067/1000000)⟩, ⟨57, true, (73297/500000)⟩, ⟨17, true, (285751/1000000)⟩, ⟨678, true, (118069/1000000)⟩, ⟨278, true, (72737/500000)⟩, ⟨156, true, (121873/500000)⟩, ⟨356, false, (143549/250000)⟩, ⟨256, false, (18653/50000)⟩, ⟨56, true, (162151/1000000)⟩, ⟨368, true, (81987/500000)⟩, ⟨236, false, (3262/15625)⟩, ⟨567, true, (99559/1000000)⟩, ⟨367, true, (143589/1000000)⟩, ⟨356, true, (102641/250000)⟩, ⟨56, false, (334013/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨78, true, (134359/1000000)⟩, ⟨127, true, (4507/25000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 31, 33, 35, 36, 38, 50, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 104, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 48, [70, 67, 23], ⟨37, true, (329589/1000000)⟩⟩, ⟨.polynomial 0, [71, 67, 21], ⟨38, true, (174987/500000)⟩⟩, ⟨.polynomial 49, [70, 14, 56], ⟨45, true, (166297/500000)⟩⟩, ⟨.polynomial 50, [71, 16, 54], ⟨14, true, (471751/1000000)⟩⟩, ⟨.polynomial 51, [14, 66, 60], ⟨235, true, (314409/1000000)⟩⟩, ⟨.polynomial 52, [67, 20, 50], ⟨258, true, (165737/500000)⟩⟩, ⟨.polynomial 53, [28, 51, 20], ⟨568, true, (77657/250000)⟩⟩, ⟨.polynomial 54, [11, 26, 78, 35, 51], ⟨16, true, (10509/100000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (10509/100000)⟩, ⟨568, true, (77657/250000)⟩, ⟨258, true, (165737/500000)⟩, ⟨235, true, (314409/1000000)⟩, ⟨14, true, (471751/1000000)⟩, ⟨45, true, (166297/500000)⟩, ⟨38, true, (174987/500000)⟩, ⟨37, true, (329589/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 3, [15, 74, 78, 17, 47], ⟨56, true, (175127/1000000)⟩⟩, ⟨.polynomial 55, [81, 66, 9, 4, 50], ⟨123, true, (33531/200000)⟩⟩, ⟨.polynomial 8, [17, 68, 8, 70, 52], ⟨358, true, (64497/500000)⟩⟩, ⟨.polynomial 56, [12, 64, 8, 69, 44], ⟨48, true, (120251/1000000)⟩⟩, ⟨.polynomial 57, [17, 69, 40, 7, 53], ⟨125, true, (61481/200000)⟩⟩, ⟨.polynomial 9, [18, 69, 20, 75, 21], ⟨57, true, (158573/1000000)⟩⟩, ⟨.polynomial 58, [84, 7, 80, 38, 39], ⟨368, true, (200803/1000000)⟩⟩, ⟨.polynomial 11, [2, 85, 31, 87, 76, 22, 55], ⟨256, true, (88109/500000)⟩⟩]
def state10 : List Endpoint := [⟨256, true, (88109/500000)⟩, ⟨368, true, (200803/1000000)⟩, ⟨57, true, (158573/1000000)⟩, ⟨125, true, (61481/200000)⟩, ⟨48, true, (120251/1000000)⟩, ⟨358, true, (64497/500000)⟩, ⟨123, true, (33531/200000)⟩, ⟨56, true, (175127/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 12, [0, 14, 9, 88, 10, 86, 57], ⟨268, true, (138491/1000000)⟩⟩, ⟨.polynomial 13, [12, 85, 73, 23, 79, 18, 55], ⟨237, true, (36237/250000)⟩⟩, ⟨.polynomial 15, [88, 48, 85, 8, 17, 79, 61], ⟨367, true, (72691/500000)⟩⟩, ⟨.polynomial 59, [20, 80, 78, 90, 15, 84, 59], ⟨246, true, (92143/500000)⟩⟩, ⟨.polynomial 17, [27, 81, 77, 91, 48, 85, 38], ⟨13, true, (34971/100000)⟩⟩, ⟨.polynomial 17, [28, 82, 78, 92, 49, 86, 61], ⟨256, true, (98837/500000)⟩⟩, ⟨.polynomial 18, [79, 25, 50, 4, 1, 84, 63], ⟨127, true, (222453/1000000)⟩⟩, ⟨.polynomial 60, [28, 72, 17, 91, 25, 77, 59], ⟨247, true, (56231/500000)⟩⟩]
def state11 : List Endpoint := [⟨247, true, (56231/500000)⟩, ⟨127, true, (222453/1000000)⟩, ⟨256, true, (98837/500000)⟩, ⟨13, true, (34971/100000)⟩, ⟨246, true, (92143/500000)⟩, ⟨367, true, (72691/500000)⟩, ⟨237, true, (36237/250000)⟩, ⟨268, true, (138491/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 22, [96, 40, 19, 16, 31, 85, 68], ⟨136, true, (87503/500000)⟩⟩, ⟨.polynomial 23, [96, 94, 5], ⟨24, true, (185143/500000)⟩⟩, ⟨.polynomial 61, [97, 17, 4], ⟨25, true, (465801/1000000)⟩⟩, ⟨.polynomial 62, [98, 19, 88], ⟨12, true, (29109/100000)⟩⟩, ⟨.polynomial 24, [99, 94, 11], ⟨28, true, (324491/1000000)⟩⟩, ⟨.polynomial 27, [99, 96, 10], ⟨37, true, (165691/500000)⟩⟩, ⟨.polynomial 28, [100, 96, 15], ⟨38, true, (386803/1000000)⟩⟩, ⟨.polynomial 29, [17, 60, 76], ⟨58, true, (96483/250000)⟩⟩]
def state12 : List Endpoint := [⟨58, true, (96483/250000)⟩, ⟨38, true, (386803/1000000)⟩, ⟨37, true, (165691/500000)⟩, ⟨28, true, (324491/1000000)⟩, ⟨12, true, (29109/100000)⟩, ⟨25, true, (465801/1000000)⟩, ⟨24, true, (185143/500000)⟩, ⟨136, true, (87503/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨58, true, (96483/250000)⟩, ⟨38, true, (386803/1000000)⟩, ⟨37, true, (165691/500000)⟩, ⟨28, true, (324491/1000000)⟩, ⟨12, true, (29109/100000)⟩, ⟨25, true, (465801/1000000)⟩, ⟨24, true, (185143/500000)⟩, ⟨136, true, (87503/500000)⟩, ⟨247, true, (56231/500000)⟩, ⟨127, true, (222453/1000000)⟩, ⟨256, true, (98837/500000)⟩, ⟨237, true, (36237/250000)⟩, ⟨57, true, (158573/1000000)⟩, ⟨48, true, (120251/1000000)⟩, ⟨358, true, (64497/500000)⟩, ⟨56, true, (175127/1000000)⟩, ⟨568, true, (77657/250000)⟩, ⟨258, true, (165737/500000)⟩, ⟨14, true, (471751/1000000)⟩, ⟨34, true, (6432/15625)⟩, ⟨27, true, (287489/1000000)⟩, ⟨35, true, (699409/1000000)⟩, ⟨157, true, (113067/1000000)⟩, ⟨356, false, (143549/250000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 18, 20, 21, 23, 25, 26, 28, 33, 35, 39, 43, 49, 53, 58, 59, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [24, 10, 23], ⟨235, false, (58529/100000)⟩⟩, ⟨.polynomial 30, [12, 56, 51], ⟨235, true, (82737/250000)⟩⟩, ⟨.polynomial 64, [10, 57, 50], ⟨245, true, (149231/500000)⟩⟩, ⟨.polynomial 32, [5, 37], ⟨78, true, (36233/250000)⟩⟩, ⟨.polynomial 33, [2, 33], ⟨234, true, (107727/1000000)⟩⟩, ⟨.polynomial 65, [2, 4], ⟨345, true, (63851/500000)⟩⟩, ⟨.polynomial 34, [10], ⟨15, true, (29109/100000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [46, 17, 22, 71, 11, 0], ⟨16, true, (56557/500000)⟩⟩]
def state13 : List Endpoint := [⟨16, true, (56557/500000)⟩, ⟨15, true, (29109/100000)⟩, ⟨345, true, (63851/500000)⟩, ⟨234, true, (107727/1000000)⟩, ⟨78, true, (36233/250000)⟩, ⟨245, true, (149231/500000)⟩, ⟨235, true, (82737/250000)⟩, ⟨235, false, (58529/100000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [46, 62, 0, 72, 47, 1], ⟨56, false, (331419/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [47, 63, 1, 73, 29, 18], ⟨267, true, (54711/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [48, 64, 2, 74, 29, 5, 63], ⟨346, true, (240897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [49, 65, 3, 75, 32, 9, 62], ⟨356, true, (107517/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [50, 66, 4, 76, 14, 23, 61], ⟨367, true, (157709/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [51, 67, 5, 77, 25, 68, 35], ⟨567, true, (6961/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [50, 2, 29, 77, 15, 28], ⟨368, true, (101739/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [51, 3, 30, 78, 28, 67, 62], ⟨468, true, (106371/1000000)⟩⟩]
def state14 : List Endpoint := [⟨468, true, (106371/1000000)⟩, ⟨368, true, (101739/500000)⟩, ⟨567, true, (6961/62500)⟩, ⟨367, true, (157709/1000000)⟩, ⟨356, true, (107517/250000)⟩, ⟨346, true, (240897/1000000)⟩, ⟨267, true, (54711/500000)⟩, ⟨56, false, (331419/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [52, 66, 28, 18, 29, 68, 63], ⟨478, true, (95891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [51, 2, 76, 80, 38, 17], ⟨56, true, (43841/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [52, 3, 77, 81, 54, 32], ⟨356, false, (143103/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [53, 4, 78, 82, 12, 70, 61], ⟨156, true, (31913/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,8, false⟩, [53, 68, 32, 81, 23, 76, 37], ⟨278, true, (156343/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [54, 69, 33, 82, 80, 5, 37], ⟨678, true, (25081/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [21, 72, 77, 33, 48, 61], ⟨27, false, (51029/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [22, 73, 78, 34, 28, 44], ⟨57, true, (92573/500000)⟩⟩]
def state15 : List Endpoint := [⟨57, true, (92573/500000)⟩, ⟨27, false, (51029/100000)⟩, ⟨678, true, (25081/200000)⟩, ⟨278, true, (156343/1000000)⟩, ⟨156, true, (31913/125000)⟩, ⟨356, false, (143103/250000)⟩, ⟨56, true, (43841/250000)⟩, ⟨478, true, (95891/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [53, 72, 79, 32, 28, 42, 17], ⟨17, true, (315439/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [6, 11, 12, 75, 76, 5], ⟨157, true, (124059/1000000)⟩⟩, ⟨.polynomial 40, [86, 12], ⟨35, true, (355613/500000)⟩⟩, ⟨.polynomial 42, [91, 9, 37], ⟨25, true, (233019/500000)⟩⟩, ⟨.polynomial 43, [92, 20, 82], ⟨12, true, (149557/500000)⟩⟩, ⟨.polynomial 44, [93, 89, 19], ⟨27, true, (147711/500000)⟩⟩, ⟨.polynomial 46, [93, 92, 19], ⟨34, true, (426897/1000000)⟩⟩, ⟨.polynomial 47, [94, 23, 38], ⟨13, true, (1191/3125)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (1191/3125)⟩, ⟨34, true, (426897/1000000)⟩, ⟨27, true, (147711/500000)⟩, ⟨12, true, (149557/500000)⟩, ⟨25, true, (233019/500000)⟩, ⟨35, true, (355613/500000)⟩, ⟨157, true, (124059/1000000)⟩, ⟨17, true, (315439/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [95, 92, 19], ⟨37, true, (343709/1000000)⟩⟩, ⟨.polynomial 0, [96, 92, 18], ⟨38, true, (194739/500000)⟩⟩, ⟨.polynomial 49, [95, 10, 82], ⟨45, true, (185573/500000)⟩⟩, ⟨.polynomial 50, [96, 10, 80], ⟨14, true, (501439/1000000)⟩⟩, ⟨.polynomial 66, [12, 32, 76], ⟨58, true, (211539/500000)⟩⟩, ⟨.polynomial 52, [92, 16, 77], ⟨258, true, (342343/1000000)⟩⟩, ⟨.polynomial 53, [24, 78, 16], ⟨568, true, (329781/1000000)⟩⟩, ⟨.polynomial 54, [10, 21, 103, 32, 78], ⟨16, true, (115253/1000000)⟩⟩]
def state17 : List Endpoint := [⟨16, true, (115253/1000000)⟩, ⟨568, true, (329781/1000000)⟩, ⟨258, true, (342343/1000000)⟩, ⟨58, true, (211539/500000)⟩, ⟨14, true, (501439/1000000)⟩, ⟨45, true, (185573/500000)⟩, ⟨38, true, (194739/500000)⟩, ⟨37, true, (343709/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨16, true, (115253/1000000)⟩, ⟨568, true, (329781/1000000)⟩, ⟨258, true, (342343/1000000)⟩, ⟨58, true, (211539/500000)⟩, ⟨14, true, (501439/1000000)⟩, ⟨45, true, (185573/500000)⟩, ⟨38, true, (194739/500000)⟩, ⟨37, true, (343709/1000000)⟩, ⟨13, true, (1191/3125)⟩, ⟨34, true, (426897/1000000)⟩, ⟨27, true, (147711/500000)⟩, ⟨25, true, (233019/500000)⟩, ⟨35, true, (355613/500000)⟩, ⟨157, true, (124059/1000000)⟩, ⟨27, false, (51029/100000)⟩, ⟨156, true, (31913/125000)⟩, ⟨356, false, (143103/250000)⟩, ⟨478, true, (95891/1000000)⟩, ⟨356, true, (107517/250000)⟩, ⟨56, false, (331419/1000000)⟩, ⟨15, true, (29109/100000)⟩, ⟨345, true, (63851/500000)⟩, ⟨78, true, (36233/250000)⟩, ⟨235, true, (82737/250000)⟩, ⟨235, false, (58529/100000)⟩, ⟨28, true, (324491/1000000)⟩, ⟨24, true, (185143/500000)⟩, ⟨127, true, (222453/1000000)⟩, ⟨256, true, (98837/500000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 20, 21, 23, 28, 31, 33, 34, 36, 38, 39, 43, 46, 49, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 3, [12, 64, 68, 3, 39], ⟨56, true, (7331/40000)⟩⟩, ⟨.polynomial 67, [70, 28, 11, 60, 44], ⟨267, true, (889/8000)⟩⟩, ⟨.polynomial 55, [72, 58, 10, 25, 43], ⟨123, true, (23617/125000)⟩⟩, ⟨.polynomial 8, [15, 60, 9, 24, 45], ⟨358, true, (138063/1000000)⟩⟩, ⟨.polynomial 9, [15, 59, 16, 64, 28], ⟨57, true, (93531/500000)⟩⟩, ⟨.polynomial 68, [17, 57, 10, 1, 41], ⟨345, true, (66963/500000)⟩⟩, ⟨.polynomial 58, [74, 7, 70, 24, 25], ⟨368, true, (106611/500000)⟩⟩, ⟨.polynomial 69, [13, 59, 10, 64, 40], ⟨48, true, (131289/1000000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (131289/1000000)⟩, ⟨368, true, (106611/500000)⟩, ⟨345, true, (66963/500000)⟩, ⟨57, true, (93531/500000)⟩, ⟨358, true, (138063/1000000)⟩, ⟨123, true, (23617/125000)⟩, ⟨267, true, (889/8000)⟩, ⟨56, true, (7331/40000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 12, [36, 14, 9, 78, 10, 76, 49], ⟨268, true, (159153/1000000)⟩⟩, ⟨.polynomial 13, [32, 75, 64, 35, 69, 18, 47], ⟨237, true, (38013/250000)⟩⟩, ⟨.polynomial 15, [78, 37, 75, 7, 17, 69, 53], ⟨367, true, (40507/250000)⟩⟩, ⟨.polynomial 59, [20, 70, 69, 80, 15, 74, 51], ⟨246, true, (95309/500000)⟩⟩, ⟨.polynomial 17, [24, 71, 68, 81, 32, 75, 52], ⟨256, true, (201043/1000000)⟩⟩, ⟨.polynomial 18, [69, 23, 33, 3, 21, 73, 54], ⟨127, true, (116993/500000)⟩⟩, ⟨.polynomial 60, [25, 31, 16, 80, 39, 67, 50], ⟨247, true, (6087/50000)⟩⟩, ⟨.polynomial 22, [85, 30, 38, 15, 27, 74, 59], ⟨136, true, (3711/20000)⟩⟩]
def state19 : List Endpoint := [⟨136, true, (3711/20000)⟩, ⟨247, true, (6087/50000)⟩, ⟨127, true, (116993/500000)⟩, ⟨256, true, (201043/1000000)⟩, ⟨246, true, (95309/500000)⟩, ⟨367, true, (40507/250000)⟩, ⟨237, true, (38013/250000)⟩, ⟨268, true, (159153/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 23, [85, 83, 4], ⟨24, true, (188309/500000)⟩⟩, ⟨.polynomial 61, [86, 16, 4], ⟨25, true, (238659/500000)⟩⟩, ⟨.polynomial 62, [87, 18, 77], ⟨12, true, (301253/1000000)⟩⟩, ⟨.polynomial 70, [88, 84, 17], ⟨27, true, (2377/8000)⟩⟩, ⟨.polynomial 24, [89, 84, 11], ⟨28, true, (345153/1000000)⟩⟩, ⟨.polynomial 27, [89, 86, 10], ⟨37, true, (87007/250000)⟩⟩, ⟨.polynomial 28, [90, 86, 15], ⟨38, true, (199611/500000)⟩⟩, ⟨.polynomial 29, [18, 45, 68], ⟨58, true, (212497/500000)⟩⟩]
def state20 : List Endpoint := [⟨58, true, (212497/500000)⟩, ⟨38, true, (199611/500000)⟩, ⟨37, true, (87007/250000)⟩, ⟨28, true, (345153/1000000)⟩, ⟨27, true, (2377/8000)⟩, ⟨12, true, (301253/1000000)⟩, ⟨25, true, (238659/500000)⟩, ⟨24, true, (188309/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 63, [53, 11, 40], ⟨235, false, (580137/1000000)⟩⟩, ⟨.polynomial 30, [15, 85, 80], ⟨235, true, (84513/250000)⟩⟩, ⟨.polynomial 71, [5, 40], ⟨278, true, (21623/125000)⟩⟩, ⟨.polynomial 32, [5, 66], ⟨78, true, (152213/1000000)⟩⟩, ⟨.polynomial 33, [2, 62], ⟨234, true, (2751/25000)⟩⟩, ⟨.polynomial 34, [10], ⟨15, true, (301253/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [74, 17, 29, 99, 11, 0], ⟨16, true, (120621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [74, 90, 0, 100, 75, 1], ⟨56, false, (164619/500000)⟩⟩]
def state21 : List Endpoint := [⟨56, false, (164619/500000)⟩, ⟨16, true, (120621/1000000)⟩, ⟨15, true, (301253/1000000)⟩, ⟨234, true, (2751/25000)⟩, ⟨78, true, (152213/1000000)⟩, ⟨278, true, (21623/125000)⟩, ⟨235, true, (84513/250000)⟩, ⟨235, false, (580137/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [75, 91, 1, 101, 12, 18], ⟨267, true, (22793/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [76, 92, 2, 102, 42, 4, 91], ⟨346, true, (245489/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [77, 93, 3, 103, 46, 8, 90], ⟨356, true, (436659/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,7, false⟩, [78, 94, 4, 104, 13, 25, 89], ⟨367, true, (82079/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [79, 95, 5, 105, 31, 96, 49], ⟨567, true, (14981/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,8, false⟩, [78, 2, 36, 105, 14, 33], ⟨368, true, (6673/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 3, 37, 106, 30, 95, 90], ⟨468, true, (4483/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [80, 94, 34, 17, 31, 96, 91], ⟨478, true, (48531/500000)⟩⟩]
def state22 : List Endpoint := [⟨478, true, (48531/500000)⟩, ⟨468, true, (4483/40000)⟩, ⟨368, true, (6673/31250)⟩, ⟨567, true, (14981/125000)⟩, ⟨367, true, (82079/500000)⟩, ⟨356, true, (436659/1000000)⟩, ⟨346, true, (245489/1000000)⟩, ⟨267, true, (22793/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨478, true, (48531/500000)⟩, ⟨468, true, (4483/40000)⟩, ⟨368, true, (6673/31250)⟩, ⟨567, true, (14981/125000)⟩, ⟨367, true, (82079/500000)⟩, ⟨356, true, (436659/1000000)⟩, ⟨346, true, (245489/1000000)⟩, ⟨267, true, (22793/200000)⟩, ⟨56, false, (164619/500000)⟩, ⟨16, true, (120621/1000000)⟩, ⟨15, true, (301253/1000000)⟩, ⟨78, true, (152213/1000000)⟩, ⟨278, true, (21623/125000)⟩, ⟨235, true, (84513/250000)⟩, ⟨235, false, (580137/1000000)⟩, ⟨58, true, (212497/500000)⟩, ⟨38, true, (199611/500000)⟩, ⟨28, true, (345153/1000000)⟩, ⟨12, true, (301253/1000000)⟩, ⟨25, true, (238659/500000)⟩, ⟨24, true, (188309/500000)⟩, ⟨136, true, (3711/20000)⟩, ⟨247, true, (6087/50000)⟩, ⟨127, true, (116993/500000)⟩, ⟨256, true, (201043/1000000)⟩, ⟨237, true, (38013/250000)⟩, ⟨345, true, (66963/500000)⟩, ⟨57, true, (93531/500000)⟩, ⟨358, true, (138063/1000000)⟩, ⟨568, true, (329781/1000000)⟩, ⟨14, true, (501439/1000000)⟩, ⟨35, true, (355613/500000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 30, 34, 35, 36, 41, 44, 52, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [42, 2, 66, 70, 31, 15], ⟨56, true, (36717/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [43, 3, 67, 71, 45, 29], ⟨356, false, (570947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [44, 4, 68, 72, 12, 60, 52], ⟨156, true, (13057/50000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [44, 59, 30, 71, 69, 4, 32], ⟨678, true, (26017/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [18, 61, 66, 29, 38, 51], ⟨27, false, (508693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [19, 62, 67, 30, 77, 49], ⟨37, false, (58057/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [20, 63, 68, 31, 25, 37], ⟨57, true, (190531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [44, 63, 69, 29, 25, 37, 17], ⟨17, true, (164117/500000)⟩⟩]
def state23 : List Endpoint := [⟨17, true, (164117/500000)⟩, ⟨57, true, (190531/1000000)⟩, ⟨37, false, (58057/100000)⟩, ⟨27, false, (508693/1000000)⟩, ⟨678, true, (26017/200000)⟩, ⟨156, true, (13057/50000)⟩, ⟨356, false, (570947/1000000)⟩, ⟨56, true, (36717/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 11, 12, 65, 24, 47, 74], ⟨78, false, (45079/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 12, 13, 66, 67, 6], ⟨157, true, (65813/500000)⟩⟩, ⟨.polynomial 40, [77, 13], ⟨35, true, (359849/500000)⟩⟩, ⟨.polynomial 42, [82, 10, 35], ⟨25, true, (119407/250000)⟩⟩, ⟨.polynomial 43, [83, 21, 73], ⟨12, true, (306621/1000000)⟩⟩, ⟨.polynomial 44, [84, 80, 20], ⟨27, true, (59993/200000)⟩⟩, ⟨.polynomial 46, [84, 83, 20], ⟨34, true, (431489/1000000)⟩⟩, ⟨.polynomial 47, [85, 24, 36], ⟨13, true, (399171/1000000)⟩⟩]
def state24 : List Endpoint := [⟨13, true, (399171/1000000)⟩, ⟨34, true, (431489/1000000)⟩, ⟨27, true, (59993/200000)⟩, ⟨12, true, (306621/1000000)⟩, ⟨25, true, (119407/250000)⟩, ⟨35, true, (359849/500000)⟩, ⟨157, true, (65813/500000)⟩, ⟨78, false, (45079/100000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 48, [86, 83, 20], ⟨37, true, (175079/500000)⟩⟩, ⟨.polynomial 0, [87, 83, 19], ⟨38, true, (24971/62500)⟩⟩, ⟨.polynomial 50, [86, 10, 71], ⟨14, true, (257117/500000)⟩⟩, ⟨.polynomial 66, [12, 30, 67], ⟨58, true, (13617/31250)⟩⟩, ⟨.polynomial 52, [82, 32, 68], ⟨258, true, (44873/125000)⟩⟩, ⟨.polynomial 53, [24, 69, 17], ⟨568, true, (342933/1000000)⟩⟩, ⟨.polynomial 54, [9, 21, 93, 32, 69], ⟨16, true, (15273/125000)⟩⟩, ⟨.polynomial 3, [12, 89, 93, 3, 65], ⟨56, true, (186691/1000000)⟩⟩]
def state25 : List Endpoint := [⟨56, true, (186691/1000000)⟩, ⟨16, true, (15273/125000)⟩, ⟨568, true, (342933/1000000)⟩, ⟨258, true, (44873/125000)⟩, ⟨58, true, (13617/31250)⟩, ⟨14, true, (257117/500000)⟩, ⟨38, true, (24971/62500)⟩, ⟨37, true, (175079/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 67, [95, 47, 10, 85, 70], ⟨267, true, (57287/500000)⟩⟩, ⟨.polynomial 55, [97, 83, 9, 38, 69], ⟨123, true, (198987/1000000)⟩⟩, ⟨.polynomial 8, [15, 85, 8, 52, 71], ⟨358, true, (28699/200000)⟩⟩, ⟨.polynomial 9, [15, 84, 16, 89, 41], ⟨57, true, (191939/1000000)⟩⟩, ⟨.polynomial 58, [98, 6, 94, 33, 36], ⟨368, true, (220211/1000000)⟩⟩, ⟨.polynomial 69, [11, 84, 9, 88, 65], ⟨48, true, (1687/12500)⟩⟩, ⟨.polynomial 12, [54, 12, 8, 102, 9, 100, 74], ⟨268, true, (83059/500000)⟩⟩, ⟨.polynomial 13, [44, 99, 88, 51, 93, 16, 72], ⟨237, true, (77241/500000)⟩⟩]
def state26 : List Endpoint := [⟨237, true, (77241/500000)⟩, ⟨268, true, (83059/500000)⟩, ⟨48, true, (1687/12500)⟩, ⟨368, true, (220211/1000000)⟩, ⟨57, true, (191939/1000000)⟩, ⟨358, true, (28699/200000)⟩, ⟨123, true, (198987/1000000)⟩, ⟨267, true, (57287/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨237, true, (77241/500000)⟩, ⟨268, true, (83059/500000)⟩, ⟨48, true, (1687/12500)⟩, ⟨368, true, (220211/1000000)⟩, ⟨57, true, (191939/1000000)⟩, ⟨358, true, (28699/200000)⟩, ⟨123, true, (198987/1000000)⟩, ⟨267, true, (57287/500000)⟩, ⟨56, true, (186691/1000000)⟩, ⟨16, true, (15273/125000)⟩, ⟨568, true, (342933/1000000)⟩, ⟨258, true, (44873/125000)⟩, ⟨14, true, (257117/500000)⟩, ⟨37, true, (175079/500000)⟩, ⟨13, true, (399171/1000000)⟩, ⟨34, true, (431489/1000000)⟩, ⟨27, true, (59993/200000)⟩, ⟨25, true, (119407/250000)⟩, ⟨35, true, (359849/500000)⟩, ⟨157, true, (65813/500000)⟩, ⟨78, false, (45079/100000)⟩, ⟨37, false, (58057/100000)⟩, ⟨27, false, (508693/1000000)⟩, ⟨156, true, (13057/50000)⟩, ⟨356, false, (570947/1000000)⟩, ⟨478, true, (48531/500000)⟩, ⟨15, true, (301253/1000000)⟩, ⟨78, true, (152213/1000000)⟩, ⟨235, true, (84513/250000)⟩, ⟨28, true, (345153/1000000)⟩, ⟨127, true, (116993/500000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 21, 22, 23, 26, 27, 29, 30, 32, 42, 43, 45, 49, 55, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 72, [54, 13, 5, 67, 58, 4, 20], ⟨345, true, (442/3125)⟩⟩, ⟨.polynomial 15, [70, 31, 67, 7, 14, 61, 46], ⟨367, true, (168043/1000000)⟩⟩, ⟨.polynomial 59, [17, 62, 61, 72, 14, 66, 44], ⟨246, true, (48267/250000)⟩⟩, ⟨.polynomial 17, [21, 63, 60, 73, 29, 67, 45], ⟨256, true, (50917/250000)⟩⟩, ⟨.polynomial 18, [61, 20, 30, 4, 18, 65, 47], ⟨127, true, (240699/1000000)⟩⟩, ⟨.polynomial 60, [22, 30, 16, 72, 34, 60, 43], ⟨247, true, (31901/250000)⟩⟩, ⟨.polynomial 22, [77, 29, 34, 15, 24, 66, 52], ⟨136, true, (192061/1000000)⟩⟩, ⟨.polynomial 23, [77, 75, 4], ⟨24, true, (94767/250000)⟩⟩]
def state27 : List Endpoint := [⟨24, true, (94767/250000)⟩, ⟨136, true, (192061/1000000)⟩, ⟨247, true, (31901/250000)⟩, ⟨127, true, (240699/1000000)⟩, ⟨256, true, (50917/250000)⟩, ⟨246, true, (48267/250000)⟩, ⟨367, true, (168043/1000000)⟩, ⟨345, true, (442/3125)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 61, [78, 16, 4], ⟨25, true, (483359/1000000)⟩⟩, ⟨.polynomial 62, [79, 18, 69], ⟨12, true, (38523/125000)⟩⟩, ⟨.polynomial 70, [80, 76, 17], ⟨27, true, (150287/500000)⟩⟩, ⟨.polynomial 24, [81, 76, 12], ⟨28, true, (176059/500000)⟩⟩, ⟨.polynomial 27, [81, 78, 10], ⟨37, true, (354043/1000000)⟩⟩, ⟨.polynomial 28, [82, 78, 16], ⟨38, true, (406211/1000000)⟩⟩, ⟨.polynomial 29, [18, 41, 61], ⟨58, true, (13661/31250)⟩⟩, ⟨.polynomial 63, [46, 11, 39], ⟨235, false, (576047/1000000)⟩⟩]
def state28 : List Endpoint := [⟨235, false, (576047/1000000)⟩, ⟨58, true, (13661/31250)⟩, ⟨38, true, (406211/1000000)⟩, ⟨37, true, (354043/1000000)⟩, ⟨28, true, (176059/500000)⟩, ⟨27, true, (150287/500000)⟩, ⟨12, true, (38523/125000)⟩, ⟨25, true, (483359/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 30, [16, 77, 72], ⟨235, true, (170241/500000)⟩⟩, ⟨.polynomial 71, [5, 39], ⟨278, true, (7081/40000)⟩⟩, ⟨.polynomial 73, [4, 39], ⟨378, true, (175679/1000000)⟩⟩, ⟨.polynomial 32, [6, 60], ⟨78, true, (154843/1000000)⟩⟩, ⟨.polynomial 33, [3, 56], ⟨234, true, (110831/1000000)⟩⟩, ⟨.polynomial 34, [11], ⟨15, true, (38523/125000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [68, 18, 30, 92, 12, 0], ⟨16, true, (62461/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [68, 83, 0, 93, 69, 1], ⟨56, false, (327751/1000000)⟩⟩]
def state29 : List Endpoint := [⟨56, false, (327751/1000000)⟩, ⟨16, true, (62461/500000)⟩, ⟨15, true, (38523/125000)⟩, ⟨234, true, (110831/1000000)⟩, ⟨78, true, (154843/1000000)⟩, ⟨378, true, (175679/1000000)⟩, ⟨278, true, (7081/40000)⟩, ⟨235, true, (170241/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [69, 84, 1, 94, 13, 19], ⟨267, true, (23229/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [70, 85, 2, 95, 40, 4, 84], ⟨346, true, (123463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [71, 86, 3, 96, 44, 9, 83], ⟨356, true, (54983/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [72, 87, 4, 97, 31, 88, 46], ⟨567, true, (61259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 1, 36, 97, 30, 86, 82], ⟨468, true, (114057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [72, 85, 33, 16, 31, 87, 83], ⟨478, true, (24363/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [71, 33, 95, 99, 48, 15], ⟨56, true, (93459/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [72, 34, 96, 100, 74, 36], ⟨356, false, (570069/1000000)⟩⟩]
def state30 : List Endpoint := [⟨356, false, (570069/1000000)⟩, ⟨56, true, (93459/500000)⟩, ⟨478, true, (24363/250000)⟩, ⟨468, true, (114057/1000000)⟩, ⟨567, true, (61259/500000)⟩, ⟨356, true, (54983/125000)⟩, ⟨346, true, (123463/500000)⟩, ⟨267, true, (23229/200000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [73, 35, 97, 101, 10, 89, 81], ⟨156, true, (265281/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [73, 88, 37, 100, 98, 4, 43], ⟨678, true, (2071/15625)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [18, 90, 95, 34, 67, 80], ⟨27, false, (253703/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [19, 91, 96, 35, 106, 78], ⟨37, false, (578469/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [20, 92, 97, 36, 27, 54], ⟨57, true, (194227/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [73, 92, 98, 31, 27, 49, 15], ⟨17, true, (67191/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 10, 36, 94, 24, 76, 103], ⟨78, false, (442657/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 11, 37, 95, 7], ⟨367, false, (354551/1000000)⟩⟩]
def state31 : List Endpoint := [⟨367, false, (354551/1000000)⟩, ⟨78, false, (442657/1000000)⟩, ⟨17, true, (67191/200000)⟩, ⟨57, true, (194227/1000000)⟩, ⟨37, false, (578469/1000000)⟩, ⟨27, false, (253703/500000)⟩, ⟨678, true, (2071/15625)⟩, ⟨156, true, (265281/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨367, false, (354551/1000000)⟩, ⟨78, false, (442657/1000000)⟩, ⟨17, true, (67191/200000)⟩, ⟨57, true, (194227/1000000)⟩, ⟨37, false, (578469/1000000)⟩, ⟨27, false, (253703/500000)⟩, ⟨678, true, (2071/15625)⟩, ⟨156, true, (265281/1000000)⟩, ⟨356, false, (570069/1000000)⟩, ⟨56, true, (93459/500000)⟩, ⟨478, true, (24363/250000)⟩, ⟨567, true, (61259/500000)⟩, ⟨356, true, (54983/125000)⟩, ⟨346, true, (123463/500000)⟩, ⟨267, true, (23229/200000)⟩, ⟨56, false, (327751/1000000)⟩, ⟨16, true, (62461/500000)⟩, ⟨15, true, (38523/125000)⟩, ⟨78, true, (154843/1000000)⟩, ⟨378, true, (175679/1000000)⟩, ⟨278, true, (7081/40000)⟩, ⟨235, true, (170241/500000)⟩, ⟨235, false, (576047/1000000)⟩, ⟨38, true, (406211/1000000)⟩, ⟨37, true, (354043/1000000)⟩, ⟨28, true, (176059/500000)⟩, ⟨24, true, (94767/250000)⟩, ⟨136, true, (192061/1000000)⟩, ⟨127, true, (240699/1000000)⟩, ⟨256, true, (50917/250000)⟩, ⟨367, true, (168043/1000000)⟩, ⟨345, true, (442/3125)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 27, 28, 32, 33, 35, 36, 38, 39, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 11, 30, 57, 58, 7], ⟨157, true, (33623/250000)⟩⟩, ⟨.polynomial 40, [68, 12], ⟨35, true, (11287/15625)⟩⟩, ⟨.polynomial 42, [73, 11, 31], ⟨25, true, (241793/500000)⟩⟩, ⟨.polynomial 43, [74, 19, 64], ⟨12, true, (155461/500000)⟩⟩, ⟨.polynomial 44, [75, 71, 18], ⟨27, true, (60429/200000)⟩⟩, ⟨.polynomial 46, [75, 74, 18], ⟨34, true, (216463/500000)⟩⟩, ⟨.polynomial 47, [76, 22, 33], ⟨13, true, (409983/1000000)⟩⟩, ⟨.polynomial 50, [75, 9, 60], ⟨14, true, (104391/200000)⟩⟩]
def state32 : List Endpoint := [⟨14, true, (104391/200000)⟩, ⟨13, true, (409983/1000000)⟩, ⟨34, true, (216463/500000)⟩, ⟨27, true, (60429/200000)⟩, ⟨12, true, (155461/500000)⟩, ⟨25, true, (241793/500000)⟩, ⟨35, true, (11287/15625)⟩, ⟨157, true, (33623/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 66, [11, 26, 56], ⟨58, true, (44207/100000)⟩⟩, ⟨.polynomial 52, [71, 29, 57], ⟨258, true, (14521/40000)⟩⟩, ⟨.polynomial 53, [21, 58, 16], ⟨568, true, (174031/500000)⟩⟩, ⟨.polynomial 54, [7, 20, 82, 28, 58], ⟨16, true, (25153/200000)⟩⟩, ⟨.polynomial 3, [10, 78, 82, 3, 54], ⟨56, true, (11759/62500)⟩⟩, ⟨.polynomial 67, [84, 41, 8, 74, 59], ⟨267, true, (116483/1000000)⟩⟩, ⟨.polynomial 55, [86, 72, 7, 35, 58], ⟨123, true, (102147/500000)⟩⟩, ⟨.polynomial 8, [13, 74, 38, 46, 60], ⟨358, true, (148493/1000000)⟩⟩]
def state33 : List Endpoint := [⟨358, true, (148493/1000000)⟩, ⟨123, true, (102147/500000)⟩, ⟨267, true, (116483/1000000)⟩, ⟨56, true, (11759/62500)⟩, ⟨16, true, (25153/200000)⟩, ⟨568, true, (174031/500000)⟩, ⟨258, true, (14521/40000)⟩, ⟨58, true, (44207/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 9, [13, 73, 14, 78, 38], ⟨57, true, (38939/200000)⟩⟩, ⟨.polynomial 58, [87, 6, 83, 29, 32], ⟨368, true, (8943/40000)⟩⟩, ⟨.polynomial 74, [75, 24, 37, 29, 18], ⟨578, true, (47737/500000)⟩⟩, ⟨.polynomial 69, [42, 74, 10, 78, 55], ⟨48, true, (137061/1000000)⟩⟩, ⟨.polynomial 12, [49, 43, 9, 92, 10, 90, 64], ⟨268, true, (169839/1000000)⟩⟩, ⟨.polynomial 13, [42, 89, 78, 47, 83, 15, 62], ⟨237, true, (155333/1000000)⟩⟩, ⟨.polynomial 72, [77, 46, 6, 90, 81, 5, 23], ⟨345, true, (36621/250000)⟩⟩, ⟨.polynomial 15, [93, 51, 90, 8, 47, 84, 69], ⟨367, true, (2679/15625)⟩⟩]
def state34 : List Endpoint := [⟨367, true, (2679/15625)⟩, ⟨345, true, (36621/250000)⟩, ⟨237, true, (155333/1000000)⟩, ⟨268, true, (169839/1000000)⟩, ⟨48, true, (137061/1000000)⟩, ⟨578, true, (47737/500000)⟩, ⟨368, true, (8943/40000)⟩, ⟨57, true, (38939/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [18, 85, 84, 95, 16, 89, 67], ⟨246, true, (97179/500000)⟩⟩, ⟨.polynomial 17, [23, 86, 83, 96, 42, 90, 68], ⟨256, true, (205021/1000000)⟩⟩, ⟨.polynomial 18, [84, 21, 43, 4, 19, 88, 70], ⟨127, true, (244423/1000000)⟩⟩, ⟨.polynomial 19, [85, 52, 44, 91, 20, 17, 71], ⟨128, true, (373009/1000000)⟩⟩, ⟨.polynomial 75, [24, 38, 0, 96, 53, 81, 66], ⟨247, true, (64899/500000)⟩⟩, ⟨.polynomial 22, [101, 36, 50, 17, 27, 90, 76], ⟨136, true, (24397/125000)⟩⟩, ⟨.polynomial 23, [101, 99, 5], ⟨24, true, (190179/500000)⟩⟩, ⟨.polynomial 61, [102, 18, 5], ⟨25, true, (97233/200000)⟩⟩]
def state35 : List Endpoint := [⟨25, true, (97233/200000)⟩, ⟨24, true, (190179/500000)⟩, ⟨136, true, (24397/125000)⟩, ⟨247, true, (64899/500000)⟩, ⟨128, true, (373009/1000000)⟩, ⟨127, true, (244423/1000000)⟩, ⟨256, true, (205021/1000000)⟩, ⟨246, true, (97179/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨25, true, (97233/200000)⟩, ⟨24, true, (190179/500000)⟩, ⟨136, true, (24397/125000)⟩, ⟨247, true, (64899/500000)⟩, ⟨127, true, (244423/1000000)⟩, ⟨256, true, (205021/1000000)⟩, ⟨367, true, (2679/15625)⟩, ⟨345, true, (36621/250000)⟩, ⟨237, true, (155333/1000000)⟩, ⟨268, true, (169839/1000000)⟩, ⟨48, true, (137061/1000000)⟩, ⟨578, true, (47737/500000)⟩, ⟨368, true, (8943/40000)⟩, ⟨57, true, (38939/200000)⟩, ⟨358, true, (148493/1000000)⟩, ⟨267, true, (116483/1000000)⟩, ⟨56, true, (11759/62500)⟩, ⟨16, true, (25153/200000)⟩, ⟨14, true, (104391/200000)⟩, ⟨34, true, (216463/500000)⟩, ⟨35, true, (11287/15625)⟩, ⟨157, true, (33623/250000)⟩, ⟨37, false, (578469/1000000)⟩, ⟨27, false, (253703/500000)⟩, ⟨678, true, (2071/15625)⟩, ⟨356, false, (570069/1000000)⟩, ⟨567, true, (61259/500000)⟩, ⟨78, true, (154843/1000000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 24, 26, 30, 31, 36, 37, 38, 40, 43, 50, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 62, [66, 17, 56], ⟨12, true, (62353/200000)⟩⟩, ⟨.polynomial 70, [67, 63, 16], ⟨27, true, (302483/1000000)⟩⟩, ⟨.polynomial 24, [68, 63, 11], ⟨28, true, (355839/1000000)⟩⟩, ⟨.polynomial 27, [68, 65, 9], ⟨37, true, (22341/62500)⟩⟩, ⟨.polynomial 28, [69, 65, 16], ⟨38, true, (16383/40000)⟩⟩, ⟨.polynomial 29, [18, 32, 16], ⟨58, true, (111253/250000)⟩⟩, ⟨.polynomial 63, [34, 11, 31], ⟨235, false, (71727/125000)⟩⟩, ⟨.polynomial 30, [15, 64, 59], ⟨235, true, (341333/1000000)⟩⟩]
def state36 : List Endpoint := [⟨235, true, (341333/1000000)⟩, ⟨235, false, (71727/125000)⟩, ⟨58, true, (111253/250000)⟩, ⟨38, true, (16383/40000)⟩, ⟨37, true, (22341/62500)⟩, ⟨28, true, (355839/1000000)⟩, ⟨27, true, (302483/1000000)⟩, ⟨12, true, (62353/200000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 76, [34, 19, 32], ⟨568, true, (43817/125000)⟩⟩, ⟨.polynomial 71, [6, 32], ⟨278, true, (179343/1000000)⟩⟩, ⟨.polynomial 73, [5, 32], ⟨378, true, (7119/40000)⟩⟩, ⟨.polynomial 32, [7, 49], ⟨78, true, (9771/62500)⟩⟩, ⟨.polynomial 33, [4, 45], ⟨234, true, (27777/250000)⟩⟩, ⟨.polynomial 34, [12], ⟨15, true, (62353/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [57, 19, 30, 80, 13, 0], ⟨16, true, (12703/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [57, 71, 0, 81, 58, 1], ⟨56, false, (326983/1000000)⟩⟩]
def state37 : List Endpoint := [⟨56, false, (326983/1000000)⟩, ⟨16, true, (12703/100000)⟩, ⟨15, true, (62353/200000)⟩, ⟨234, true, (27777/250000)⟩, ⟨78, true, (9771/62500)⟩, ⟨378, true, (7119/40000)⟩, ⟨278, true, (179343/1000000)⟩, ⟨568, true, (43817/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [58, 72, 1, 82, 14, 20], ⟨267, true, (58677/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [59, 73, 2, 83, 36, 4, 72], ⟨346, true, (247393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [60, 74, 3, 84, 38, 10, 71], ⟨356, true, (440923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [61, 75, 4, 85, 32, 76, 40], ⟨567, true, (30931/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [60, 1, 36, 85, 30, 74, 70], ⟨468, true, (23033/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [61, 73, 34, 17, 31, 75, 71], ⟨478, true, (3907/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [60, 34, 83, 87, 42, 16], ⟨56, true, (9431/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [61, 35, 84, 88, 63, 37], ⟨356, false, (284631/500000)⟩⟩]
def state38 : List Endpoint := [⟨356, false, (284631/500000)⟩, ⟨56, true, (9431/50000)⟩, ⟨478, true, (3907/40000)⟩, ⟨468, true, (23033/200000)⟩, ⟨567, true, (30931/250000)⟩, ⟨356, true, (440923/1000000)⟩, ⟨346, true, (247393/1000000)⟩, ⟨267, true, (58677/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [62, 36, 85, 89, 10, 77, 69], ⟨156, true, (267463/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [62, 76, 38, 88, 86, 4, 16], ⟨678, true, (26793/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [19, 78, 83, 34, 56, 69], ⟨27, false, (63337/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [20, 79, 84, 35, 94, 67], ⟨37, false, (57731/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [21, 80, 85, 36, 28, 48], ⟨57, true, (19587/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [62, 80, 86, 32, 28, 47, 15], ⟨17, true, (170047/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 10, 36, 82, 25, 65, 91], ⟨78, false, (438593/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 11, 37, 83, 7], ⟨367, false, (176269/500000)⟩⟩]
def state39 : List Endpoint := [⟨367, false, (176269/500000)⟩, ⟨78, false, (438593/1000000)⟩, ⟨17, true, (170047/500000)⟩, ⟨57, true, (19587/100000)⟩, ⟨37, false, (57731/100000)⟩, ⟨27, false, (63337/125000)⟩, ⟨678, true, (26793/200000)⟩, ⟨156, true, (267463/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 12, 38, 84, 85, 7], ⟨157, true, (67969/500000)⟩⟩, ⟨.polynomial 40, [95, 13], ⟨35, true, (361787/500000)⟩⟩, ⟨.polynomial 42, [100, 11, 39], ⟨25, true, (486641/1000000)⟩⟩, ⟨.polynomial 43, [101, 20, 91], ⟨12, true, (31303/100000)⟩⟩, ⟨.polynomial 44, [102, 98, 19], ⟨27, true, (151677/500000)⟩⟩, ⟨.polynomial 46, [102, 101, 19], ⟨34, true, (433393/1000000)⟩⟩, ⟨.polynomial 47, [103, 23, 40], ⟨13, true, (207603/500000)⟩⟩, ⟨.polynomial 50, [102, 9, 87], ⟨14, true, (263047/500000)⟩⟩]
def state40 : List Endpoint := [⟨14, true, (263047/500000)⟩, ⟨13, true, (207603/500000)⟩, ⟨34, true, (433393/1000000)⟩, ⟨27, true, (151677/500000)⟩, ⟨12, true, (31303/100000)⟩, ⟨25, true, (486641/1000000)⟩, ⟨35, true, (361787/500000)⟩, ⟨157, true, (67969/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨14, true, (263047/500000)⟩, ⟨13, true, (207603/500000)⟩, ⟨34, true, (433393/1000000)⟩, ⟨27, true, (151677/500000)⟩, ⟨12, true, (31303/100000)⟩, ⟨25, true, (486641/1000000)⟩, ⟨35, true, (361787/500000)⟩, ⟨157, true, (67969/500000)⟩, ⟨367, false, (176269/500000)⟩, ⟨78, false, (438593/1000000)⟩, ⟨57, true, (19587/100000)⟩, ⟨37, false, (57731/100000)⟩, ⟨27, false, (63337/125000)⟩, ⟨678, true, (26793/200000)⟩, ⟨156, true, (267463/1000000)⟩, ⟨356, false, (284631/500000)⟩, ⟨56, true, (9431/50000)⟩, ⟨478, true, (3907/40000)⟩, ⟨567, true, (30931/250000)⟩, ⟨356, true, (440923/1000000)⟩, ⟨56, false, (326983/1000000)⟩, ⟨15, true, (62353/200000)⟩, ⟨78, true, (9771/62500)⟩, ⟨378, true, (7119/40000)⟩, ⟨278, true, (179343/1000000)⟩, ⟨235, true, (341333/1000000)⟩, ⟨235, false, (71727/125000)⟩, ⟨38, true, (16383/40000)⟩, ⟨37, true, (22341/62500)⟩, ⟨28, true, (355839/1000000)⟩, ⟨24, true, (190179/500000)⟩, ⟨127, true, (244423/1000000)⟩, ⟨256, true, (205021/1000000)⟩, ⟨345, true, (36621/250000)⟩, ⟨578, true, (47737/500000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 26, 28, 29, 30, 32, 33, 35, 36, 37, 41, 44, 45, 47, 51, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 66, [10, 22, 34], ⟨58, true, (1399/3125)⟩⟩, ⟨.polynomial 52, [65, 25, 35], ⟨258, true, (367817/1000000)⟩⟩, ⟨.polynomial 53, [20, 36, 15], ⟨568, true, (353163/1000000)⟩⟩, ⟨.polynomial 54, [7, 19, 76, 24, 53], ⟨16, true, (127591/1000000)⟩⟩, ⟨.polynomial 67, [77, 35, 7, 67, 53], ⟨267, true, (117541/1000000)⟩⟩, ⟨.polynomial 55, [79, 65, 6, 30, 52], ⟨123, true, (103363/500000)⟩⟩, ⟨.polynomial 8, [12, 67, 33, 39, 54], ⟨358, true, (30331/200000)⟩⟩, ⟨.polynomial 9, [12, 66, 13, 71, 33], ⟨57, true, (196143/1000000)⟩⟩]
def state41 : List Endpoint := [⟨57, true, (196143/1000000)⟩, ⟨358, true, (30331/200000)⟩, ⟨123, true, (103363/500000)⟩, ⟨267, true, (117541/1000000)⟩, ⟨16, true, (127591/1000000)⟩, ⟨568, true, (353163/1000000)⟩, ⟨258, true, (367817/1000000)⟩, ⟨58, true, (1399/3125)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 58, [80, 5, 76, 27, 46], ⟨56, true, (94781/500000)⟩⟩, ⟨.polynomial 58, [81, 6, 77, 28, 29], ⟨368, true, (56463/250000)⟩⟩, ⟨.polynomial 74, [69, 23, 33, 28, 18], ⟨578, true, (489/5000)⟩⟩, ⟨.polynomial 69, [38, 68, 10, 72, 50], ⟨48, true, (138511/1000000)⟩⟩, ⟨.polynomial 12, [44, 39, 9, 86, 10, 84, 59], ⟨268, true, (172303/1000000)⟩⟩, ⟨.polynomial 13, [38, 83, 72, 43, 77, 15, 57], ⟨237, true, (31137/200000)⟩⟩, ⟨.polynomial 72, [71, 42, 7, 84, 75, 6, 23], ⟨345, true, (149543/1000000)⟩⟩, ⟨.polynomial 15, [87, 46, 84, 9, 43, 78, 64], ⟨367, true, (173509/1000000)⟩⟩]
def state42 : List Endpoint := [⟨367, true, (173509/1000000)⟩, ⟨345, true, (149543/1000000)⟩, ⟨237, true, (31137/200000)⟩, ⟨268, true, (172303/1000000)⟩, ⟨48, true, (138511/1000000)⟩, ⟨578, true, (489/5000)⟩, ⟨368, true, (56463/250000)⟩, ⟨56, true, (94781/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 59, [18, 79, 78, 89, 16, 83, 62], ⟨246, true, (195007/1000000)⟩⟩, ⟨.polynomial 17, [23, 80, 77, 90, 38, 84, 63], ⟨256, true, (3214/15625)⟩⟩, ⟨.polynomial 18, [78, 21, 39, 4, 19, 82, 65], ⟨127, true, (123161/500000)⟩⟩, ⟨.polynomial 19, [79, 48, 40, 85, 20, 17, 66], ⟨128, true, (47453/125000)⟩⟩, ⟨.polynomial 75, [24, 37, 0, 90, 49, 75, 61], ⟨247, true, (1643/12500)⟩⟩, ⟨.polynomial 22, [95, 35, 46, 17, 27, 84, 71], ⟨136, true, (196691/1000000)⟩⟩, ⟨.polynomial 23, [95, 93, 5], ⟨24, true, (381007/1000000)⟩⟩, ⟨.polynomial 61, [96, 14, 5], ⟨25, true, (244129/500000)⟩⟩]
def state43 : List Endpoint := [⟨25, true, (244129/500000)⟩, ⟨24, true, (381007/1000000)⟩, ⟨136, true, (196691/1000000)⟩, ⟨247, true, (1643/12500)⟩, ⟨128, true, (47453/125000)⟩, ⟨127, true, (123161/500000)⟩, ⟨256, true, (3214/15625)⟩, ⟨246, true, (195007/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 62, [97, 20, 87], ⟨12, true, (313591/1000000)⟩⟩, ⟨.polynomial 70, [98, 94, 20], ⟨27, true, (303541/1000000)⟩⟩, ⟨.polynomial 24, [99, 94, 13], ⟨28, true, (358303/1000000)⟩⟩, ⟨.polynomial 27, [99, 96, 11], ⟨37, true, (359509/1000000)⟩⟩, ⟨.polynomial 28, [100, 96, 18], ⟨38, true, (102963/250000)⟩⟩, ⟨.polynomial 29, [21, 51, 18], ⟨58, true, (450279/1000000)⟩⟩, ⟨.polynomial 63, [65, 12, 45], ⟨235, false, (286167/500000)⟩⟩, ⟨.polynomial 30, [17, 95, 90], ⟨235, true, (68337/200000)⟩⟩]
def state44 : List Endpoint := [⟨235, true, (68337/200000)⟩, ⟨235, false, (286167/500000)⟩, ⟨58, true, (450279/1000000)⟩, ⟨38, true, (102963/250000)⟩, ⟨37, true, (359509/1000000)⟩, ⟨28, true, (358303/1000000)⟩, ⟨27, true, (303541/1000000)⟩, ⟨12, true, (313591/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨235, true, (68337/200000)⟩, ⟨235, false, (286167/500000)⟩, ⟨58, true, (450279/1000000)⟩, ⟨38, true, (102963/250000)⟩, ⟨37, true, (359509/1000000)⟩, ⟨28, true, (358303/1000000)⟩, ⟨27, true, (303541/1000000)⟩, ⟨12, true, (313591/1000000)⟩, ⟨25, true, (244129/500000)⟩, ⟨24, true, (381007/1000000)⟩, ⟨136, true, (196691/1000000)⟩, ⟨247, true, (1643/12500)⟩, ⟨127, true, (123161/500000)⟩, ⟨256, true, (3214/15625)⟩, ⟨367, true, (173509/1000000)⟩, ⟨345, true, (149543/1000000)⟩, ⟨237, true, (31137/200000)⟩, ⟨48, true, (138511/1000000)⟩, ⟨578, true, (489/5000)⟩, ⟨368, true, (56463/250000)⟩, ⟨56, true, (94781/500000)⟩, ⟨57, true, (196143/1000000)⟩, ⟨358, true, (30331/200000)⟩, ⟨14, true, (263047/500000)⟩, ⟨34, true, (433393/1000000)⟩, ⟨35, true, (361787/500000)⟩, ⟨157, true, (67969/500000)⟩, ⟨37, false, (57731/100000)⟩, ⟨27, false, (63337/125000)⟩, ⟨678, true, (26793/200000)⟩, ⟨567, true, (30931/250000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 20, 21, 22, 23, 24, 25, 32, 34, 38, 39, 43, 44, 45, 50, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 76, [30, 18, 29], ⟨568, true, (355489/1000000)⟩⟩, ⟨.polynomial 71, [6, 29], ⟨278, true, (90417/500000)⟩⟩, ⟨.polynomial 73, [5, 29], ⟨378, true, (179431/1000000)⟩⟩, ⟨.polynomial 32, [7, 44], ⟨78, true, (78617/500000)⟩⟩, ⟨.polynomial 33, [4, 40], ⟨234, true, (55611/500000)⟩⟩, ⟨.polynomial 34, [12], ⟨15, true, (313591/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [52, 19, 26, 75, 13, 0], ⟨16, true, (64209/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [52, 66, 0, 76, 53, 1], ⟨56, false, (326591/1000000)⟩⟩]
def state45 : List Endpoint := [⟨56, false, (326591/1000000)⟩, ⟨16, true, (64209/500000)⟩, ⟨15, true, (313591/1000000)⟩, ⟨234, true, (55611/500000)⟩, ⟨78, true, (78617/500000)⟩, ⟨378, true, (179431/1000000)⟩, ⟨278, true, (90417/500000)⟩, ⟨568, true, (355489/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [53, 67, 1, 77, 14, 20], ⟨267, true, (117989/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [54, 68, 2, 78, 33, 4, 67], ⟨346, true, (123779/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [55, 69, 3, 79, 35, 10, 66], ⟨356, true, (441383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [56, 70, 4, 80, 32, 71, 37], ⟨567, true, (24869/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [55, 1, 32, 80, 29, 69, 65], ⟨468, true, (57959/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [56, 68, 34, 17, 30, 70, 66], ⟨478, true, (24457/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [55, 33, 78, 82, 39, 16], ⟨56, true, (94833/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [56, 34, 79, 83, 58, 37], ⟨356, false, (568751/1000000)⟩⟩]
def state46 : List Endpoint := [⟨356, false, (568751/1000000)⟩, ⟨56, true, (94833/500000)⟩, ⟨478, true, (24457/250000)⟩, ⟨468, true, (57959/500000)⟩, ⟨567, true, (24869/200000)⟩, ⟨356, true, (441383/1000000)⟩, ⟨346, true, (123779/500000)⟩, ⟨267, true, (117989/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [57, 35, 80, 84, 10, 72, 64], ⟨156, true, (268729/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [57, 71, 38, 83, 81, 4, 16], ⟨678, true, (134893/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [19, 73, 78, 34, 51, 64], ⟨27, false, (506221/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [20, 74, 79, 35, 89, 62], ⟨37, false, (115307/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [21, 75, 80, 36, 28, 45], ⟨57, true, (196913/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [57, 75, 81, 32, 28, 44, 15], ⟨17, true, (42779/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 10, 36, 77, 25, 60, 86], ⟨78, false, (218149/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 11, 37, 78, 7], ⟨367, false, (175703/500000)⟩⟩]
def state47 : List Endpoint := [⟨367, false, (175703/500000)⟩, ⟨78, false, (218149/500000)⟩, ⟨17, true, (42779/125000)⟩, ⟨57, true, (196913/1000000)⟩, ⟨37, false, (115307/200000)⟩, ⟨27, false, (506221/1000000)⟩, ⟨678, true, (134893/1000000)⟩, ⟨156, true, (268729/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 12, 38, 79, 80, 7], ⟨157, true, (136731/1000000)⟩⟩, ⟨.polynomial 40, [90, 13], ⟨35, true, (144839/200000)⟩⟩, ⟨.polynomial 42, [95, 11, 39], ⟨25, true, (244181/500000)⟩⟩, ⟨.polynomial 43, [96, 20, 86], ⟨12, true, (157209/500000)⟩⟩, ⟨.polynomial 44, [97, 93, 19], ⟨27, true, (303989/1000000)⟩⟩, ⟨.polynomial 46, [97, 96, 19], ⟨34, true, (216779/500000)⟩⟩, ⟨.polynomial 47, [98, 23, 40], ⟨13, true, (418109/1000000)⟩⟩, ⟨.polynomial 50, [97, 9, 82], ⟨14, true, (66029/125000)⟩⟩]
def state48 : List Endpoint := [⟨14, true, (66029/125000)⟩, ⟨13, true, (418109/1000000)⟩, ⟨34, true, (216779/500000)⟩, ⟨27, true, (303989/1000000)⟩, ⟨12, true, (157209/500000)⟩, ⟨25, true, (244181/500000)⟩, ⟨35, true, (144839/200000)⟩, ⟨157, true, (136731/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 66, [11, 28, 50], ⟨58, true, (451947/1000000)⟩⟩, ⟨.polynomial 52, [93, 31, 51], ⟨258, true, (185817/500000)⟩⟩, ⟨.polynomial 53, [22, 52, 16], ⟨568, true, (178519/500000)⟩⟩, ⟨.polynomial 54, [7, 20, 104, 29, 81], ⟨16, true, (128693/1000000)⟩⟩, ⟨.polynomial 67, [105, 48, 7, 95, 81], ⟨267, true, (23617/200000)⟩⟩, ⟨.polynomial 55, [107, 93, 6, 37, 80], ⟨123, true, (26003/125000)⟩⟩, ⟨.polynomial 8, [12, 95, 41, 53, 82], ⟨358, true, (76811/500000)⟩⟩, ⟨.polynomial 9, [12, 94, 13, 99, 40], ⟨57, true, (197031/1000000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (197031/1000000)⟩, ⟨358, true, (76811/500000)⟩, ⟨123, true, (26003/125000)⟩, ⟨267, true, (23617/200000)⟩, ⟨16, true, (128693/1000000)⟩, ⟨568, true, (178519/500000)⟩, ⟨258, true, (185817/500000)⟩, ⟨58, true, (451947/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨57, true, (197031/1000000)⟩, ⟨358, true, (76811/500000)⟩, ⟨123, true, (26003/125000)⟩, ⟨267, true, (23617/200000)⟩, ⟨16, true, (128693/1000000)⟩, ⟨568, true, (178519/500000)⟩, ⟨258, true, (185817/500000)⟩, ⟨58, true, (451947/1000000)⟩, ⟨14, true, (66029/125000)⟩, ⟨13, true, (418109/1000000)⟩, ⟨34, true, (216779/500000)⟩, ⟨27, true, (303989/1000000)⟩, ⟨12, true, (157209/500000)⟩, ⟨35, true, (144839/200000)⟩, ⟨157, true, (136731/1000000)⟩, ⟨367, false, (175703/500000)⟩, ⟨78, false, (218149/500000)⟩, ⟨37, false, (115307/200000)⟩, ⟨27, false, (506221/1000000)⟩, ⟨678, true, (134893/1000000)⟩, ⟨156, true, (268729/1000000)⟩, ⟨356, false, (568751/1000000)⟩, ⟨478, true, (24457/250000)⟩, ⟨567, true, (24869/200000)⟩, ⟨356, true, (441383/1000000)⟩, ⟨56, false, (326591/1000000)⟩, ⟨15, true, (313591/1000000)⟩, ⟨378, true, (179431/1000000)⟩, ⟨235, true, (68337/200000)⟩, ⟨38, true, (102963/250000)⟩, ⟨37, true, (359509/1000000)⟩, ⟨28, true, (358303/1000000)⟩, ⟨24, true, (381007/1000000)⟩, ⟨127, true, (123161/500000)⟩, ⟨256, true, (3214/15625)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 28, 29, 32, 34, 37, 40, 43, 44, 45, 49, 52, 53, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 58, [72, 5, 68, 24, 38], ⟨56, true, (47649/250000)⟩⟩, ⟨.polynomial 58, [73, 6, 69, 25, 26], ⟨368, true, (113679/500000)⟩⟩, ⟨.polynomial 74, [61, 21, 29, 25, 17], ⟨578, true, (99191/1000000)⟩⟩, ⟨.polynomial 69, [32, 60, 10, 64, 42], ⟨48, true, (8723/62500)⟩⟩, ⟨.polynomial 12, [38, 33, 9, 78, 10, 76, 51], ⟨268, true, (173969/1000000)⟩⟩, ⟨.polynomial 13, [33, 75, 64, 37, 69, 15, 49], ⟨237, true, (77921/500000)⟩⟩, ⟨.polynomial 72, [63, 36, 7, 76, 67, 6, 22], ⟨345, true, (9461/62500)⟩⟩, ⟨.polynomial 15, [79, 40, 76, 9, 37, 70, 56], ⟨367, true, (43659/250000)⟩⟩]
def state50 : List Endpoint := [⟨367, true, (43659/250000)⟩, ⟨345, true, (9461/62500)⟩, ⟨237, true, (77921/500000)⟩, ⟨268, true, (173969/1000000)⟩, ⟨48, true, (8723/62500)⟩, ⟨578, true, (99191/1000000)⟩, ⟨368, true, (113679/500000)⟩, ⟨56, true, (47649/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 59, [18, 71, 70, 81, 16, 75, 54], ⟨246, true, (48833/250000)⟩⟩, ⟨.polynomial 17, [22, 72, 69, 82, 35, 76, 55], ⟨256, true, (206041/1000000)⟩⟩, ⟨.polynomial 18, [70, 21, 36, 4, 19, 74, 57], ⟨127, true, (123659/500000)⟩⟩, ⟨.polynomial 19, [71, 42, 37, 77, 20, 17, 58], ⟨128, true, (7681/20000)⟩⟩, ⟨.polynomial 75, [24, 34, 0, 82, 43, 67, 53], ⟨247, true, (26507/200000)⟩⟩, ⟨.polynomial 22, [87, 33, 41, 17, 26, 76, 63], ⟨136, true, (197557/1000000)⟩⟩, ⟨.polynomial 23, [87, 85, 5], ⟨24, true, (95333/250000)⟩⟩, ⟨.polynomial 61, [88, 14, 5], ⟨25, true, (489637/1000000)⟩⟩]
def state51 : List Endpoint := [⟨25, true, (489637/1000000)⟩, ⟨24, true, (95333/250000)⟩, ⟨136, true, (197557/1000000)⟩, ⟨247, true, (26507/200000)⟩, ⟨128, true, (7681/20000)⟩, ⟨127, true, (123659/500000)⟩, ⟨256, true, (206041/1000000)⟩, ⟨246, true, (48833/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 62, [89, 20, 79], ⟨12, true, (314693/1000000)⟩⟩, ⟨.polynomial 70, [90, 86, 20], ⟨27, true, (60817/200000)⟩⟩, ⟨.polynomial 24, [91, 86, 13], ⟨28, true, (359969/1000000)⟩⟩, ⟨.polynomial 77, [91, 18, 43], ⟨35, true, (724979/1000000)⟩⟩, ⟨.polynomial 27, [92, 89, 12], ⟨37, true, (90159/250000)⟩⟩, ⟨.polynomial 28, [93, 89, 19], ⟨38, true, (206679/500000)⟩⟩, ⟨.polynomial 63, [57, 12, 43], ⟨235, false, (285739/500000)⟩⟩, ⟨.polynomial 30, [17, 87, 82], ⟨235, true, (170921/500000)⟩⟩]
def state52 : List Endpoint := [⟨235, true, (170921/500000)⟩, ⟨235, false, (285739/500000)⟩, ⟨38, true, (206679/500000)⟩, ⟨37, true, (90159/250000)⟩, ⟨35, true, (724979/1000000)⟩, ⟨28, true, (359969/1000000)⟩, ⟨27, true, (60817/200000)⟩, ⟨12, true, (314693/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 76, [47, 21, 43], ⟨568, true, (358429/1000000)⟩⟩, ⟨.polynomial 71, [6, 43], ⟨278, true, (90921/500000)⟩⟩, ⟨.polynomial 73, [4, 43], ⟨378, true, (451/2500)⟩⟩, ⟨.polynomial 32, [6, 72], ⟨78, true, (157727/1000000)⟩⟩, ⟨.polynomial 33, [4, 68], ⟨234, true, (55637/500000)⟩⟩, ⟨.polynomial 34, [12], ⟨15, true, (314693/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [80, 20, 29, 103, 13, 0], ⟨16, true, (129341/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [80, 94, 0, 104, 81, 1], ⟨56, false, (163177/500000)⟩⟩]
def state53 : List Endpoint := [⟨56, false, (163177/500000)⟩, ⟨16, true, (129341/1000000)⟩, ⟨15, true, (314693/1000000)⟩, ⟨234, true, (55637/500000)⟩, ⟨78, true, (157727/1000000)⟩, ⟨378, true, (451/2500)⟩, ⟨278, true, (90921/500000)⟩, ⟨568, true, (358429/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨56, false, (163177/500000)⟩, ⟨16, true, (129341/1000000)⟩, ⟨15, true, (314693/1000000)⟩, ⟨234, true, (55637/500000)⟩, ⟨78, true, (157727/1000000)⟩, ⟨378, true, (451/2500)⟩, ⟨278, true, (90921/500000)⟩, ⟨568, true, (358429/1000000)⟩, ⟨235, true, (170921/500000)⟩, ⟨235, false, (285739/500000)⟩, ⟨38, true, (206679/500000)⟩, ⟨37, true, (90159/250000)⟩, ⟨35, true, (724979/1000000)⟩, ⟨28, true, (359969/1000000)⟩, ⟨27, true, (60817/200000)⟩, ⟨12, true, (314693/1000000)⟩, ⟨25, true, (489637/1000000)⟩, ⟨24, true, (95333/250000)⟩, ⟨136, true, (197557/1000000)⟩, ⟨247, true, (26507/200000)⟩, ⟨127, true, (123659/500000)⟩, ⟨256, true, (206041/1000000)⟩, ⟨367, true, (43659/250000)⟩, ⟨345, true, (9461/62500)⟩, ⟨237, true, (77921/500000)⟩, ⟨48, true, (8723/62500)⟩, ⟨578, true, (99191/1000000)⟩, ⟨368, true, (113679/500000)⟩, ⟨56, true, (47649/250000)⟩, ⟨57, true, (197031/1000000)⟩, ⟨358, true, (76811/500000)⟩, ⟨14, true, (66029/125000)⟩, ⟨34, true, (216779/500000)⟩, ⟨157, true, (136731/1000000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 33, 40, 42, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [48, 62, 1, 72, 14, 20], ⟨267, true, (118319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [49, 63, 2, 73, 33, 4, 62], ⟨346, true, (247623/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [50, 64, 3, 74, 14, 10, 61], ⟨356, true, (220887/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [51, 65, 4, 75, 32, 66, 36], ⟨567, true, (62353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 1, 32, 75, 29, 64, 60], ⟨468, true, (116471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 63, 34, 16, 30, 65, 61], ⟨478, true, (97941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [50, 33, 73, 77, 52, 36], ⟨356, false, (568433/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [51, 34, 74, 78, 9, 66, 58], ⟨156, true, (67383/250000)⟩⟩]
def state54 : List Endpoint := [⟨156, true, (67383/250000)⟩, ⟨356, false, (568433/1000000)⟩, ⟨478, true, (97941/1000000)⟩, ⟨468, true, (116471/1000000)⟩, ⟨567, true, (62353/500000)⟩, ⟨356, true, (220887/500000)⟩, ⟨346, true, (247623/1000000)⟩, ⟨267, true, (118319/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [51, 65, 37, 77, 75, 3, 15], ⟨678, true, (135477/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [18, 67, 72, 33, 45, 58], ⟨27, false, (252973/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [19, 68, 73, 34, 83, 56], ⟨37, false, (288043/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [20, 69, 74, 35, 27, 23], ⟨57, true, (197661/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [51, 69, 75, 31, 27, 43, 14], ⟨17, true, (171737/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 9, 35, 71, 23, 54, 80], ⟨78, false, (434903/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 10, 36, 72, 7], ⟨367, false, (350727/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 11, 37, 73, 74, 7], ⟨157, true, (17151/125000)⟩⟩]
def state55 : List Endpoint := [⟨157, true, (17151/125000)⟩, ⟨367, false, (350727/1000000)⟩, ⟨78, false, (434903/1000000)⟩, ⟨17, true, (171737/500000)⟩, ⟨57, true, (197661/1000000)⟩, ⟨37, false, (288043/500000)⟩, ⟨27, false, (252973/500000)⟩, ⟨678, true, (135477/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 43, [88, 17, 78], ⟨12, true, (315341/1000000)⟩⟩, ⟨.polynomial 44, [89, 85, 16], ⟨27, true, (304319/1000000)⟩⟩, ⟨.polynomial 46, [89, 88, 16], ⟨34, true, (433623/1000000)⟩⟩, ⟨.polynomial 78, [90, 47, 16], ⟨35, true, (72537/100000)⟩⟩, ⟨.polynomial 47, [91, 21, 38], ⟨13, true, (209949/500000)⟩⟩, ⟨.polynomial 50, [90, 8, 75], ⟨14, true, (264737/500000)⟩⟩, ⟨.polynomial 66, [10, 26, 48], ⟨58, true, (454579/1000000)⟩⟩, ⟨.polynomial 52, [86, 29, 49], ⟨258, true, (374033/1000000)⟩⟩]
def state56 : List Endpoint := [⟨258, true, (374033/1000000)⟩, ⟨58, true, (454579/1000000)⟩, ⟨14, true, (264737/500000)⟩, ⟨13, true, (209949/500000)⟩, ⟨35, true, (72537/100000)⟩, ⟨34, true, (433623/1000000)⟩, ⟨27, true, (304319/1000000)⟩, ⟨12, true, (315341/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 53, [20, 50, 15], ⟨568, true, (179687/500000)⟩⟩, ⟨.polynomial 54, [8, 53, 97, 27, 74], ⟨16, true, (1619/12500)⟩⟩, ⟨.polynomial 67, [98, 46, 8, 88, 74], ⟨267, true, (118369/1000000)⟩⟩, ⟨.polynomial 55, [100, 86, 6, 35, 73], ⟨123, true, (208797/1000000)⟩⟩, ⟨.polynomial 8, [8, 88, 38, 51, 75], ⟨358, true, (154923/1000000)⟩⟩, ⟨.polynomial 9, [45, 87, 9, 92, 38], ⟨57, true, (7909/40000)⟩⟩, ⟨.polynomial 58, [101, 5, 97, 27, 67], ⟨56, true, (191247/1000000)⟩⟩, ⟨.polynomial 58, [102, 6, 98, 28, 31], ⟨368, true, (2283/10000)⟩⟩]
def state57 : List Endpoint := [⟨368, true, (2283/10000)⟩, ⟨56, true, (191247/1000000)⟩, ⟨57, true, (7909/40000)⟩, ⟨358, true, (154923/1000000)⟩, ⟨123, true, (208797/1000000)⟩, ⟨267, true, (118369/1000000)⟩, ⟨16, true, (1619/12500)⟩, ⟨568, true, (179687/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 74, [90, 23, 37, 28, 17], ⟨578, true, (100067/1000000)⟩⟩, ⟨.polynomial 69, [43, 89, 10, 93, 71], ⟨48, true, (140237/1000000)⟩⟩, ⟨.polynomial 12, [55, 44, 9, 107, 10, 105, 80], ⟨268, true, (174987/1000000)⟩⟩, ⟨.polynomial 13, [43, 104, 93, 52, 98, 16, 78], ⟨237, true, (38979/250000)⟩⟩, ⟨.polynomial 72, [92, 47, 7, 105, 96, 6, 22], ⟨345, true, (152529/1000000)⟩⟩, ⟨.polynomial 15, [108, 57, 105, 9, 48, 99, 85], ⟨367, true, (175257/1000000)⟩⟩, ⟨.polynomial 59, [19, 100, 99, 110, 16, 104, 83], ⟨246, true, (48879/250000)⟩⟩, ⟨.polynomial 17, [19, 101, 98, 111, 41, 105, 84], ⟨256, true, (206361/1000000)⟩⟩]
def state58 : List Endpoint := [⟨256, true, (206361/1000000)⟩, ⟨246, true, (48879/250000)⟩, ⟨367, true, (175257/1000000)⟩, ⟨345, true, (152529/1000000)⟩, ⟨237, true, (38979/250000)⟩, ⟨268, true, (174987/1000000)⟩, ⟨48, true, (140237/1000000)⟩, ⟨578, true, (100067/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def kept59 : List Endpoint := [⟨256, true, (206361/1000000)⟩, ⟨246, true, (48879/250000)⟩, ⟨367, true, (175257/1000000)⟩, ⟨345, true, (152529/1000000)⟩, ⟨237, true, (38979/250000)⟩, ⟨268, true, (174987/1000000)⟩, ⟨48, true, (140237/1000000)⟩, ⟨578, true, (100067/1000000)⟩, ⟨368, true, (2283/10000)⟩, ⟨56, true, (191247/1000000)⟩, ⟨57, true, (7909/40000)⟩, ⟨358, true, (154923/1000000)⟩, ⟨267, true, (118369/1000000)⟩, ⟨16, true, (1619/12500)⟩, ⟨258, true, (374033/1000000)⟩, ⟨14, true, (264737/500000)⟩, ⟨13, true, (209949/500000)⟩, ⟨35, true, (72537/100000)⟩, ⟨34, true, (433623/1000000)⟩, ⟨27, true, (304319/1000000)⟩, ⟨12, true, (315341/1000000)⟩, ⟨157, true, (17151/125000)⟩, ⟨37, false, (288043/500000)⟩, ⟨27, false, (252973/500000)⟩, ⟨678, true, (135477/1000000)⟩, ⟨156, true, (67383/250000)⟩, ⟨356, false, (568433/1000000)⟩, ⟨478, true, (97941/1000000)⟩, ⟨567, true, (62353/500000)⟩, ⟨356, true, (220887/500000)⟩, ⟨15, true, (314693/1000000)⟩, ⟨235, true, (170921/500000)⟩, ⟨28, true, (359969/1000000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨23, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked59 : references state58 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 29, 30, 31, 32, 33, 34, 36, 37, 42, 48, 53, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept59 := by decide +kernel

def steps59 : List Step := [⟨.polynomial 18, [58, 19, 30, 4, 16, 62, 45], ⟨127, true, (24789/100000)⟩⟩, ⟨.polynomial 19, [59, 33, 31, 65, 17, 15, 46], ⟨128, true, (386881/1000000)⟩⟩, ⟨.polynomial 75, [22, 29, 0, 70, 34, 55, 41], ⟨247, true, (66629/500000)⟩⟩, ⟨.polynomial 22, [75, 28, 34, 16, 20, 64, 51], ⟨136, true, (99131/500000)⟩⟩, ⟨.polynomial 23, [75, 73, 5], ⟨24, true, (95379/250000)⟩⟩, ⟨.polynomial 61, [76, 14, 5], ⟨25, true, (30663/62500)⟩⟩, ⟨.polynomial 62, [77, 19, 67], ⟨12, true, (986/3125)⟩⟩, ⟨.polynomial 70, [78, 74, 19], ⟨27, true, (304369/1000000)⟩⟩]
def state59 : List Endpoint := [⟨27, true, (304369/1000000)⟩, ⟨12, true, (986/3125)⟩, ⟨25, true, (30663/62500)⟩, ⟨24, true, (95379/250000)⟩, ⟨136, true, (99131/500000)⟩, ⟨247, true, (66629/500000)⟩, ⟨128, true, (386881/1000000)⟩, ⟨127, true, (24789/100000)⟩] ++ kept59
theorem checked59 : replayWithCorners facts clauses kept59 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 24, [79, 74, 13], ⟨28, true, (360987/1000000)⟩⟩, ⟨.polynomial 77, [79, 18, 38], ⟨35, true, (726021/1000000)⟩⟩, ⟨.polynomial 27, [80, 77, 12], ⟨37, true, (361257/1000000)⟩⟩, ⟨.polynomial 28, [81, 77, 19], ⟨38, true, (4143/10000)⟩⟩, ⟨.polynomial 63, [45, 12, 38], ⟨235, false, (14271/25000)⟩⟩, ⟨.polynomial 30, [17, 75, 70], ⟨235, true, (85479/250000)⟩⟩, ⟨.polynomial 76, [42, 21, 38], ⟨568, true, (1441/4000)⟩⟩, ⟨.polynomial 71, [6, 38], ⟨278, true, (182453/1000000)⟩⟩]
def state60 : List Endpoint := [⟨278, true, (182453/1000000)⟩, ⟨568, true, (1441/4000)⟩, ⟨235, true, (85479/250000)⟩, ⟨235, false, (14271/25000)⟩, ⟨38, true, (4143/10000)⟩, ⟨37, true, (361257/1000000)⟩, ⟨35, true, (726021/1000000)⟩, ⟨28, true, (360987/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 73, [4, 38], ⟨378, true, (180993/1000000)⟩⟩, ⟨.polynomial 32, [6, 60], ⟨78, true, (78999/500000)⟩⟩, ⟨.polynomial 33, [4, 56], ⟨234, true, (55649/500000)⟩⟩, ⟨.polynomial 34, [12], ⟨15, true, (986/3125)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [68, 20, 29, 91, 13, 0], ⟨16, true, (129979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [68, 82, 0, 92, 69, 1], ⟨56, false, (326177/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [69, 83, 1, 93, 14, 21], ⟨267, true, (118503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [70, 84, 2, 94, 41, 4, 83], ⟨346, true, (247651/1000000)⟩⟩]
def state61 : List Endpoint := [⟨346, true, (247651/1000000)⟩, ⟨267, true, (118503/1000000)⟩, ⟨56, false, (326177/1000000)⟩, ⟨16, true, (129979/1000000)⟩, ⟨15, true, (986/3125)⟩, ⟨234, true, (55649/500000)⟩, ⟨78, true, (78999/500000)⟩, ⟨378, true, (180993/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [71, 85, 3, 95, 14, 10, 82], ⟨356, true, (11051/25000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [72, 86, 4, 96, 35, 87, 46], ⟨567, true, (124957/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [71, 1, 35, 96, 32, 85, 81], ⟨468, true, (58411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [72, 84, 37, 16, 33, 86, 82], ⟨478, true, (24503/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [71, 36, 94, 98, 73, 39], ⟨356, false, (568223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [72, 37, 95, 99, 9, 87, 79], ⟨156, true, (67523/250000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [72, 86, 40, 98, 96, 3, 15], ⟨678, true, (135847/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [18, 88, 93, 35, 66, 79], ⟨27, false, (25287/50000)⟩⟩]
def state62 : List Endpoint := [⟨27, false, (25287/50000)⟩, ⟨678, true, (135847/1000000)⟩, ⟨156, true, (67523/250000)⟩, ⟨356, false, (568223/1000000)⟩, ⟨478, true, (24503/250000)⟩, ⟨468, true, (58411/500000)⟩, ⟨567, true, (124957/1000000)⟩, ⟨356, true, (11051/25000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def kept63 : List Endpoint := [⟨27, false, (25287/50000)⟩, ⟨678, true, (135847/1000000)⟩, ⟨156, true, (67523/250000)⟩, ⟨356, false, (568223/1000000)⟩, ⟨478, true, (24503/250000)⟩, ⟨567, true, (124957/1000000)⟩, ⟨356, true, (11051/25000)⟩, ⟨346, true, (247651/1000000)⟩, ⟨267, true, (118503/1000000)⟩, ⟨56, false, (326177/1000000)⟩, ⟨16, true, (129979/1000000)⟩, ⟨15, true, (986/3125)⟩, ⟨78, true, (78999/500000)⟩, ⟨378, true, (180993/1000000)⟩, ⟨278, true, (182453/1000000)⟩, ⟨235, true, (85479/250000)⟩, ⟨235, false, (14271/25000)⟩, ⟨38, true, (4143/10000)⟩, ⟨37, true, (361257/1000000)⟩, ⟨35, true, (726021/1000000)⟩, ⟨28, true, (360987/1000000)⟩, ⟨12, true, (986/3125)⟩, ⟨25, true, (30663/62500)⟩, ⟨24, true, (95379/250000)⟩, ⟨136, true, (99131/500000)⟩, ⟨247, true, (66629/500000)⟩, ⟨127, true, (24789/100000)⟩, ⟨256, true, (206361/1000000)⟩, ⟨367, true, (175257/1000000)⟩, ⟨345, true, (152529/1000000)⟩, ⟨237, true, (38979/250000)⟩, ⟨578, true, (100067/1000000)⟩, ⟨56, true, (191247/1000000)⟩, ⟨14, true, (264737/500000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked63 : references state62 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 39, 41, 47, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept63 := by decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [16, 57, 62, 30, 72, 45], ⟨37, false, (2303/4000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [17, 58, 63, 31, 23, 20], ⟨57, true, (19821/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [40, 58, 64, 27, 23, 35, 13], ⟨17, true, (344357/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [6, 8, 31, 60, 20, 43, 69], ⟨78, false, (433963/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [7, 9, 32, 61, 7], ⟨367, false, (175133/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [8, 10, 33, 62, 63, 7], ⟨157, true, (68769/500000)⟩⟩, ⟨.polynomial 43, [77, 16, 67], ⟨12, true, (315979/1000000)⟩⟩, ⟨.polynomial 44, [78, 74, 15], ⟨27, true, (304503/1000000)⟩⟩]
def state63 : List Endpoint := [⟨27, true, (304503/1000000)⟩, ⟨12, true, (315979/1000000)⟩, ⟨157, true, (68769/500000)⟩, ⟨367, false, (175133/500000)⟩, ⟨78, false, (433963/1000000)⟩, ⟨17, true, (344357/1000000)⟩, ⟨57, true, (19821/100000)⟩, ⟨37, false, (2303/4000)⟩] ++ kept63
theorem checked63 : replayWithCorners facts clauses kept63 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 46, [78, 77, 15], ⟨34, true, (433651/1000000)⟩⟩, ⟨.polynomial 78, [79, 41, 15], ⟨35, true, (726287/1000000)⟩⟩, ⟨.polynomial 47, [80, 20, 34], ⟨13, true, (421241/1000000)⟩⟩, ⟨.polynomial 50, [79, 8, 64], ⟨14, true, (530357/1000000)⟩⟩, ⟨.polynomial 66, [10, 24, 43], ⟨58, true, (18251/40000)⟩⟩, ⟨.polynomial 52, [75, 27, 44], ⟨258, true, (2347/6250)⟩⟩, ⟨.polynomial 53, [19, 45, 15], ⟨568, true, (360871/1000000)⟩⟩, ⟨.polynomial 54, [8, 47, 86, 26, 63], ⟨16, true, (65053/500000)⟩⟩]
def state64 : List Endpoint := [⟨16, true, (65053/500000)⟩, ⟨568, true, (360871/1000000)⟩, ⟨258, true, (2347/6250)⟩, ⟨58, true, (18251/40000)⟩, ⟨14, true, (530357/1000000)⟩, ⟨13, true, (421241/1000000)⟩, ⟨35, true, (726287/1000000)⟩, ⟨34, true, (433651/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 67, [87, 42, 8, 77, 63], ⟨267, true, (29633/250000)⟩⟩, ⟨.polynomial 55, [89, 75, 6, 32, 62], ⟨123, true, (52339/250000)⟩⟩, ⟨.polynomial 8, [8, 77, 35, 47, 64], ⟨358, true, (38941/250000)⟩⟩, ⟨.polynomial 9, [41, 76, 9, 81, 35], ⟨57, true, (198253/1000000)⟩⟩, ⟨.polynomial 58, [90, 5, 86, 26, 56], ⟨56, true, (47917/250000)⟩⟩, ⟨.polynomial 58, [91, 6, 87, 27, 30], ⟨368, true, (228927/1000000)⟩⟩, ⟨.polynomial 74, [79, 23, 35, 27, 17], ⟨578, true, (50319/500000)⟩⟩, ⟨.polynomial 69, [40, 78, 10, 82, 60], ⟨48, true, (140663/1000000)⟩⟩]
def state65 : List Endpoint := [⟨48, true, (140663/1000000)⟩, ⟨578, true, (50319/500000)⟩, ⟨368, true, (228927/1000000)⟩, ⟨56, true, (47917/250000)⟩, ⟨57, true, (198253/1000000)⟩, ⟨358, true, (38941/250000)⟩, ⟨123, true, (52339/250000)⟩, ⟨267, true, (29633/250000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 12, [51, 41, 9, 96, 10, 94, 69], ⟨268, true, (43919/250000)⟩⟩, ⟨.polynomial 13, [40, 93, 82, 48, 87, 16, 67], ⟨237, true, (77977/500000)⟩⟩, ⟨.polynomial 72, [81, 44, 7, 94, 85, 6, 22], ⟨345, true, (76643/500000)⟩⟩, ⟨.polynomial 15, [97, 53, 94, 9, 45, 88, 74], ⟨367, true, (175633/1000000)⟩⟩, ⟨.polynomial 59, [19, 89, 88, 99, 16, 93, 72], ⟨246, true, (48911/250000)⟩⟩, ⟨.polynomial 17, [19, 90, 87, 100, 40, 94, 73], ⟨256, true, (206607/1000000)⟩⟩, ⟨.polynomial 18, [88, 22, 41, 4, 19, 92, 75], ⟨127, true, (248283/1000000)⟩⟩, ⟨.polynomial 19, [89, 51, 42, 95, 20, 17, 76], ⟨128, true, (311/800)⟩⟩]
def state66 : List Endpoint := [⟨128, true, (311/800)⟩, ⟨127, true, (248283/1000000)⟩, ⟨256, true, (206607/1000000)⟩, ⟨246, true, (48911/250000)⟩, ⟨367, true, (175633/1000000)⟩, ⟨345, true, (76643/500000)⟩, ⟨237, true, (77977/500000)⟩, ⟨268, true, (43919/250000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨128, true, (311/800)⟩, ⟨127, true, (248283/1000000)⟩, ⟨256, true, (206607/1000000)⟩, ⟨246, true, (48911/250000)⟩, ⟨367, true, (175633/1000000)⟩, ⟨345, true, (76643/500000)⟩, ⟨237, true, (77977/500000)⟩, ⟨268, true, (43919/250000)⟩, ⟨48, true, (140663/1000000)⟩, ⟨578, true, (50319/500000)⟩, ⟨368, true, (228927/1000000)⟩, ⟨56, true, (47917/250000)⟩, ⟨57, true, (198253/1000000)⟩, ⟨358, true, (38941/250000)⟩, ⟨267, true, (29633/250000)⟩, ⟨16, true, (65053/500000)⟩, ⟨14, true, (530357/1000000)⟩, ⟨35, true, (726287/1000000)⟩, ⟨34, true, (433651/1000000)⟩, ⟨12, true, (315979/1000000)⟩, ⟨157, true, (68769/500000)⟩, ⟨17, true, (344357/1000000)⟩, ⟨37, false, (2303/4000)⟩, ⟨27, false, (25287/50000)⟩, ⟨678, true, (135847/1000000)⟩, ⟨156, true, (67523/250000)⟩, ⟨356, false, (568223/1000000)⟩, ⟨478, true, (24503/250000)⟩, ⟨567, true, (124957/1000000)⟩, ⟨356, true, (11051/25000)⟩, ⟨235, true, (85479/250000)⟩, ⟨38, true, (4143/10000)⟩, ⟨28, true, (360987/1000000)⟩, ⟨236, false, (3262/15625)⟩, ⟨19, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 20, 22, 23, 25, 26, 29, 31, 32, 33, 34, 35, 36, 37, 38, 47, 49, 52, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 75, [19, 27, 0, 67, 32, 52, 38], ⟨247, true, (133727/1000000)⟩⟩, ⟨.polynomial 79, [18, 28, 14, 68, 32, 56, 40], ⟨347, true, (141701/1000000)⟩⟩, ⟨.polynomial 22, [73, 27, 32, 17, 19, 62, 49], ⟨136, true, (99383/500000)⟩⟩, ⟨.polynomial 23, [73, 71, 6], ⟨24, true, (95411/250000)⟩⟩, ⟨.polynomial 61, [74, 15, 6], ⟨25, true, (19651/40000)⟩⟩, ⟨.polynomial 62, [75, 20, 65], ⟨12, true, (158053/500000)⟩⟩, ⟨.polynomial 70, [76, 72, 20], ⟨27, true, (76133/250000)⟩⟩, ⟨.polynomial 24, [77, 72, 14], ⟨28, true, (90419/250000)⟩⟩]
def state67 : List Endpoint := [⟨28, true, (90419/250000)⟩, ⟨27, true, (76133/250000)⟩, ⟨12, true, (158053/500000)⟩, ⟨25, true, (19651/40000)⟩, ⟨24, true, (95411/250000)⟩, ⟨136, true, (99383/500000)⟩, ⟨347, true, (141701/1000000)⟩, ⟨247, true, (133727/1000000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 77, [77, 19, 37], ⟨35, true, (181677/250000)⟩⟩, ⟨.polynomial 27, [78, 75, 13], ⟨37, true, (361633/1000000)⟩⟩, ⟨.polynomial 28, [79, 75, 20], ⟨38, true, (414927/1000000)⟩⟩, ⟨.polynomial 63, [44, 13, 37], ⟨235, false, (35649/62500)⟩⟩, ⟨.polynomial 30, [18, 73, 68], ⟨235, true, (170977/500000)⟩⟩, ⟨.polynomial 76, [41, 22, 37], ⟨568, true, (180721/500000)⟩⟩, ⟨.polynomial 71, [6, 37], ⟨278, true, (91437/500000)⟩⟩, ⟨.polynomial 73, [4, 37], ⟨378, true, (181403/1000000)⟩⟩]
def state68 : List Endpoint := [⟨378, true, (181403/1000000)⟩, ⟨278, true, (91437/500000)⟩, ⟨568, true, (180721/500000)⟩, ⟨235, true, (170977/500000)⟩, ⟨235, false, (35649/62500)⟩, ⟨38, true, (414927/1000000)⟩, ⟨37, true, (361633/1000000)⟩, ⟨35, true, (181677/250000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 32, [6, 58], ⟨78, true, (158163/1000000)⟩⟩, ⟨.polynomial 80, [38, 51], ⟨79, true, (260539/1000000)⟩⟩, ⟨.polynomial 33, [5, 55], ⟨234, true, (11131/100000)⟩⟩, ⟨.polynomial 34, [13], ⟨15, true, (158053/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [67, 22, 31, 90, 14, 0], ⟨16, true, (130413/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,5, false⟩, [67, 81, 0, 91, 68, 1], ⟨56, false, (326051/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [68, 82, 1, 92, 15, 23], ⟨267, true, (59311/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [69, 83, 2, 93, 41, 4, 82], ⟨346, true, (15479/62500)⟩⟩]
def state69 : List Endpoint := [⟨346, true, (15479/62500)⟩, ⟨267, true, (59311/500000)⟩, ⟨56, false, (326051/1000000)⟩, ⟨16, true, (130413/1000000)⟩, ⟨15, true, (158053/500000)⟩, ⟨234, true, (11131/100000)⟩, ⟨79, true, (260539/1000000)⟩, ⟨78, true, (158163/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [70, 84, 3, 94, 15, 11, 81], ⟨356, true, (442209/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 5,7, true⟩, [71, 85, 4, 95, 37, 86, 45], ⟨567, true, (62571/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 1, 37, 95, 34, 84, 80], ⟨468, true, (58523/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [71, 83, 39, 17, 35, 85, 81], ⟨478, true, (98057/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 3,5, true⟩, [70, 38, 93, 97, 72, 41], ⟨356, false, (568087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [71, 39, 94, 98, 96, 27, 1], ⟨467, true, (20337/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [72, 40, 95, 99, 10, 87, 79], ⟨156, true, (270481/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [72, 86, 43, 98, 96, 4, 17], ⟨678, true, (13609/100000)⟩⟩]
def state70 : List Endpoint := [⟨678, true, (13609/100000)⟩, ⟨156, true, (270481/1000000)⟩, ⟨467, true, (20337/200000)⟩, ⟨356, false, (568087/1000000)⟩, ⟨478, true, (98057/1000000)⟩, ⟨468, true, (58523/500000)⟩, ⟨567, true, (62571/500000)⟩, ⟨356, true, (442209/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨678, true, (13609/100000)⟩, ⟨156, true, (270481/1000000)⟩, ⟨467, true, (20337/200000)⟩, ⟨356, false, (568087/1000000)⟩, ⟨478, true, (98057/1000000)⟩, ⟨567, true, (62571/500000)⟩, ⟨356, true, (442209/1000000)⟩, ⟨346, true, (15479/62500)⟩, ⟨267, true, (59311/500000)⟩, ⟨56, false, (326051/1000000)⟩, ⟨16, true, (130413/1000000)⟩, ⟨15, true, (158053/500000)⟩, ⟨79, true, (260539/1000000)⟩, ⟨78, true, (158163/1000000)⟩, ⟨378, true, (181403/1000000)⟩, ⟨278, true, (91437/500000)⟩, ⟨235, true, (170977/500000)⟩, ⟨235, false, (35649/62500)⟩, ⟨38, true, (414927/1000000)⟩, ⟨37, true, (361633/1000000)⟩, ⟨35, true, (181677/250000)⟩, ⟨28, true, (90419/250000)⟩, ⟨12, true, (158053/500000)⟩, ⟨25, true, (19651/40000)⟩, ⟨24, true, (95411/250000)⟩, ⟨136, true, (99383/500000)⟩, ⟨247, true, (133727/1000000)⟩, ⟨127, true, (248283/1000000)⟩, ⟨256, true, (206607/1000000)⟩, ⟨367, true, (175633/1000000)⟩, ⟨345, true, (76643/500000)⟩, ⟨237, true, (77977/500000)⟩, ⟨578, true, (50319/500000)⟩, ⟨56, true, (47917/250000)⟩, ⟨14, true, (530357/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨368, false, (194791/500000)⟩, ⟨358, false, (31657/55000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 31, 33, 34, 36, 37, 38, 41, 43, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [17, 56, 60, 31, 70, 45], ⟨37, false, (57551/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [18, 57, 61, 32, 24, 21], ⟨57, true, (198589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [40, 57, 62, 28, 24, 36, 13], ⟨17, true, (344983/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [6, 8, 32, 59, 6], ⟨367, false, (69989/200000)⟩⟩, ⟨.polynomial 43, [73, 14, 63], ⟨12, true, (316413/1000000)⟩⟩, ⟨.polynomial 44, [74, 70, 13], ⟨27, true, (152311/500000)⟩⟩, ⟨.polynomial 46, [74, 73, 13], ⟨34, true, (6776/15625)⟩⟩, ⟨.polynomial 78, [75, 40, 13], ⟨35, true, (726877/1000000)⟩⟩]
def state71 : List Endpoint := [⟨35, true, (726877/1000000)⟩, ⟨34, true, (6776/15625)⟩, ⟨27, true, (152311/500000)⟩, ⟨12, true, (316413/1000000)⟩, ⟨367, false, (69989/200000)⟩, ⟨17, true, (344983/1000000)⟩, ⟨57, true, (198589/1000000)⟩, ⟨37, false, (57551/100000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 47, [76, 18, 33], ⟨13, true, (422179/1000000)⟩⟩, ⟨.polynomial 50, [75, 6, 61], ⟨14, true, (530983/1000000)⟩⟩, ⟨.polynomial 81, [76, 22, 60], ⟨49, true, (446539/1000000)⟩⟩, ⟨.polynomial 66, [9, 24, 43], ⟨58, true, (45739/100000)⟩⟩, ⟨.polynomial 52, [72, 27, 44], ⟨258, true, (5883/15625)⟩⟩, ⟨.polynomial 82, [68, 15, 18], ⟨456, true, (319827/1000000)⟩⟩, ⟨.polynomial 53, [19, 46, 14], ⟨568, true, (36187/100000)⟩⟩, ⟨.polynomial 54, [10, 48, 84, 26, 63], ⟨16, true, (65249/500000)⟩⟩]
def state72 : List Endpoint := [⟨16, true, (65249/500000)⟩, ⟨568, true, (36187/100000)⟩, ⟨456, true, (319827/1000000)⟩, ⟨258, true, (5883/15625)⟩, ⟨58, true, (45739/100000)⟩, ⟨49, true, (446539/1000000)⟩, ⟨14, true, (530983/1000000)⟩, ⟨13, true, (422179/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 67, [85, 43, 10, 75, 63], ⟨267, true, (118641/1000000)⟩⟩, ⟨.polynomial 55, [87, 74, 8, 33, 62], ⟨123, true, (10487/50000)⟩⟩, ⟨.polynomial 8, [10, 76, 36, 48, 64], ⟨358, true, (156317/1000000)⟩⟩, ⟨.polynomial 9, [42, 75, 11, 79, 36], ⟨57, true, (198617/1000000)⟩⟩, ⟨.polynomial 58, [88, 5, 84, 26, 56], ⟨56, true, (191947/1000000)⟩⟩, ⟨.polynomial 58, [89, 6, 85, 27, 30], ⟨368, true, (57337/250000)⟩⟩, ⟨.polynomial 74, [78, 22, 36, 27, 18], ⟨578, true, (101037/1000000)⟩⟩, ⟨.polynomial 69, [41, 77, 11, 81, 60], ⟨48, true, (28189/200000)⟩⟩]
def state73 : List Endpoint := [⟨48, true, (28189/200000)⟩, ⟨578, true, (101037/1000000)⟩, ⟨368, true, (57337/250000)⟩, ⟨56, true, (191947/1000000)⟩, ⟨57, true, (198617/1000000)⟩, ⟨358, true, (156317/1000000)⟩, ⟨123, true, (10487/50000)⟩, ⟨267, true, (118641/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 12, [52, 42, 9, 94, 11, 92, 69], ⟨268, true, (22019/125000)⟩⟩, ⟨.polynomial 13, [41, 91, 81, 49, 85, 18, 67], ⟨237, true, (77989/500000)⟩⟩, ⟨.polynomial 15, [94, 53, 91, 8, 45, 85, 73], ⟨367, true, (175881/1000000)⟩⟩, ⟨.polynomial 17, [19, 86, 84, 96, 38, 90, 71], ⟨256, true, (206773/1000000)⟩⟩, ⟨.polynomial 19, [85, 49, 39, 90, 19, 15, 73], ⟨128, true, (15601/40000)⟩⟩, ⟨.polynomial 75, [24, 33, 0, 95, 50, 81, 68], ⟨247, true, (26809/200000)⟩⟩, ⟨.polynomial 79, [22, 34, 11, 96, 48, 85, 70], ⟨347, true, (14193/100000)⟩⟩, ⟨.polynomial 22, [101, 32, 47, 15, 23, 90, 79], ⟨136, true, (199099/1000000)⟩⟩]
def state74 : List Endpoint := [⟨136, true, (199099/1000000)⟩, ⟨347, true, (14193/100000)⟩, ⟨247, true, (26809/200000)⟩, ⟨128, true, (15601/40000)⟩, ⟨256, true, (206773/1000000)⟩, ⟨367, true, (175881/1000000)⟩, ⟨237, true, (77989/500000)⟩, ⟨268, true, (22019/125000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨136, true, (199099/1000000)⟩, ⟨347, true, (14193/100000)⟩, ⟨247, true, (26809/200000)⟩, ⟨256, true, (206773/1000000)⟩, ⟨367, true, (175881/1000000)⟩, ⟨237, true, (77989/500000)⟩, ⟨268, true, (22019/125000)⟩, ⟨48, true, (28189/200000)⟩, ⟨578, true, (101037/1000000)⟩, ⟨368, true, (57337/250000)⟩, ⟨56, true, (191947/1000000)⟩, ⟨57, true, (198617/1000000)⟩, ⟨267, true, (118641/1000000)⟩, ⟨16, true, (65249/500000)⟩, ⟨456, true, (319827/1000000)⟩, ⟨49, true, (446539/1000000)⟩, ⟨14, true, (530983/1000000)⟩, ⟨34, true, (6776/15625)⟩, ⟨17, true, (344983/1000000)⟩, ⟨37, false, (57551/100000)⟩, ⟨678, true, (13609/100000)⟩, ⟨567, true, (62571/500000)⟩, ⟨356, true, (442209/1000000)⟩, ⟨15, true, (158053/500000)⟩, ⟨78, true, (158163/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 21, 22, 25, 29, 31, 32, 37, 38, 43, 45, 67, 70, 73, 74, 75, 77, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 100, 101] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 62, [50, 13, 42], ⟨12, true, (158249/500000)⟩⟩, ⟨.polynomial 70, [51, 48, 13], ⟨27, true, (304641/1000000)⟩⟩, ⟨.polynomial 24, [52, 48, 8], ⟨28, true, (45269/125000)⟩⟩, ⟨.polynomial 77, [52, 13, 25], ⟨35, true, (181789/250000)⟩⟩, ⟨.polynomial 27, [53, 51, 8], ⟨37, true, (361881/1000000)⟩⟩, ⟨.polynomial 28, [54, 51, 14], ⟨38, true, (103837/250000)⟩⟩, ⟨.polynomial 83, [29, 31, 39], ⟨59, true, (80053/500000)⟩⟩, ⟨.polynomial 29, [18, 31, 15], ⟨58, true, (457817/1000000)⟩⟩]
def state75 : List Endpoint := [⟨58, true, (457817/1000000)⟩, ⟨59, true, (80053/500000)⟩, ⟨38, true, (103837/250000)⟩, ⟨37, true, (361881/1000000)⟩, ⟨35, true, (181789/250000)⟩, ⟨28, true, (45269/125000)⟩, ⟨27, true, (304641/1000000)⟩, ⟨12, true, (158249/500000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 30, [13, 51, 47], ⟨235, true, (170989/500000)⟩⟩, ⟨.polynomial 64, [11, 52, 47], ⟨245, true, (64009/200000)⟩⟩, ⟨.polynomial 76, [31, 18, 30], ⟨568, true, (362269/1000000)⟩⟩, ⟨.polynomial 73, [5, 30], ⟨378, true, (36337/200000)⟩⟩, ⟨.polynomial 34, [11], ⟨15, true, (158249/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 0,1, true⟩, [45, 16, 23, 63, 12, 0], ⟨16, true, (130703/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 0,2, true⟩, [45, 56, 0, 64, 45], ⟨26, false, (26213/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,5, false⟩, [46, 57, 1, 65, 11, 6, 55], ⟨356, true, (442319/1000000)⟩⟩]
def state76 : List Endpoint := [⟨356, true, (442319/1000000)⟩, ⟨26, false, (26213/125000)⟩, ⟨16, true, (130703/1000000)⟩, ⟨15, true, (158249/500000)⟩, ⟨378, true, (36337/200000)⟩, ⟨568, true, (362269/1000000)⟩, ⟨245, true, (64009/200000)⟩, ⟨235, true, (170989/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 0, 26, 65, 23, 57, 53], ⟨468, true, (23439/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [47, 56, 28, 12, 24, 58, 54], ⟨478, true, (98087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 4,7, false⟩, [47, 27, 64, 67, 66, 19, 0], ⟨467, true, (101727/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 6,8, false⟩, [47, 57, 30, 67, 65, 2, 8], ⟨678, true, (136257/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [47, 55, 38, 68, 13, 56, 53], ⟨579, true, (12661/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [47, 59, 64, 23, 20, 37, 8], ⟨17, true, (172703/500000)⟩⟩]
def state77 : List Endpoint := [⟨17, true, (172703/500000)⟩, ⟨579, true, (12661/125000)⟩, ⟨678, true, (136257/1000000)⟩, ⟨467, true, (101727/1000000)⟩, ⟨478, true, (98087/1000000)⟩, ⟨468, true, (23439/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10]), ((-45269/125000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-158249/500000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-103837/250000),[])]
def factor3 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-6776/15625),[])]
def factor4 : Polynomial := [(1,[2]), (-1,[0, 2]), (1,[0, 4]), ((-181789/250000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-28189/200000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-457817/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-446539/1000000),[])]
def factor8 : Polynomial := [(1,[2]), (-1,[1]), ((-170989/500000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [((135991/200000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor11 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), ((907/1000),[]), (1,[3, 10])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((26213/125000),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-57337/250000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((680173/1000000),[]), (1,[3, 6])]
def factor19 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-130703/1000000),[])]
def factor20 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-199099/1000000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6]), ((-191947/1000000),[])]
def factor22 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-304641/1000000),[])]
def factor23 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-77989/500000),[])]
def factor24 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-36337/200000),[])]
def factor25 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-98087/1000000),[])]
def factor26 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-12661/125000),[])]
def factor27 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-172703/500000),[])]
def factor28 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-136257/1000000),[])]
def factor30 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-101727/1000000),[])]
def factor31 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor36 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[5]),(-1,[3])]
def factor38 : Polynomial := [(1,[4]),(-1,[1])]
def factor39 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), ((-93/250),[])]
def factor40 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), ((-93/250),[]), (-1,[12]), (1,[12, 13])]
def factor41 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨28, true, (45269/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,8) true hs (by decide) (by decide +kernel)
    change (((45269/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (158249/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((158249/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (103837/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((103837/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (6776/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((6776/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨35, true, (181789/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change (((181789/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,5)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (28189/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((28189/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (457817/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((457817/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (446539/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((446539/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (170989/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((170989/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨245, true, (64009/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((64009/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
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
  · have he := hb (⟨26, false, (26213/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((26213/125000):ℚ):ℝ) at he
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
  · have he := hb (⟨368, true, (57337/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((57337/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (319827/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((319827/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (130703/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((130703/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (199099/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((199099/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨56, true, (191947/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,6) false hs (by decide) (by decide +kernel)
    change (((191947/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (304641/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((304641/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (77989/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((77989/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (36337/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((36337/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (98087/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((98087/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (12661/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((12661/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (172703/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((172703/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨678, true, (136257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((136257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (101727/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((101727/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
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
  · have he := p.depth_factors.2
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 3).2.2.2) (p.square 3).1
    change 0 ≤ (1-(X 3).2)*(X 3).1 at hExtra
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.depth_factors.2
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((135953/500000),(16331/50000)), ((219019/500000),(20319/40000)), ((7623/10000),(392873/500000)), ((819099/1000000),(411067/500000)), ((637599/1000000),(646371/1000000)), ((819099/1000000),(411067/500000)), ((203217/1000000),(271741/1000000)), ((12487/50000),(17893/62500)), ((52041/100000),(132077/200000)), ((620867/1000000),(780307/1000000)), ((492217/500000),1), ((8557/20000),(58833/125000)), ((31/251),(66139/500000)), ((871903/1000000),1)]

def box0 : Box := [((31/251),(16331/50000)), ((210161/500000),(31657/55000)), ((2046/3125),(220/251)), ((113759/200000),(220/251)), ((23343/55000),(220/251)), ((33669/50000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((78649/125000),1), ((8557/20000),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,10,true,(78649/125000)⟩, ⟨1,0,false,(16331/50000)⟩, ⟨1,1,true,(210161/500000)⟩, ⟨1,5,true,(33669/50000)⟩, ⟨2,11,true,(8557/20000)⟩, ⟨3,3,true,(448747/1000000)⟩, ⟨4,2,true,(2046/3125)⟩, ⟨5,3,true,(113759/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(16331/50000)), ((210161/500000),(534517/1000000)), ((7623/10000),(792709/1000000)), ((588283/1000000),(220/251)), ((23343/55000),(861663/1000000)), ((33669/50000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((809389/1000000),1), ((8557/20000),(31657/55000)), ((31/251),(31657/55000)), ((7813/12500),1)]
def cutGroup1 : List Cut := [⟨6,10,true,(669697/1000000)⟩, ⟨7,13,true,(7813/12500)⟩, ⟨8,1,false,(534517/1000000)⟩, ⟨8,2,true,(7623/10000)⟩, ⟨9,3,true,(588283/1000000)⟩, ⟨9,10,true,(809389/1000000)⟩, ⟨10,4,false,(861663/1000000)⟩, ⟨11,2,false,(792709/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(16331/50000)), ((210161/500000),(534517/1000000)), ((7623/10000),(792709/1000000)), ((819099/1000000),(220/251)), ((23343/55000),(398497/500000)), ((33669/50000),(861913/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((492217/500000),1), ((8557/20000),(97049/200000)), ((31/251),(25613/50000)), ((840683/1000000),1)]
def cutGroup2 : List Cut := [⟨11,3,true,(819099/1000000)⟩, ⟨11,10,true,(492217/500000)⟩, ⟨11,11,false,(97049/200000)⟩, ⟨12,4,false,(398497/500000)⟩, ⟨13,13,true,(784377/1000000)⟩, ⟨14,5,false,(861913/1000000)⟩, ⟨14,12,false,(25613/50000)⟩, ⟨14,13,true,(840683/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(16331/50000)), ((210161/500000),(534517/1000000)), ((7623/10000),(792709/1000000)), ((819099/1000000),(220/251)), ((23343/55000),(143351/200000)), ((33669/50000),(861913/1000000)), ((88503/500000),(13281/40000)), ((12487/50000),(104573/250000)), ((31/251),(220/251)), ((31/251),(220/251)), ((492217/500000),1), ((8557/20000),(97049/200000)), ((31/251),(25613/50000)), ((840683/1000000),1)]
def cutGroup3 : List Cut := [⟨15,7,false,(18239/25000)⟩, ⟨16,7,true,(12487/50000)⟩, ⟨17,6,false,(161759/250000)⟩, ⟨18,4,false,(143351/200000)⟩, ⟨18,7,false,(134729/250000)⟩, ⟨19,6,true,(88503/500000)⟩, ⟨20,6,false,(13281/40000)⟩, ⟨20,7,false,(104573/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(16331/50000)), ((210161/500000),(534517/1000000)), ((7623/10000),(792709/1000000)), ((819099/1000000),(220/251)), ((23343/55000),(143351/200000)), ((33669/50000),(861913/1000000)), ((203217/1000000),(13281/40000)), ((12487/50000),(401151/1000000)), ((467771/1000000),(781371/1000000)), ((418859/1000000),(170477/200000)), ((492217/500000),1), ((8557/20000),(97049/200000)), ((31/251),(25613/50000)), ((840683/1000000),1)]
def cutGroup4 : List Cut := [⟨21,6,true,(203217/1000000)⟩, ⟨21,7,false,(401151/1000000)⟩, ⟨22,9,true,(360969/1000000)⟩, ⟨23,9,true,(418859/1000000)⟩, ⟨24,8,false,(824607/1000000)⟩, ⟨25,8,false,(781371/1000000)⟩, ⟨26,9,false,(170477/200000)⟩, ⟨27,8,true,(467771/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((135953/500000),(16331/50000)), ((219019/500000),(534517/1000000)), ((7623/10000),(792709/1000000)), ((819099/1000000),(220/251)), ((23343/55000),(143351/200000)), ((683641/1000000),(861913/1000000)), ((203217/1000000),(13281/40000)), ((12487/50000),(17893/62500)), ((467771/1000000),(781371/1000000)), ((64717/125000),(780307/1000000)), ((492217/500000),1), ((8557/20000),(97049/200000)), ((31/251),(25613/50000)), ((840683/1000000),1)]
def cutGroup5 : List Cut := [⟨28,9,true,(425793/1000000)⟩, ⟨29,9,true,(239943/500000)⟩, ⟨30,9,true,(64717/125000)⟩, ⟨31,9,false,(780307/1000000)⟩, ⟨32,0,true,(135953/500000)⟩, ⟨32,7,false,(17893/62500)⟩, ⟨33,1,true,(219019/500000)⟩, ⟨33,5,true,(683641/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((135953/500000),(16331/50000)), ((219019/500000),(534517/1000000)), ((7623/10000),(792709/1000000)), ((819099/1000000),(861913/1000000)), ((219019/500000),(646371/1000000)), ((819099/1000000),(861913/1000000)), ((203217/1000000),(271741/1000000)), ((12487/50000),(17893/62500)), ((52041/100000),(132077/200000)), ((620867/1000000),(780307/1000000)), ((492217/500000),1), ((8557/20000),(97049/200000)), ((31/251),(25613/50000)), ((840683/1000000),1)]
def cutGroup6 : List Cut := [⟨33,6,false,(271741/1000000)⟩, ⟨34,8,false,(132077/200000)⟩, ⟨35,9,true,(620867/1000000)⟩, ⟨36,4,false,(646371/1000000)⟩, ⟨36,8,true,(52041/100000)⟩, ⟨37,3,false,(861913/1000000)⟩, ⟨37,5,true,(819099/1000000)⟩, ⟨38,4,true,(219019/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((135953/500000),(16331/50000)), ((219019/500000),(20319/40000)), ((7623/10000),(392873/500000)), ((819099/1000000),(411067/500000)), ((637599/1000000),(646371/1000000)), ((819099/1000000),(861913/1000000)), ((203217/1000000),(271741/1000000)), ((12487/50000),(17893/62500)), ((52041/100000),(132077/200000)), ((620867/1000000),(780307/1000000)), ((492217/500000),1), ((8557/20000),(58833/125000)), ((31/251),(25613/50000)), ((871903/1000000),1)]
def cutGroup7 : List Cut := [⟨39,4,true,(510923/1000000)⟩, ⟨39,13,true,(423713/500000)⟩, ⟨40,13,true,(871903/1000000)⟩, ⟨41,1,false,(20319/40000)⟩, ⟨42,2,false,(392873/500000)⟩, ⟨42,11,false,(58833/125000)⟩, ⟨43,3,false,(411067/500000)⟩, ⟨43,4,true,(637599/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨43,12,false,(66139/500000)⟩, ⟨44,5,false,(411067/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
  have hbox := refineBox_sound hbox hf cutCheck8
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor45.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor45 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hkept59 := retain_endpoints hstate58 retainChecked59
  have hstate59 := replayWithCorners_sound hs hx hr hkept59 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hkept63 := retain_endpoints hstate62 retainChecked63
  have hstate63 := replayWithCorners_sound hs hx hr hkept63 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  exact coordinate_false p hs hstate77

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rppppp
