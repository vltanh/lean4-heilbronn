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

/-! The scalar contradiction of the AB/EF route rmmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmmmpp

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (7,8,1) false, Bracket.fact (7,8,2) false, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .hull 6, .central false, .hull 4, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (7,8,1) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (7,8,0) false) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 4, .hull 5, false, false⟩]) ht16 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (2,5,6) true) :: tb20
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

def seeds : List Endpoint := [⟨145, false, (31657/55000)⟩, ⟨138, false, (69/100)⟩, ⟨359, false, (189/251)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((189/251))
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,7⟩
def clause : Clause := [[(-1,[23, 47]), (1,[24, 37]), (-1,[27, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,5,6⟩
def clause : Clause := [[(1,[23, 56]), (-1,[25, 36]), (-1,[26, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,6⟩
def clause : Clause := [[(-1,[35, 16]), (1,[13, 56]), (-1,[36, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 3 2 5 1 6
def clause : Clause := [[(-1,[125, 36]), (1,[156, 23]), (-1,[126, 35]), (-1,[256, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 0 3 2 5 1 9
def clause : Clause := [[(1,[125, 39]), (-1,[159, 23]), (-1,[129, 35]), (-1,[259, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [[(-1,[267, 39]), (1,[679, 23]), (-1,[279, 36]), (-1,[269, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 2 9 3 4 1 7
def clause : Clause := [[(-1,[134, 279]), (-1,[147, 239]), (1,[137, 249]), (-1,[347, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 2 3 6
def clause : Clause := [[(1,[23, 146]), (-1,[236, 14]), (-1,[36, 124]), (-1,[26, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 0 2 3 7
def clause : Clause := [[(-1,[23, 147]), (-1,[237, 14]), (1,[37, 124]), (-1,[27, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 1 7 0 2 3 6
def clause : Clause := [[(1,[23, 167]), (-1,[236, 17]), (-1,[36, 127]), (-1,[26, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (3,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := earSupportTerms (3,4,5,6,2) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨2,0,3,5,6⟩
def clause : Clause := [[(-1,[23, 256]), (1,[25, 236]), (-1,[26, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (1,[124, 137]), (-1,[127, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 0 6 2 3 5 1
def clause : Clause := [[(-1,[235, 16]), (-1,[135, 26]), (-1,[125, 36]), (1,[123, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (1,[136, 25]), (-1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 2 5 0 3 6 9
def clause : Clause := [[(-1,[36, 259]), (1,[369, 25]), (-1,[69, 235]), (-1,[39, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 5 2 4 1 7
def clause : Clause := [[(-1,[124, 357]), (-1,[147, 235]), (-1,[127, 345]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.quad (2,4,5,9) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.quad (4,5,9,1) [7] false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [[(1,[123, 67]), (-1,[137, 26]), (-1,[127, 36]), (-1,[237, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,2,3,5)
def clause : Clause := [[(1,[23]), (1,[35]), (-1,[25]), (-1,[235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,5,6,9)
def clause : Clause := [[(-1,[456]), (1,[469]), (1,[459]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (0,2,3,7)
def clause : Clause := [[(1,[23]), (1,[37]), (-1,[27]), (-1,[237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(-1,[234]), (1,[248]), (1,[238]), (-1,[348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (4,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C69

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C27.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C28.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C28.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 3 4 5 6 2 true (351/1000) (66/125) (38/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (3,4,5) true (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,5,6) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,6,2) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,6,2) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,4,5,9) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    signed_clause hs C63.terms (by
      have h := p.upper_area.1
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [16, 60, 56], ⟨236, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [15, 61, 41], ⟨56, false, (63/125)⟩⟩, ⟨.polynomial 2, [66, 56, 61, 60, 17], ⟨37, true, (8699/62500)⟩⟩, ⟨.polynomial 3, [65, 59, 63, 60, 19], ⟨56, true, (75469/500000)⟩⟩, ⟨.polynomial 4, [61, 55, 60, 57, 2], ⟨13, true, (3819/40000)⟩⟩, ⟨.polynomial 5, [51, 33, 49, 35, 6], ⟨234, true, (11851/125000)⟩⟩, ⟨.polynomial 6, [47, 62, 43, 63, 46, 1, 22], ⟨156, true, (6857/40000)⟩⟩, ⟨.polynomial 7, [27, 71, 42, 64, 45, 2, 13], ⟨39, true, (109677/1000000)⟩⟩]
def state0 : List Endpoint := [⟨39, true, (109677/1000000)⟩, ⟨156, true, (6857/40000)⟩, ⟨234, true, (11851/125000)⟩, ⟨13, true, (3819/40000)⟩, ⟨56, true, (75469/500000)⟩, ⟨37, true, (8699/62500)⟩, ⟨56, false, (63/125)⟩, ⟨236, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [48, 0, 41, 65, 46, 64, 24], ⟨569, true, (174473/1000000)⟩⟩, ⟨.polynomial 9, [43, 1, 41, 65, 42, 6, 25], ⟨679, true, (28317/250000)⟩⟩, ⟨.polynomial 10, [57, 64, 35, 73, 49, 68, 23], ⟨237, true, (27267/250000)⟩⟩, ⟨.polynomial 11, [5, 62, 41, 71, 53, 67, 22], ⟨46, true, (13297/100000)⟩⟩, ⟨.polynomial 12, [42, 44, 33, 55, 41, 47, 19], ⟨137, true, (21821/125000)⟩⟩, ⟨.polynomial 13, [58, 68, 69, 55, 73, 43, 29], ⟨146, true, (101049/500000)⟩⟩, ⟨.polynomial 14, [78, 35, 3, 69, 73, 44, 22], ⟨37, true, (176273/1000000)⟩⟩, ⟨.polynomial 15, [62, 36, 40, 57, 54, 45, 15], ⟨237, true, (18223/100000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (18223/100000)⟩, ⟨37, true, (176273/1000000)⟩, ⟨146, true, (101049/500000)⟩, ⟨137, true, (21821/125000)⟩, ⟨46, true, (13297/100000)⟩, ⟨237, true, (27267/250000)⟩, ⟨679, true, (28317/250000)⟩, ⟨569, true, (174473/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [42, 37, 35, 46, 41, 2, 16], ⟨367, true, (146309/1000000)⟩⟩, ⟨.polynomial 17, [62, 67, 73, 53, 77, 4, 33], ⟨167, true, (58641/500000)⟩⟩, ⟨.polynomial 18, [78, 14, 58], ⟨25, true, (168469/500000)⟩⟩, ⟨.polynomial 19, [3, 58, 44], ⟨235, true, (36823/100000)⟩⟩, ⟨.polynomial 20, [60, 57, 13], ⟨125, true, (14297/40000)⟩⟩, ⟨.polynomial 21, [61, 54, 12], ⟨259, true, (360473/1000000)⟩⟩, ⟨.polynomial 22, [59, 56, 4], ⟨127, true, (151641/500000)⟩⟩, ⟨.polynomial 23, [57, 56, 13], ⟨279, true, (74817/250000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (74817/250000)⟩, ⟨127, true, (151641/500000)⟩, ⟨259, true, (360473/1000000)⟩, ⟨125, true, (14297/40000)⟩, ⟨235, true, (36823/100000)⟩, ⟨25, true, (168469/500000)⟩, ⟨167, true, (58641/500000)⟩, ⟨367, true, (146309/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [49, 7, 43], ⟨356, true, (332309/1000000)⟩⟩, ⟨.polynomial 25, [68, 41], ⟨39, true, (80399/500000)⟩⟩, ⟨.polynomial 26, [90], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 27, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 28, [], ⟨459, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,5, true⟩, [45, 74, 85, 89, 10, 86], ⟨56, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 3,9, false⟩, [46, 75, 86, 90, 4, 73], ⟨369, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [47, 76, 87, 91, 86, 73, 61], ⟨146, true, (23523/100000)⟩⟩]
def state3 : List Endpoint := [⟨146, true, (23523/100000)⟩, ⟨369, true, (94371/1000000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨39, true, (80399/500000)⟩, ⟨356, true, (332309/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [48, 77, 88, 92, 85, 11, 59], ⟨156, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [49, 78, 89, 93, 83, 10, 20], ⟨167, true, (19453/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,3, false⟩, [47, 57, 86, 88, 98, 7, 14], ⟨237, true, (145513/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [47, 60, 74, 0, 46, 41], ⟨127, false, (178379/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,1, false⟩, [48, 61, 75, 1, 15, 63], ⟨157, true, (96563/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [47, 6, 70, 82, 98, 32, 86], ⟨16, true, (18661/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 3,5, true⟩, [48, 7, 71, 83, 50, 40], ⟨356, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [45, 6, 76, 79, 12, 70, 69], ⟨346, true, (197763/1000000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (197763/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨16, true, (18661/200000)⟩, ⟨157, true, (96563/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨237, true, (145513/500000)⟩, ⟨167, true, (19453/125000)⟩, ⟨156, true, (44171/200000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨346, true, (197763/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨16, true, (18661/200000)⟩, ⟨157, true, (96563/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨167, true, (19453/125000)⟩, ⟨156, true, (44171/200000)⟩, ⟨146, true, (23523/100000)⟩, ⟨56, true, (163371/1000000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨39, true, (80399/500000)⟩, ⟨356, true, (332309/1000000)⟩, ⟨279, true, (74817/250000)⟩, ⟨259, true, (360473/1000000)⟩, ⟨235, true, (36823/100000)⟩, ⟨367, true, (146309/1000000)⟩, ⟨37, true, (176273/1000000)⟩, ⟨46, true, (13297/100000)⟩, ⟨569, true, (174473/1000000)⟩, ⟨13, true, (3819/40000)⟩, ⟨56, false, (63/125)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 23, 25, 28, 31, 35, 38, 39, 40, 43, 44, 45, 47, 48, 49, 50, 51, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 73, 74, 75, 77, 79, 80, 82, 84, 86, 88, 89, 93, 94, 95, 96, 97, 100, 101, 104] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 4,5, true⟩, [27, 20, 50, 55, 30, 9], ⟨456, false, (550313/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [2, 39, 18, 45, 22, 62, 3], ⟨17, true, (93391/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 5, 42, 44, 21, 10, 4], ⟨67, true, (1391/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [27, 6, 43, 45, 14, 19, 61], ⟨237, true, (293417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [28, 7, 44, 46, 4, 17, 47], ⟨367, true, (74621/500000)⟩⟩, ⟨.polynomial 29, [16, 28], ⟨346, true, (229677/1000000)⟩⟩, ⟨.polynomial 30, [72, 3, 57], ⟨27, true, (929/3125)⟩⟩, ⟨.polynomial 31, [3, 61, 51], ⟨235, true, (479417/1000000)⟩⟩]
def state5 : List Endpoint := [⟨235, true, (479417/1000000)⟩, ⟨27, true, (929/3125)⟩, ⟨346, true, (229677/1000000)⟩, ⟨367, true, (74621/500000)⟩, ⟨237, true, (293417/1000000)⟩, ⟨67, true, (1391/12500)⟩, ⟨17, true, (93391/1000000)⟩, ⟨456, false, (550313/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [63, 61, 14], ⟨125, true, (81371/200000)⟩⟩, ⟨.polynomial 33, [62, 60, 14], ⟨127, true, (42703/125000)⟩⟩, ⟨.polynomial 34, [54, 5, 48], ⟨356, true, (167621/500000)⟩⟩, ⟨.polynomial 4, [76, 13, 75, 72, 33], ⟨13, true, (23933/250000)⟩⟩, ⟨.polynomial 35, [80, 67, 78, 4, 46], ⟨236, true, (102221/1000000)⟩⟩, ⟨.polynomial 36, [4, 57, 67, 58, 46], ⟨157, true, (25667/250000)⟩⟩, ⟨.polynomial 37, [72, 54, 4, 62, 43], ⟨137, true, (7801/40000)⟩⟩, ⟨.polynomial 8, [70, 27, 65, 80, 30, 79, 50], ⟨569, true, (8117/40000)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (8117/40000)⟩, ⟨137, true, (7801/40000)⟩, ⟨157, true, (25667/250000)⟩, ⟨236, true, (102221/1000000)⟩, ⟨13, true, (23933/250000)⟩, ⟨356, true, (167621/500000)⟩, ⟨127, true, (42703/125000)⟩, ⟨125, true, (81371/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 9, [67, 28, 30, 80, 66, 34, 51], ⟨679, true, (27309/200000)⟩⟩, ⟨.polynomial 11, [28, 19, 65, 83, 73, 81, 49], ⟨46, true, (159053/1000000)⟩⟩, ⟨.polynomial 38, [10, 20, 63, 84, 9, 82, 50], ⟨56, true, (11557/62500)⟩⟩, ⟨.polynomial 39, [7, 74, 21, 11, 83, 10, 53], ⟨136, true, (16571/125000)⟩⟩, ⟨.polynomial 40, [84, 35, 79, 12, 32, 75, 54], ⟨369, true, (1079/8000)⟩⟩, ⟨.polynomial 41, [77, 65, 61, 13, 11, 70, 46], ⟨247, true, (72019/500000)⟩⟩, ⟨.polynomial 14, [90, 62, 18, 85, 15, 70, 51], ⟨37, true, (40937/200000)⟩⟩, ⟨.polynomial 16, [12, 63, 61, 71, 67, 30, 47], ⟨367, true, (643/4000)⟩⟩]
def state7 : List Endpoint := [⟨367, true, (643/4000)⟩, ⟨37, true, (40937/200000)⟩, ⟨247, true, (72019/500000)⟩, ⟨369, true, (1079/8000)⟩, ⟨136, true, (16571/125000)⟩, ⟨56, true, (11557/62500)⟩, ⟨46, true, (159053/1000000)⟩, ⟨679, true, (27309/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [90, 88, 11], ⟨23, true, (288221/1000000)⟩⟩, ⟨.polynomial 18, [91, 6, 80], ⟨25, true, (11591/31250)⟩⟩, ⟨.polynomial 43, [13, 79, 6], ⟨123, true, (327789/1000000)⟩⟩, ⟨.polynomial 44, [14, 77, 6], ⟨239, true, (20631/62500)⟩⟩, ⟨.polynomial 45, [6, 82, 70], ⟨245, true, (165019/500000)⟩⟩, ⟨.polynomial 21, [84, 79, 13], ⟨259, true, (15557/40000)⟩⟩, ⟨.polynomial 23, [81, 80, 13], ⟨279, true, (64509/200000)⟩⟩, ⟨.polynomial 24, [75, 7, 69], ⟨356, true, (1387/4000)⟩⟩]
def state8 : List Endpoint := [⟨356, true, (1387/4000)⟩, ⟨279, true, (64509/200000)⟩, ⟨259, true, (15557/40000)⟩, ⟨245, true, (165019/500000)⟩, ⟨239, true, (20631/62500)⟩, ⟨123, true, (327789/1000000)⟩, ⟨25, true, (11591/31250)⟩, ⟨23, true, (288221/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [41], ⟨249, true, (99/200)⟩⟩, ⟨.polynomial 47, [42], ⟨149, true, (1/5)⟩⟩, ⟨.polynomial 25, [6, 69], ⟨39, true, (95123/500000)⟩⟩, ⟨.polynomial 26, [10], ⟨234, true, (288221/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [71, 23, 100, 102, 98, 14, 83], ⟨467, true, (103951/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [72, 24, 101, 103, 98, 28, 82], ⟨156, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [73, 25, 102, 104, 36, 28, 23], ⟨167, true, (33693/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [73, 94, 20, 105, 14, 31], ⟨236, true, (12933/125000)⟩⟩]
def state9 : List Endpoint := [⟨236, true, (12933/125000)⟩, ⟨167, true, (33693/200000)⟩, ⟨156, true, (115731/500000)⟩, ⟨467, true, (103951/1000000)⟩, ⟨234, true, (288221/1000000)⟩, ⟨39, true, (95123/500000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨236, true, (12933/125000)⟩, ⟨167, true, (33693/200000)⟩, ⟨156, true, (115731/500000)⟩, ⟨467, true, (103951/1000000)⟩, ⟨234, true, (288221/1000000)⟩, ⟨39, true, (95123/500000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨356, true, (1387/4000)⟩, ⟨279, true, (64509/200000)⟩, ⟨259, true, (15557/40000)⟩, ⟨245, true, (165019/500000)⟩, ⟨123, true, (327789/1000000)⟩, ⟨25, true, (11591/31250)⟩, ⟨367, true, (643/4000)⟩, ⟨37, true, (40937/200000)⟩, ⟨369, true, (1079/8000)⟩, ⟨136, true, (16571/125000)⟩, ⟨56, true, (11557/62500)⟩, ⟨46, true, (159053/1000000)⟩, ⟨569, true, (8117/40000)⟩, ⟨157, true, (25667/250000)⟩, ⟨13, true, (23933/250000)⟩, ⟨235, true, (479417/1000000)⟩, ⟨346, true, (229677/1000000)⟩, ⟨456, false, (550313/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨146, true, (23523/100000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 22, 24, 26, 28, 32, 34, 39, 41, 44, 47, 49, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 102, 104, 105, 106, 107] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [39, 16, 57, 0, 71, 22, 65], ⟨16, true, (93337/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [36, 21, 58, 63, 12, 8], ⟨246, true, (50949/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [28, 48, 16, 53, 24, 68, 1], ⟨17, true, (11679/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [35, 24, 51, 53, 22, 21, 2], ⟨67, true, (23971/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [36, 25, 52, 54, 8, 27, 16], ⟨237, true, (162753/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [37, 26, 53, 55, 29, 13, 22], ⟨367, true, (11531/62500)⟩⟩, ⟨.polynomial 29, [10, 37], ⟨346, true, (59317/250000)⟩⟩, ⟨.polynomial 0, [77, 75, 7], ⟨23, true, (36183/125000)⟩⟩]
def state10 : List Endpoint := [⟨23, true, (36183/125000)⟩, ⟨346, true, (59317/250000)⟩, ⟨367, true, (11531/62500)⟩, ⟨237, true, (162753/500000)⟩, ⟨67, true, (23971/200000)⟩, ⟨17, true, (11679/125000)⟩, ⟨246, true, (50949/500000)⟩, ⟨16, true, (93337/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [78, 4, 66], ⟨27, true, (61171/200000)⟩⟩, ⟨.polynomial 31, [4, 70, 60], ⟨235, true, (255753/500000)⟩⟩, ⟨.polynomial 48, [10, 70, 27], ⟨123, true, (41129/125000)⟩⟩, ⟨.polynomial 49, [9, 71, 39], ⟨124, true, (26883/62500)⟩⟩, ⟨.polynomial 32, [74, 72, 14], ⟨125, true, (208731/500000)⟩⟩, ⟨.polynomial 33, [73, 71, 14], ⟨127, true, (70893/200000)⟩⟩, ⟨.polynomial 34, [65, 8, 60], ⟨356, true, (5789/15625)⟩⟩, ⟨.polynomial 50, [65, 18, 61], ⟨456, true, (289951/1000000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (289951/1000000)⟩, ⟨356, true, (5789/15625)⟩, ⟨127, true, (70893/200000)⟩, ⟨125, true, (208731/500000)⟩, ⟨124, true, (26883/62500)⟩, ⟨123, true, (41129/125000)⟩, ⟨235, true, (255753/500000)⟩, ⟨27, true, (61171/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 51, [8, 82, 87, 85, 58], ⟨13, true, (48109/500000)⟩⟩, ⟨.polynomial 35, [9, 79, 87, 7, 59], ⟨236, true, (26989/250000)⟩⟩, ⟨.polynomial 36, [5, 69, 79, 70, 59], ⟨157, true, (51989/500000)⟩⟩, ⟨.polynomial 52, [90, 25, 84, 7, 53], ⟨14, true, (101813/1000000)⟩⟩, ⟨.polynomial 37, [9, 68, 6, 75, 57], ⟨137, true, (206551/1000000)⟩⟩, ⟨.polynomial 8, [83, 26, 78, 90, 31, 89, 64], ⟨569, true, (215349/1000000)⟩⟩, ⟨.polynomial 9, [80, 27, 31, 90, 79, 37, 65], ⟨679, true, (30791/200000)⟩⟩, ⟨.polynomial 38, [13, 22, 75, 93, 10, 91, 63], ⟨56, true, (23871/125000)⟩⟩]
def state12 : List Endpoint := [⟨56, true, (23871/125000)⟩, ⟨679, true, (30791/200000)⟩, ⟨569, true, (215349/1000000)⟩, ⟨137, true, (206551/1000000)⟩, ⟨14, true, (101813/1000000)⟩, ⟨157, true, (51989/500000)⟩, ⟨236, true, (26989/250000)⟩, ⟨13, true, (48109/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 53, [3, 94, 10, 92, 19, 23, 64], ⟨67, true, (125087/1000000)⟩⟩, ⟨.polynomial 39, [8, 87, 24, 15, 93, 12, 67], ⟨136, true, (138427/1000000)⟩⟩, ⟨.polynomial 40, [94, 36, 90, 16, 31, 88, 68], ⟨369, true, (36751/250000)⟩⟩, ⟨.polynomial 41, [15, 78, 75, 17, 13, 83, 60], ⟨247, true, (74929/500000)⟩⟩, ⟨.polynomial 14, [20, 76, 23, 8, 19, 83, 65], ⟨37, true, (1733/8000)⟩⟩, ⟨.polynomial 54, [72, 42, 19], ⟨35, true, (449011/1000000)⟩⟩, ⟨.polynomial 42, [100, 98, 12], ⟨23, true, (73489/250000)⟩⟩, ⟨.polynomial 18, [101, 7, 93], ⟨25, true, (47121/125000)⟩⟩]
def state13 : List Endpoint := [⟨25, true, (47121/125000)⟩, ⟨23, true, (73489/250000)⟩, ⟨35, true, (449011/1000000)⟩, ⟨37, true, (1733/8000)⟩, ⟨247, true, (74929/500000)⟩, ⟨369, true, (36751/250000)⟩, ⟨136, true, (138427/1000000)⟩, ⟨67, true, (125087/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨25, true, (47121/125000)⟩, ⟨23, true, (73489/250000)⟩, ⟨35, true, (449011/1000000)⟩, ⟨37, true, (1733/8000)⟩, ⟨247, true, (74929/500000)⟩, ⟨369, true, (36751/250000)⟩, ⟨136, true, (138427/1000000)⟩, ⟨67, true, (125087/1000000)⟩, ⟨56, true, (23871/125000)⟩, ⟨679, true, (30791/200000)⟩, ⟨569, true, (215349/1000000)⟩, ⟨137, true, (206551/1000000)⟩, ⟨14, true, (101813/1000000)⟩, ⟨157, true, (51989/500000)⟩, ⟨236, true, (26989/250000)⟩, ⟨456, true, (289951/1000000)⟩, ⟨356, true, (5789/15625)⟩, ⟨127, true, (70893/200000)⟩, ⟨125, true, (208731/500000)⟩, ⟨124, true, (26883/62500)⟩, ⟨235, true, (255753/500000)⟩, ⟨346, true, (59317/250000)⟩, ⟨17, true, (11679/125000)⟩, ⟨246, true, (50949/500000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨456, false, (550313/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 25, 29, 30, 38, 39, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 55, [69, 7, 58], ⟨27, true, (311087/1000000)⟩⟩, ⟨.polynomial 43, [15, 61, 7], ⟨123, true, (339383/1000000)⟩⟩, ⟨.polynomial 44, [16, 59, 7], ⟨239, true, (8699/25000)⟩⟩, ⟨.polynomial 45, [7, 64, 53], ⟨245, true, (167929/500000)⟩⟩, ⟨.polynomial 21, [66, 61, 14], ⟨259, true, (401349/1000000)⟩⟩, ⟨.polynomial 23, [63, 62, 14], ⟨279, true, (67991/200000)⟩⟩, ⟨.polynomial 56, [21, 35, 16], ⟨469, true, (2563/10000)⟩⟩, ⟨.polynomial 25, [4, 50], ⟨39, true, (100271/500000)⟩⟩]
def state14 : List Endpoint := [⟨39, true, (100271/500000)⟩, ⟨469, true, (2563/10000)⟩, ⟨279, true, (67991/200000)⟩, ⟨259, true, (401349/1000000)⟩, ⟨245, true, (167929/500000)⟩, ⟨239, true, (8699/25000)⟩, ⟨123, true, (339383/1000000)⟩, ⟨27, true, (311087/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 57, [3, 50], ⟨59, true, (32661/250000)⟩⟩, ⟨.polynomial 26, [10], ⟨234, true, (73489/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [53, 24, 78, 79, 22, 29, 65], ⟨146, true, (120743/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [54, 25, 79, 80, 78, 15, 65], ⟨467, true, (263/2500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [55, 26, 80, 81, 78, 30, 64], ⟨156, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [56, 27, 81, 82, 35, 30, 24], ⟨167, true, (173717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [56, 76, 22, 83, 15, 34], ⟨236, true, (54281/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [51, 8, 72, 38, 85, 27, 80], ⟨16, true, (18787/200000)⟩⟩]
def state15 : List Endpoint := [⟨16, true, (18787/200000)⟩, ⟨236, true, (54281/500000)⟩, ⟨167, true, (173717/1000000)⟩, ⟨156, true, (116869/500000)⟩, ⟨467, true, (263/2500)⟩, ⟨146, true, (120743/500000)⟩, ⟨234, true, (73489/250000)⟩, ⟨59, true, (32661/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [51, 26, 73, 78, 58, 7], ⟨56, false, (7866/15625)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [52, 27, 74, 79, 13, 42], ⟨246, true, (102617/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [50, 31, 66, 68, 8, 38, 16], ⟨237, true, (168223/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [51, 32, 67, 69, 40, 35, 25], ⟨367, true, (193779/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [46, 66, 8, 70, 32, 86, 4], ⟨17, true, (94647/1000000)⟩⟩, ⟨.polynomial 29, [11, 52], ⟨346, true, (241989/1000000)⟩⟩, ⟨.polynomial 0, [91, 90, 7], ⟨23, true, (147281/500000)⟩⟩, ⟨.polynomial 31, [4, 84, 74], ⟨235, true, (261223/500000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (261223/500000)⟩, ⟨23, true, (147281/500000)⟩, ⟨346, true, (241989/1000000)⟩, ⟨17, true, (94647/1000000)⟩, ⟨367, true, (193779/1000000)⟩, ⟨237, true, (168223/500000)⟩, ⟨246, true, (102617/1000000)⟩, ⟨56, false, (7866/15625)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 48, [9, 84, 30], ⟨123, true, (339989/1000000)⟩⟩, ⟨.polynomial 58, [10, 82, 30], ⟨239, true, (174283/500000)⟩⟩, ⟨.polynomial 49, [8, 86, 15], ⟨124, true, (437103/1000000)⟩⟩, ⟨.polynomial 32, [89, 87, 14], ⟨125, true, (209869/500000)⟩⟩, ⟨.polynomial 33, [88, 86, 14], ⟨127, true, (359717/1000000)⟩⟩, ⟨.polynomial 34, [80, 9, 75], ⟨356, true, (379779/1000000)⟩⟩, ⟨.polynomial 50, [80, 18, 76], ⟨456, true, (182/625)⟩⟩, ⟨.polynomial 4, [33, 15, 99, 97, 14], ⟨13, true, (50481/500000)⟩⟩]
def state17 : List Endpoint := [⟨13, true, (50481/500000)⟩, ⟨456, true, (182/625)⟩, ⟨356, true, (379779/1000000)⟩, ⟨127, true, (359717/1000000)⟩, ⟨125, true, (209869/500000)⟩, ⟨124, true, (437103/1000000)⟩, ⟨239, true, (174283/500000)⟩, ⟨123, true, (339989/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨13, true, (50481/500000)⟩, ⟨456, true, (182/625)⟩, ⟨356, true, (379779/1000000)⟩, ⟨127, true, (359717/1000000)⟩, ⟨125, true, (209869/500000)⟩, ⟨124, true, (437103/1000000)⟩, ⟨239, true, (174283/500000)⟩, ⟨123, true, (339989/1000000)⟩, ⟨235, true, (261223/500000)⟩, ⟨23, true, (147281/500000)⟩, ⟨346, true, (241989/1000000)⟩, ⟨17, true, (94647/1000000)⟩, ⟨237, true, (168223/500000)⟩, ⟨246, true, (102617/1000000)⟩, ⟨16, true, (18787/200000)⟩, ⟨39, true, (100271/500000)⟩, ⟨279, true, (67991/200000)⟩, ⟨259, true, (401349/1000000)⟩, ⟨27, true, (311087/1000000)⟩, ⟨25, true, (47121/125000)⟩, ⟨35, true, (449011/1000000)⟩, ⟨37, true, (1733/8000)⟩, ⟨149, true, (1/5)⟩, ⟨249, true, (99/200)⟩, ⟨456, false, (550313/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 24, 26, 27, 31, 32, 34, 35, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 35, [9, 60, 67, 8, 40], ⟨236, true, (55059/500000)⟩⟩, ⟨.polynomial 36, [5, 50, 60, 51, 40], ⟨157, true, (104259/1000000)⟩⟩, ⟨.polynomial 52, [70, 24, 65, 7, 34], ⟨14, true, (5147/50000)⟩⟩, ⟨.polynomial 37, [10, 49, 6, 56, 38], ⟨137, true, (210257/1000000)⟩⟩, ⟨.polynomial 8, [64, 19, 59, 24, 21, 70, 45], ⟨569, true, (225501/1000000)⟩⟩, ⟨.polynomial 9, [61, 20, 21, 71, 60, 26, 46], ⟨679, true, (81231/500000)⟩⟩, ⟨.polynomial 38, [14, 20, 56, 73, 10, 72, 44], ⟨56, true, (193309/1000000)⟩⟩, ⟨.polynomial 53, [3, 74, 10, 73, 19, 21, 45], ⟨67, true, (128201/1000000)⟩⟩]
def state18 : List Endpoint := [⟨67, true, (128201/1000000)⟩, ⟨56, true, (193309/1000000)⟩, ⟨679, true, (81231/500000)⟩, ⟨569, true, (225501/1000000)⟩, ⟨137, true, (210257/1000000)⟩, ⟨14, true, (5147/50000)⟩, ⟨157, true, (104259/1000000)⟩, ⟨236, true, (55059/500000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [8, 68, 22, 16, 74, 12, 48], ⟨136, true, (28261/200000)⟩⟩, ⟨.polynomial 40, [75, 26, 71, 17, 24, 69, 49], ⟨369, true, (151541/1000000)⟩⟩, ⟨.polynomial 12, [63, 26, 56, 16, 62, 67, 44], ⟨137, true, (105733/500000)⟩⟩, ⟨.polynomial 41, [16, 60, 57, 19, 14, 65, 42], ⟨247, true, (152499/1000000)⟩⟩, ⟨.polynomial 14, [21, 58, 24, 9, 30, 65, 47], ⟨37, true, (221403/1000000)⟩⟩, ⟨.polynomial 54, [54, 32, 21], ⟨35, true, (466007/1000000)⟩⟩, ⟨.polynomial 42, [81, 80, 13], ⟨23, true, (148059/500000)⟩⟩, ⟨.polynomial 18, [82, 8, 75], ⟨25, true, (379309/1000000)⟩⟩]
def state19 : List Endpoint := [⟨25, true, (379309/1000000)⟩, ⟨23, true, (148059/500000)⟩, ⟨35, true, (466007/1000000)⟩, ⟨37, true, (221403/1000000)⟩, ⟨247, true, (152499/1000000)⟩, ⟨137, true, (105733/500000)⟩, ⟨369, true, (151541/1000000)⟩, ⟨136, true, (28261/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [83, 8, 72], ⟨27, true, (314201/1000000)⟩⟩, ⟨.polynomial 43, [16, 75, 8], ⟨123, true, (344423/1000000)⟩⟩, ⟨.polynomial 44, [17, 73, 8], ⟨239, true, (354659/1000000)⟩⟩, ⟨.polynomial 45, [7, 78, 67], ⟨245, true, (338499/1000000)⟩⟩, ⟨.polynomial 21, [80, 75, 15], ⟨259, true, (411501/1000000)⟩⟩, ⟨.polynomial 23, [77, 76, 15], ⟨279, true, (174231/500000)⟩⟩, ⟨.polynomial 56, [23, 49, 17], ⟨469, true, (267701/1000000)⟩⟩, ⟨.polynomial 25, [4, 64], ⟨39, true, (204403/1000000)⟩⟩]
def state20 : List Endpoint := [⟨39, true, (204403/1000000)⟩, ⟨469, true, (267701/1000000)⟩, ⟨279, true, (174231/500000)⟩, ⟨259, true, (411501/1000000)⟩, ⟨245, true, (338499/1000000)⟩, ⟨239, true, (354659/1000000)⟩, ⟨123, true, (344423/1000000)⟩, ⟨27, true, (314201/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 57, [3, 64], ⟨59, true, (133949/1000000)⟩⟩, ⟨.polynomial 26, [10], ⟨234, true, (148059/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [67, 25, 92, 93, 23, 31, 79], ⟨146, true, (243627/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [68, 26, 93, 94, 92, 15, 79], ⟨467, true, (105767/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [69, 27, 94, 95, 92, 32, 78], ⟨156, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [70, 28, 95, 96, 40, 32, 18], ⟨167, true, (11037/62500)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [70, 90, 23, 97, 15, 38], ⟨236, true, (13791/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 8, 86, 44, 99, 28, 94], ⟨16, true, (47027/500000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (47027/500000)⟩, ⟨236, true, (13791/125000)⟩, ⟨167, true, (11037/62500)⟩, ⟨156, true, (117113/500000)⟩, ⟨467, true, (105767/1000000)⟩, ⟨146, true, (243627/1000000)⟩, ⟨234, true, (148059/500000)⟩, ⟨59, true, (133949/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [65, 27, 87, 92, 72, 7], ⟨56, false, (62877/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [66, 28, 88, 93, 13, 56], ⟨246, true, (102943/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [64, 32, 80, 82, 8, 42, 16], ⟨237, true, (85123/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [65, 33, 81, 83, 45, 37, 26], ⟨367, true, (99037/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [60, 80, 8, 84, 33, 100, 4], ⟨17, true, (94857/1000000)⟩⟩, ⟨.polynomial 29, [11, 66], ⟨346, true, (243769/1000000)⟩⟩, ⟨.polynomial 0, [105, 104, 7], ⟨23, true, (37041/125000)⟩⟩, ⟨.polynomial 31, [4, 98, 88], ⟨235, true, (131623/250000)⟩⟩]
def state22 : List Endpoint := [⟨235, true, (131623/250000)⟩, ⟨23, true, (37041/125000)⟩, ⟨346, true, (243769/1000000)⟩, ⟨17, true, (94857/1000000)⟩, ⟨367, true, (99037/500000)⟩, ⟨237, true, (85123/250000)⟩, ⟨246, true, (102943/1000000)⟩, ⟨56, false, (62877/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨235, true, (131623/250000)⟩, ⟨23, true, (37041/125000)⟩, ⟨346, true, (243769/1000000)⟩, ⟨17, true, (94857/1000000)⟩, ⟨367, true, (99037/500000)⟩, ⟨237, true, (85123/250000)⟩, ⟨246, true, (102943/1000000)⟩, ⟨56, false, (62877/125000)⟩, ⟨16, true, (47027/500000)⟩, ⟨236, true, (13791/125000)⟩, ⟨167, true, (11037/62500)⟩, ⟨156, true, (117113/500000)⟩, ⟨146, true, (243627/1000000)⟩, ⟨39, true, (204403/1000000)⟩, ⟨279, true, (174231/500000)⟩, ⟨259, true, (411501/1000000)⟩, ⟨27, true, (314201/1000000)⟩, ⟨25, true, (379309/1000000)⟩, ⟨35, true, (466007/1000000)⟩, ⟨37, true, (221403/1000000)⟩, ⟨369, true, (151541/1000000)⟩, ⟨136, true, (28261/200000)⟩, ⟨149, true, (1/5)⟩, ⟨456, false, (550313/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 16, 18, 19, 23, 24, 26, 27, 30, 31, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 48, [9, 57, 21], ⟨123, true, (344633/1000000)⟩⟩, ⟨.polynomial 58, [10, 55, 21], ⟨239, true, (354869/1000000)⟩⟩, ⟨.polynomial 49, [8, 59, 14], ⟨124, true, (43957/100000)⟩⟩, ⟨.polynomial 32, [62, 60, 14], ⟨125, true, (210113/500000)⟩⟩, ⟨.polynomial 33, [61, 59, 14], ⟨127, true, (11331/31250)⟩⟩, ⟨.polynomial 34, [53, 9, 48], ⟨356, true, (192037/500000)⟩⟩, ⟨.polynomial 4, [24, 14, 71, 69, 13], ⟨13, true, (13041/125000)⟩⟩, ⟨.polynomial 35, [8, 66, 73, 7, 46], ⟨236, true, (110901/1000000)⟩⟩]
def state23 : List Endpoint := [⟨236, true, (110901/1000000)⟩, ⟨13, true, (13041/125000)⟩, ⟨356, true, (192037/500000)⟩, ⟨127, true, (11331/31250)⟩, ⟨125, true, (210113/500000)⟩, ⟨124, true, (43957/100000)⟩, ⟨239, true, (354869/1000000)⟩, ⟨123, true, (344633/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 36, [4, 56, 66, 57, 46], ⟨157, true, (326/3125)⟩⟩, ⟨.polynomial 52, [76, 31, 71, 6, 40], ⟨14, true, (51669/500000)⟩⟩, ⟨.polynomial 37, [9, 55, 5, 62, 44], ⟨137, true, (106071/500000)⟩⟩, ⟨.polynomial 8, [70, 24, 65, 29, 26, 76, 51], ⟨569, true, (46431/200000)⟩⟩, ⟨.polynomial 9, [67, 25, 26, 77, 66, 31, 52], ⟨679, true, (166141/1000000)⟩⟩, ⟨.polynomial 38, [13, 21, 62, 79, 9, 78, 50], ⟨56, true, (194049/1000000)⟩⟩, ⟨.polynomial 53, [3, 80, 9, 79, 19, 22, 51], ⟨67, true, (129509/1000000)⟩⟩, ⟨.polynomial 39, [8, 74, 23, 15, 80, 11, 54], ⟨136, true, (71233/500000)⟩⟩]
def state24 : List Endpoint := [⟨136, true, (71233/500000)⟩, ⟨67, true, (129509/1000000)⟩, ⟨56, true, (194049/1000000)⟩, ⟨679, true, (166141/1000000)⟩, ⟨569, true, (46431/200000)⟩, ⟨137, true, (106071/500000)⟩, ⟨14, true, (51669/500000)⟩, ⟨157, true, (326/3125)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [81, 31, 77, 16, 29, 75, 55], ⟨369, true, (6159/40000)⟩⟩, ⟨.polynomial 12, [69, 31, 62, 15, 68, 73, 50], ⟨137, true, (108127/500000)⟩⟩, ⟨.polynomial 41, [15, 66, 63, 18, 13, 71, 48], ⟨247, true, (38399/250000)⟩⟩, ⟨.polynomial 14, [20, 64, 24, 9, 35, 71, 53], ⟨37, true, (13983/62500)⟩⟩, ⟨.polynomial 54, [60, 37, 20], ⟨35, true, (236197/500000)⟩⟩, ⟨.polynomial 42, [87, 86, 13], ⟨23, true, (296901/1000000)⟩⟩, ⟨.polynomial 18, [88, 8, 81], ⟨25, true, (380049/1000000)⟩⟩, ⟨.polynomial 55, [89, 8, 78], ⟨27, true, (315509/1000000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (315509/1000000)⟩, ⟨25, true, (380049/1000000)⟩, ⟨23, true, (296901/1000000)⟩, ⟨35, true, (236197/500000)⟩, ⟨37, true, (13983/62500)⟩, ⟨247, true, (38399/250000)⟩, ⟨137, true, (108127/500000)⟩, ⟨369, true, (6159/40000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 43, [16, 81, 8], ⟨123, true, (346367/1000000)⟩⟩, ⟨.polynomial 44, [17, 79, 8], ⟨239, true, (89469/250000)⟩⟩, ⟨.polynomial 45, [7, 84, 73], ⟨245, true, (84899/250000)⟩⟩, ⟨.polynomial 59, [0, 42, 53], ⟨249, true, (502097/1000000)⟩⟩, ⟨.polynomial 21, [87, 82, 16], ⟨259, true, (83631/200000)⟩⟩, ⟨.polynomial 23, [84, 83, 16], ⟨279, true, (352141/1000000)⟩⟩, ⟨.polynomial 25, [4, 70], ⟨39, true, (206257/1000000)⟩⟩, ⟨.polynomial 57, [2, 70], ⟨59, true, (68057/500000)⟩⟩]
def state26 : List Endpoint := [⟨59, true, (68057/500000)⟩, ⟨39, true, (206257/1000000)⟩, ⟨279, true, (352141/1000000)⟩, ⟨259, true, (83631/200000)⟩, ⟨249, true, (502097/1000000)⟩, ⟨245, true, (84899/250000)⟩, ⟨239, true, (89469/250000)⟩, ⟨123, true, (346367/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 26, [10], ⟨234, true, (296901/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [73, 25, 98, 99, 23, 30, 85], ⟨146, true, (244383/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [74, 26, 99, 100, 97, 30, 83], ⟨156, true, (234331/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [75, 27, 100, 101, 38, 30, 17], ⟨167, true, (44589/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [75, 95, 22, 102, 14, 36], ⟨236, true, (110979/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [74, 21, 94, 0, 18, 88, 82], ⟨467, true, (663/6250)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [74, 21, 92, 1, 105, 31, 100], ⟨16, true, (94399/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [71, 27, 93, 98, 78, 7], ⟨56, false, (125687/250000)⟩⟩]
def state27 : List Endpoint := [⟨56, false, (125687/250000)⟩, ⟨16, true, (94399/1000000)⟩, ⟨467, true, (663/6250)⟩, ⟨236, true, (110979/1000000)⟩, ⟨167, true, (44589/250000)⟩, ⟨156, true, (234331/1000000)⟩, ⟨146, true, (244383/1000000)⟩, ⟨234, true, (296901/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨56, false, (125687/250000)⟩, ⟨16, true, (94399/1000000)⟩, ⟨467, true, (663/6250)⟩, ⟨236, true, (110979/1000000)⟩, ⟨167, true, (44589/250000)⟩, ⟨156, true, (234331/1000000)⟩, ⟨146, true, (244383/1000000)⟩, ⟨234, true, (296901/1000000)⟩, ⟨39, true, (206257/1000000)⟩, ⟨279, true, (352141/1000000)⟩, ⟨259, true, (83631/200000)⟩, ⟨249, true, (502097/1000000)⟩, ⟨245, true, (84899/250000)⟩, ⟨123, true, (346367/1000000)⟩, ⟨27, true, (315509/1000000)⟩, ⟨25, true, (380049/1000000)⟩, ⟨35, true, (236197/500000)⟩, ⟨37, true, (13983/62500)⟩, ⟨137, true, (108127/500000)⟩, ⟨369, true, (6159/40000)⟩, ⟨136, true, (71233/500000)⟩, ⟨569, true, (46431/200000)⟩, ⟨14, true, (51669/500000)⟩, ⟨157, true, (326/3125)⟩, ⟨356, true, (192037/500000)⟩, ⟨235, true, (131623/250000)⟩, ⟨346, true, (243769/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨456, false, (550313/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 22, 23, 24, 28, 30, 31, 34, 40, 42, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [37, 21, 59, 64, 12, 11], ⟨246, true, (20791/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [35, 24, 51, 53, 8, 26, 14], ⟨237, true, (341989/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [36, 25, 52, 54, 28, 26, 22], ⟨367, true, (24983/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [31, 51, 5, 55, 25, 71, 4], ⟨17, true, (94983/1000000)⟩⟩, ⟨.polynomial 29, [11, 37], ⟨346, true, (244413/1000000)⟩⟩, ⟨.polynomial 0, [76, 75, 8], ⟨23, true, (296979/1000000)⟩⟩, ⟨.polynomial 31, [4, 69, 59], ⟨235, true, (527989/1000000)⟩⟩, ⟨.polynomial 58, [10, 66, 26], ⟨239, true, (178977/500000)⟩⟩]
def state28 : List Endpoint := [⟨239, true, (178977/500000)⟩, ⟨235, true, (527989/1000000)⟩, ⟨23, true, (296979/1000000)⟩, ⟨346, true, (244413/1000000)⟩, ⟨17, true, (94983/1000000)⟩, ⟨367, true, (24983/125000)⟩, ⟨237, true, (341989/1000000)⟩, ⟨246, true, (20791/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 49, [7, 70, 14], ⟨124, true, (220669/500000)⟩⟩, ⟨.polynomial 32, [73, 71, 14], ⟨125, true, (420331/1000000)⟩⟩, ⟨.polynomial 33, [72, 70, 14], ⟨127, true, (91089/250000)⟩⟩, ⟨.polynomial 34, [64, 8, 59], ⟨356, true, (48233/125000)⟩⟩, ⟨.polynomial 4, [28, 13, 82, 80, 12], ⟨13, true, (52951/500000)⟩⟩, ⟨.polynomial 35, [7, 77, 84, 6, 57], ⟨236, true, (111191/1000000)⟩⟩, ⟨.polynomial 36, [4, 67, 77, 68, 57], ⟨157, true, (104333/1000000)⟩⟩, ⟨.polynomial 52, [87, 42, 82, 6, 51], ⟨14, true, (12953/125000)⟩⟩]
def state29 : List Endpoint := [⟨14, true, (12953/125000)⟩, ⟨157, true, (104333/1000000)⟩, ⟨236, true, (111191/1000000)⟩, ⟨13, true, (52951/500000)⟩, ⟨356, true, (48233/125000)⟩, ⟨127, true, (91089/250000)⟩, ⟨125, true, (420331/1000000)⟩, ⟨124, true, (220669/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 8, [80, 24, 75, 32, 26, 86, 61], ⟨569, true, (235351/1000000)⟩⟩, ⟨.polynomial 9, [77, 25, 26, 87, 76, 34, 62], ⟨679, true, (41957/250000)⟩⟩, ⟨.polynomial 38, [11, 19, 72, 89, 8, 88, 60], ⟨56, true, (194553/1000000)⟩⟩, ⟨.polynomial 53, [37, 90, 8, 89, 17, 20, 61], ⟨67, true, (130729/1000000)⟩⟩, ⟨.polynomial 39, [7, 84, 21, 13, 90, 10, 64], ⟨136, true, (143161/1000000)⟩⟩, ⟨.polynomial 40, [91, 31, 87, 14, 29, 85, 65], ⟨369, true, (155323/1000000)⟩⟩, ⟨.polynomial 12, [79, 31, 72, 14, 78, 83, 60], ⟨137, true, (109181/500000)⟩⟩, ⟨.polynomial 41, [14, 76, 73, 16, 12, 81, 58], ⟨247, true, (154191/1000000)⟩⟩]
def state30 : List Endpoint := [⟨247, true, (154191/1000000)⟩, ⟨137, true, (109181/500000)⟩, ⟨369, true, (155323/1000000)⟩, ⟨136, true, (143161/1000000)⟩, ⟨67, true, (130729/1000000)⟩, ⟨56, true, (194553/1000000)⟩, ⟨679, true, (41957/250000)⟩, ⟨569, true, (235351/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 14, [18, 74, 22, 8, 38, 81, 63], ⟨37, true, (224719/1000000)⟩⟩, ⟨.polynomial 54, [70, 40, 18], ⟨35, true, (474631/1000000)⟩⟩, ⟨.polynomial 42, [97, 96, 12], ⟨23, true, (297191/1000000)⟩⟩, ⟨.polynomial 18, [98, 8, 91], ⟨25, true, (380553/1000000)⟩⟩, ⟨.polynomial 55, [99, 8, 88], ⟨27, true, (316729/1000000)⟩⟩, ⟨.polynomial 43, [15, 91, 8], ⟨123, true, (43419/125000)⟩⟩, ⟨.polynomial 44, [16, 89, 8], ⟨239, true, (179757/500000)⟩⟩, ⟨.polynomial 45, [7, 94, 83], ⟨245, true, (340191/1000000)⟩⟩]
def state31 : List Endpoint := [⟨245, true, (340191/1000000)⟩, ⟨239, true, (179757/500000)⟩, ⟨123, true, (43419/125000)⟩, ⟨27, true, (316729/1000000)⟩, ⟨25, true, (380553/1000000)⟩, ⟨23, true, (297191/1000000)⟩, ⟨35, true, (474631/1000000)⟩, ⟨37, true, (224719/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨245, true, (340191/1000000)⟩, ⟨239, true, (179757/500000)⟩, ⟨123, true, (43419/125000)⟩, ⟨27, true, (316729/1000000)⟩, ⟨25, true, (380553/1000000)⟩, ⟨23, true, (297191/1000000)⟩, ⟨35, true, (474631/1000000)⟩, ⟨37, true, (224719/1000000)⟩, ⟨247, true, (154191/1000000)⟩, ⟨137, true, (109181/500000)⟩, ⟨369, true, (155323/1000000)⟩, ⟨136, true, (143161/1000000)⟩, ⟨56, true, (194553/1000000)⟩, ⟨679, true, (41957/250000)⟩, ⟨569, true, (235351/1000000)⟩, ⟨14, true, (12953/125000)⟩, ⟨157, true, (104333/1000000)⟩, ⟨236, true, (111191/1000000)⟩, ⟨13, true, (52951/500000)⟩, ⟨356, true, (48233/125000)⟩, ⟨127, true, (91089/250000)⟩, ⟨125, true, (420331/1000000)⟩, ⟨124, true, (220669/500000)⟩, ⟨235, true, (527989/1000000)⟩, ⟨346, true, (244413/1000000)⟩, ⟨17, true, (94983/1000000)⟩, ⟨259, true, (83631/200000)⟩, ⟨149, true, (1/5)⟩, ⟨456, false, (550313/1000000)⟩, ⟨356, false, (659989/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 42, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 59, [0, 26, 31], ⟨249, true, (254673/500000)⟩⟩, ⟨.polynomial 21, [65, 60, 15], ⟨259, true, (421351/1000000)⟩⟩, ⟨.polynomial 23, [62, 61, 15], ⟨279, true, (88457/250000)⟩⟩, ⟨.polynomial 25, [4, 48], ⟨39, true, (207201/1000000)⟩⟩, ⟨.polynomial 57, [2, 48], ⟨59, true, (27431/200000)⟩⟩, ⟨.polynomial 26, [10], ⟨234, true, (297191/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [51, 23, 75, 76, 21, 28, 63], ⟨146, true, (122463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [52, 24, 76, 77, 74, 28, 61], ⟨156, true, (234353/1000000)⟩⟩]
def state32 : List Endpoint := [⟨156, true, (234353/1000000)⟩, ⟨146, true, (122463/500000)⟩, ⟨234, true, (297191/1000000)⟩, ⟨59, true, (27431/200000)⟩, ⟨39, true, (207201/1000000)⟩, ⟨279, true, (88457/250000)⟩, ⟨259, true, (421351/1000000)⟩, ⟨249, true, (254673/500000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [53, 25, 77, 78, 33, 28, 17], ⟨167, true, (179259/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [53, 73, 21, 79, 14, 32], ⟨236, true, (111219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [52, 21, 72, 0, 18, 66, 60], ⟨467, true, (106273/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [52, 21, 70, 1, 82, 29, 77], ⟨16, true, (94593/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [49, 26, 71, 76, 56, 7], ⟨56, false, (25131/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [50, 27, 72, 77, 13, 12], ⟨246, true, (26231/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [48, 30, 64, 66, 8, 37, 16], ⟨237, true, (342587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [49, 31, 65, 67, 39, 34, 26], ⟨367, true, (200729/1000000)⟩⟩]
def state33 : List Endpoint := [⟨367, true, (200729/1000000)⟩, ⟨237, true, (342587/1000000)⟩, ⟨246, true, (26231/250000)⟩, ⟨56, false, (25131/50000)⟩, ⟨16, true, (94593/1000000)⟩, ⟨467, true, (106273/1000000)⟩, ⟨236, true, (111219/1000000)⟩, ⟨167, true, (179259/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [44, 64, 5, 68, 31, 83, 4], ⟨17, true, (11883/125000)⟩⟩, ⟨.polynomial 29, [11, 50], ⟨346, true, (61163/250000)⟩⟩, ⟨.polynomial 0, [88, 87, 8], ⟨23, true, (297219/1000000)⟩⟩, ⟨.polynomial 31, [4, 82, 72], ⟨235, true, (528587/1000000)⟩⟩, ⟨.polynomial 58, [10, 79, 30], ⟨239, true, (179771/500000)⟩⟩, ⟨.polynomial 49, [7, 83, 14], ⟨124, true, (8857/20000)⟩⟩, ⟨.polynomial 32, [86, 84, 14], ⟨125, true, (420353/1000000)⟩⟩, ⟨.polynomial 33, [85, 83, 14], ⟨127, true, (365259/1000000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (365259/1000000)⟩, ⟨125, true, (420353/1000000)⟩, ⟨124, true, (8857/20000)⟩, ⟨239, true, (179771/500000)⟩, ⟨235, true, (528587/1000000)⟩, ⟨23, true, (297219/1000000)⟩, ⟨346, true, (61163/250000)⟩, ⟨17, true, (11883/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 34, [77, 8, 72], ⟨356, true, (386729/1000000)⟩⟩, ⟨.polynomial 4, [31, 13, 94, 92, 12], ⟨13, true, (106533/1000000)⟩⟩, ⟨.polynomial 35, [7, 90, 96, 6, 70], ⟨236, true, (13913/125000)⟩⟩, ⟨.polynomial 36, [4, 80, 90, 81, 70], ⟨157, true, (20867/200000)⟩⟩, ⟨.polynomial 52, [99, 55, 94, 6, 64], ⟨14, true, (25967/250000)⟩⟩, ⟨.polynomial 8, [93, 25, 88, 35, 27, 98, 74], ⟨569, true, (2959/12500)⟩⟩, ⟨.polynomial 9, [90, 26, 27, 99, 89, 37, 75], ⟨679, true, (33721/200000)⟩⟩, ⟨.polynomial 11, [25, 19, 88, 101, 9, 100, 73], ⟨46, true, (82401/500000)⟩⟩]
def state35 : List Endpoint := [⟨46, true, (82401/500000)⟩, ⟨679, true, (33721/200000)⟩, ⟨569, true, (2959/12500)⟩, ⟨14, true, (25967/250000)⟩, ⟨157, true, (20867/200000)⟩, ⟨236, true, (13913/125000)⟩, ⟨13, true, (106533/1000000)⟩, ⟨356, true, (386729/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨46, true, (82401/500000)⟩, ⟨679, true, (33721/200000)⟩, ⟨569, true, (2959/12500)⟩, ⟨14, true, (25967/250000)⟩, ⟨157, true, (20867/200000)⟩, ⟨236, true, (13913/125000)⟩, ⟨13, true, (106533/1000000)⟩, ⟨356, true, (386729/1000000)⟩, ⟨127, true, (365259/1000000)⟩, ⟨125, true, (420353/1000000)⟩, ⟨124, true, (8857/20000)⟩, ⟨239, true, (179771/500000)⟩, ⟨235, true, (528587/1000000)⟩, ⟨346, true, (61163/250000)⟩, ⟨17, true, (11883/125000)⟩, ⟨367, true, (200729/1000000)⟩, ⟨237, true, (342587/1000000)⟩, ⟨16, true, (94593/1000000)⟩, ⟨39, true, (207201/1000000)⟩, ⟨279, true, (88457/250000)⟩, ⟨259, true, (421351/1000000)⟩, ⟨249, true, (254673/500000)⟩, ⟨27, true, (316729/1000000)⟩, ⟨25, true, (380553/1000000)⟩, ⟨137, true, (109181/500000)⟩, ⟨149, true, (1/5)⟩, ⟨356, false, (659989/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 28, 29, 30, 31, 35, 36, 41, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [12, 17, 51, 67, 9, 66, 39], ⟨56, true, (194797/1000000)⟩⟩, ⟨.polynomial 53, [25, 68, 9, 67, 17, 18, 40], ⟨67, true, (6567/50000)⟩⟩, ⟨.polynomial 60, [27, 69, 60, 2, 23, 19, 38], ⟨69, true, (23419/250000)⟩⟩, ⟨.polynomial 39, [9, 64, 20, 15, 69, 12, 44], ⟨136, true, (143479/1000000)⟩⟩, ⟨.polynomial 40, [70, 24, 1, 16, 22, 65, 45], ⟨369, true, (489/3125)⟩⟩, ⟨.polynomial 12, [59, 24, 52, 16, 58, 63, 40], ⟨137, true, (54837/250000)⟩⟩, ⟨.polynomial 41, [16, 56, 53, 18, 14, 61, 38], ⟨247, true, (77271/500000)⟩⟩, ⟨.polynomial 54, [49, 30, 19], ⟨35, true, (475733/1000000)⟩⟩]
def state36 : List Endpoint := [⟨35, true, (475733/1000000)⟩, ⟨247, true, (77271/500000)⟩, ⟨137, true, (54837/250000)⟩, ⟨369, true, (489/3125)⟩, ⟨136, true, (143479/1000000)⟩, ⟨69, true, (23419/250000)⟩, ⟨67, true, (6567/50000)⟩, ⟨56, true, (194797/1000000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 42, [75, 74, 13], ⟨23, true, (37163/125000)⟩⟩, ⟨.polynomial 61, [51, 31, 25], ⟨37, true, (225909/1000000)⟩⟩, ⟨.polynomial 18, [77, 9, 71], ⟨25, true, (380797/1000000)⟩⟩, ⟨.polynomial 55, [78, 9, 68], ⟨27, true, (15867/50000)⟩⟩, ⟨.polynomial 43, [17, 71, 8], ⟨123, true, (347783/1000000)⟩⟩, ⟨.polynomial 44, [18, 69, 8], ⟨239, true, (22549/62500)⟩⟩, ⟨.polynomial 45, [7, 74, 63], ⟨245, true, (170271/500000)⟩⟩, ⟨.polynomial 59, [0, 35, 43], ⟨249, true, (512893/1000000)⟩⟩]
def state37 : List Endpoint := [⟨249, true, (512893/1000000)⟩, ⟨245, true, (170271/500000)⟩, ⟨239, true, (22549/62500)⟩, ⟨123, true, (347783/1000000)⟩, ⟨27, true, (15867/50000)⟩, ⟨25, true, (380797/1000000)⟩, ⟨37, true, (225909/1000000)⟩, ⟨23, true, (37163/125000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 21, [77, 72, 18], ⟨259, true, (1321/3125)⟩⟩, ⟨.polynomial 23, [74, 73, 18], ⟨279, true, (70921/200000)⟩⟩, ⟨.polynomial 25, [4, 60], ⟨39, true, (207933/1000000)⟩⟩, ⟨.polynomial 57, [2, 60], ⟨59, true, (86/625)⟩⟩, ⟨.polynomial 26, [11], ⟨234, true, (37163/125000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [63, 26, 87, 88, 24, 31, 75], ⟨146, true, (245389/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [64, 27, 88, 89, 86, 31, 73], ⟨156, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [65, 28, 89, 90, 37, 31, 17], ⟨167, true, (179711/1000000)⟩⟩]
def state38 : List Endpoint := [⟨167, true, (179711/1000000)⟩, ⟨156, true, (117179/500000)⟩, ⟨146, true, (245389/1000000)⟩, ⟨234, true, (37163/125000)⟩, ⟨59, true, (86/625)⟩, ⟨39, true, (207933/1000000)⟩, ⟨279, true, (70921/200000)⟩, ⟨259, true, (1321/3125)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [65, 85, 23, 91, 15, 36], ⟨236, true, (22263/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 20, 81, 0, 93, 31, 88], ⟨16, true, (94671/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [60, 28, 82, 87, 67, 6], ⟨56, false, (100513/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [61, 29, 83, 88, 12, 11], ⟨246, true, (21081/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [54, 73, 43, 78, 34, 92, 2], ⟨17, true, (47571/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [60, 33, 76, 78, 8, 41, 16], ⟨237, true, (342829/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [61, 34, 77, 79, 43, 37, 26], ⟨367, true, (201121/1000000)⟩⟩, ⟨.polynomial 29, [10, 61], ⟨346, true, (48949/200000)⟩⟩]
def state39 : List Endpoint := [⟨346, true, (48949/200000)⟩, ⟨367, true, (201121/1000000)⟩, ⟨237, true, (342829/1000000)⟩, ⟨17, true, (47571/500000)⟩, ⟨246, true, (21081/200000)⟩, ⟨56, false, (100513/200000)⟩, ⟨16, true, (94671/1000000)⟩, ⟨236, true, (22263/200000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨346, true, (48949/200000)⟩, ⟨367, true, (201121/1000000)⟩, ⟨237, true, (342829/1000000)⟩, ⟨17, true, (47571/500000)⟩, ⟨246, true, (21081/200000)⟩, ⟨56, false, (100513/200000)⟩, ⟨16, true, (94671/1000000)⟩, ⟨236, true, (22263/200000)⟩, ⟨167, true, (179711/1000000)⟩, ⟨156, true, (117179/500000)⟩, ⟨146, true, (245389/1000000)⟩, ⟨234, true, (37163/125000)⟩, ⟨39, true, (207933/1000000)⟩, ⟨279, true, (70921/200000)⟩, ⟨259, true, (1321/3125)⟩, ⟨249, true, (512893/1000000)⟩, ⟨27, true, (15867/50000)⟩, ⟨25, true, (380797/1000000)⟩, ⟨37, true, (225909/1000000)⟩, ⟨35, true, (475733/1000000)⟩, ⟨137, true, (54837/250000)⟩, ⟨369, true, (489/3125)⟩, ⟨149, true, (1/5)⟩, ⟨356, false, (659989/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 20, 21, 22, 24, 26, 27, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 0, [64, 63, 7], ⟨23, true, (59463/200000)⟩⟩, ⟨.polynomial 31, [3, 58, 48], ⟨235, true, (528829/1000000)⟩⟩, ⟨.polynomial 58, [9, 55, 23], ⟨239, true, (72159/200000)⟩⟩, ⟨.polynomial 49, [7, 59, 13], ⟨124, true, (221897/500000)⟩⟩, ⟨.polynomial 32, [62, 60, 13], ⟨125, true, (210179/500000)⟩⟩, ⟨.polynomial 33, [61, 59, 13], ⟨127, true, (365711/1000000)⟩⟩, ⟨.polynomial 34, [53, 7, 48], ⟨356, true, (387121/1000000)⟩⟩, ⟨.polynomial 4, [26, 13, 70, 68, 12], ⟨13, true, (53413/500000)⟩⟩]
def state40 : List Endpoint := [⟨13, true, (53413/500000)⟩, ⟨356, true, (387121/1000000)⟩, ⟨127, true, (365711/1000000)⟩, ⟨125, true, (210179/500000)⟩, ⟨124, true, (221897/500000)⟩, ⟨239, true, (72159/200000)⟩, ⟨235, true, (528829/1000000)⟩, ⟨23, true, (59463/200000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 35, [7, 66, 72, 6, 46], ⟨236, true, (111349/1000000)⟩⟩, ⟨.polynomial 36, [4, 56, 66, 57, 46], ⟨157, true, (6521/62500)⟩⟩, ⟨.polynomial 52, [75, 32, 70, 6, 40], ⟨14, true, (104021/1000000)⟩⟩, ⟨.polynomial 8, [69, 23, 64, 30, 25, 74, 50], ⟨569, true, (237407/1000000)⟩⟩, ⟨.polynomial 9, [66, 24, 25, 75, 65, 30, 51], ⟨679, true, (5287/31250)⟩⟩, ⟨.polynomial 11, [24, 19, 64, 77, 9, 76, 49], ⟨46, true, (164987/1000000)⟩⟩, ⟨.polynomial 38, [12, 20, 62, 78, 9, 77, 50], ⟨56, true, (38979/200000)⟩⟩, ⟨.polynomial 53, [35, 79, 9, 78, 17, 21, 51], ⟨67, true, (131617/1000000)⟩⟩]
def state41 : List Endpoint := [⟨67, true, (131617/1000000)⟩, ⟨56, true, (38979/200000)⟩, ⟨46, true, (164987/1000000)⟩, ⟨679, true, (5287/31250)⟩, ⟨569, true, (237407/1000000)⟩, ⟨14, true, (104021/1000000)⟩, ⟨157, true, (6521/62500)⟩, ⟨236, true, (111349/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 60, [38, 80, 71, 2, 31, 22, 49], ⟨69, true, (23531/250000)⟩⟩, ⟨.polynomial 39, [9, 75, 23, 15, 80, 12, 55], ⟨136, true, (35903/250000)⟩⟩, ⟨.polynomial 40, [81, 32, 1, 16, 30, 76, 56], ⟨369, true, (157139/1000000)⟩⟩, ⟨.polynomial 12, [70, 32, 63, 16, 69, 74, 51], ⟨137, true, (219857/1000000)⟩⟩, ⟨.polynomial 41, [16, 67, 64, 18, 14, 72, 49], ⟨247, true, (154731/1000000)⟩⟩, ⟨.polynomial 54, [60, 38, 19], ⟨35, true, (476219/1000000)⟩⟩, ⟨.polynomial 42, [86, 85, 13], ⟨23, true, (297349/1000000)⟩⟩, ⟨.polynomial 61, [62, 39, 25], ⟨37, true, (113381/500000)⟩⟩]
def state42 : List Endpoint := [⟨37, true, (113381/500000)⟩, ⟨23, true, (297349/1000000)⟩, ⟨35, true, (476219/1000000)⟩, ⟨247, true, (154731/1000000)⟩, ⟨137, true, (219857/1000000)⟩, ⟨369, true, (157139/1000000)⟩, ⟨136, true, (35903/250000)⟩, ⟨69, true, (23531/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 18, [88, 9, 82], ⟨25, true, (76179/200000)⟩⟩, ⟨.polynomial 55, [89, 9, 79], ⟨27, true, (317617/1000000)⟩⟩, ⟨.polynomial 43, [17, 82, 8], ⟨123, true, (347961/1000000)⟩⟩, ⟨.polynomial 44, [18, 80, 8], ⟨239, true, (22593/62500)⟩⟩, ⟨.polynomial 45, [7, 85, 74], ⟨245, true, (340731/1000000)⟩⟩, ⟨.polynomial 59, [0, 43, 54], ⟨249, true, (514451/1000000)⟩⟩, ⟨.polynomial 21, [88, 83, 18], ⟨259, true, (423407/1000000)⟩⟩, ⟨.polynomial 23, [85, 84, 18], ⟨279, true, (22199/62500)⟩⟩]
def state43 : List Endpoint := [⟨279, true, (22199/62500)⟩, ⟨259, true, (423407/1000000)⟩, ⟨249, true, (514451/1000000)⟩, ⟨245, true, (340731/1000000)⟩, ⟨239, true, (22593/62500)⟩, ⟨123, true, (347961/1000000)⟩, ⟨27, true, (317617/1000000)⟩, ⟨25, true, (76179/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 62, [78, 76, 22], ⟨145, true, (9073/31250)⟩⟩, ⟨.polynomial 25, [5, 72], ⟨39, true, (208339/1000000)⟩⟩, ⟨.polynomial 57, [3, 72], ⟨59, true, (4307/31250)⟩⟩, ⟨.polynomial 26, [12], ⟨234, true, (297349/1000000)⟩⟩, ⟨.polynomial 63, [3], ⟨134, false, (22177/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [76, 28, 100, 101, 26, 33, 88], ⟨146, true, (245679/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 5,1, false⟩, [77, 29, 101, 102, 99, 33, 86], ⟨156, true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [78, 30, 102, 103, 42, 33, 19], ⟨167, true, (179961/1000000)⟩⟩]
def state44 : List Endpoint := [⟨167, true, (179961/1000000)⟩, ⟨156, true, (234359/1000000)⟩, ⟨146, true, (245679/1000000)⟩, ⟨134, false, (22177/31250)⟩, ⟨234, true, (297349/1000000)⟩, ⟨59, true, (4307/31250)⟩, ⟨39, true, (208339/1000000)⟩, ⟨145, true, (9073/31250)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨167, true, (179961/1000000)⟩, ⟨156, true, (234359/1000000)⟩, ⟨146, true, (245679/1000000)⟩, ⟨134, false, (22177/31250)⟩, ⟨234, true, (297349/1000000)⟩, ⟨59, true, (4307/31250)⟩, ⟨39, true, (208339/1000000)⟩, ⟨145, true, (9073/31250)⟩, ⟨279, true, (22199/62500)⟩, ⟨259, true, (423407/1000000)⟩, ⟨249, true, (514451/1000000)⟩, ⟨245, true, (340731/1000000)⟩, ⟨123, true, (347961/1000000)⟩, ⟨27, true, (317617/1000000)⟩, ⟨25, true, (76179/200000)⟩, ⟨37, true, (113381/500000)⟩, ⟨23, true, (297349/1000000)⟩, ⟨35, true, (476219/1000000)⟩, ⟨369, true, (157139/1000000)⟩, ⟨136, true, (35903/250000)⟩, ⟨56, true, (38979/200000)⟩, ⟨569, true, (237407/1000000)⟩, ⟨157, true, (6521/62500)⟩, ⟨13, true, (53413/500000)⟩, ⟨356, true, (387121/1000000)⟩, ⟨235, true, (528829/1000000)⟩, ⟨346, true, (48949/200000)⟩, ⟨367, true, (201121/1000000)⟩, ⟨149, true, (1/5)⟩, ⟨356, false, (659989/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 25, 28, 30, 32, 33, 38, 40, 41, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [44, 64, 20, 70, 16, 25], ⟨236, true, (55677/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [42, 19, 60, 0, 72, 24, 67], ⟨16, true, (94707/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [39, 23, 61, 66, 46, 7], ⟨56, false, (502537/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [40, 24, 62, 67, 14, 13], ⟨246, true, (105621/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [33, 52, 31, 57, 27, 71, 2], ⟨17, true, (23797/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [39, 27, 55, 57, 9, 30, 17], ⟨237, true, (21433/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [40, 28, 56, 58, 32, 30, 25], ⟨367, true, (201289/1000000)⟩⟩, ⟨.polynomial 0, [77, 76, 6], ⟨23, true, (148677/500000)⟩⟩]
def state45 : List Endpoint := [⟨23, true, (148677/500000)⟩, ⟨367, true, (201289/1000000)⟩, ⟨237, true, (21433/62500)⟩, ⟨17, true, (23797/250000)⟩, ⟨246, true, (105621/1000000)⟩, ⟨56, false, (502537/1000000)⟩, ⟨16, true, (94707/1000000)⟩, ⟨236, true, (55677/500000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 31, [2, 71, 61], ⟨235, true, (16529/31250)⟩⟩, ⟨.polynomial 58, [8, 68, 27], ⟨239, true, (361493/1000000)⟩⟩, ⟨.polynomial 49, [6, 72, 12], ⟨124, true, (4443/10000)⟩⟩, ⟨.polynomial 32, [75, 73, 12], ⟨125, true, (420359/1000000)⟩⟩, ⟨.polynomial 33, [74, 72, 12], ⟨127, true, (365961/1000000)⟩⟩, ⟨.polynomial 4, [30, 11, 82, 80, 10], ⟨13, true, (106957/1000000)⟩⟩, ⟨.polynomial 35, [6, 78, 84, 5, 58], ⟨236, true, (13921/125000)⟩⟩, ⟨.polynomial 52, [86, 43, 81, 4, 51], ⟨14, true, (104103/1000000)⟩⟩]
def state46 : List Endpoint := [⟨14, true, (104103/1000000)⟩, ⟨236, true, (13921/125000)⟩, ⟨13, true, (106957/1000000)⟩, ⟨127, true, (365961/1000000)⟩, ⟨125, true, (420359/1000000)⟩, ⟨124, true, (4443/10000)⟩, ⟨239, true, (361493/1000000)⟩, ⟨235, true, (16529/31250)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 8, [80, 22, 75, 33, 25, 85, 61], ⟨569, true, (118873/500000)⟩⟩, ⟨.polynomial 9, [77, 23, 25, 86, 76, 32, 62], ⟨679, true, (84789/500000)⟩⟩, ⟨.polynomial 11, [22, 16, 75, 88, 7, 87, 60], ⟨46, true, (165081/1000000)⟩⟩, ⟨.polynomial 38, [10, 17, 73, 89, 7, 88, 61], ⟨56, true, (97469/500000)⟩⟩, ⟨.polynomial 60, [48, 90, 81, 1, 30, 18, 59], ⟨69, true, (23581/250000)⟩⟩, ⟨.polynomial 39, [7, 85, 19, 12, 90, 9, 65], ⟨136, true, (143671/1000000)⟩⟩, ⟨.polynomial 40, [91, 31, 1, 13, 28, 86, 66], ⟨369, true, (157453/1000000)⟩⟩, ⟨.polynomial 12, [80, 31, 73, 13, 79, 84, 61], ⟨137, true, (220211/1000000)⟩⟩]
def state47 : List Endpoint := [⟨137, true, (220211/1000000)⟩, ⟨369, true, (157453/1000000)⟩, ⟨136, true, (143671/1000000)⟩, ⟨69, true, (23581/250000)⟩, ⟨56, true, (97469/500000)⟩, ⟨46, true, (165081/1000000)⟩, ⟨679, true, (84789/500000)⟩, ⟨569, true, (118873/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 41, [13, 77, 74, 15, 11, 82, 59], ⟨247, true, (154831/1000000)⟩⟩, ⟨.polynomial 54, [70, 39, 16], ⟨35, true, (7444/15625)⟩⟩, ⟨.polynomial 42, [96, 95, 11], ⟨23, true, (37171/125000)⟩⟩, ⟨.polynomial 61, [72, 40, 21], ⟨37, true, (113569/500000)⟩⟩, ⟨.polynomial 18, [98, 8, 92], ⟨25, true, (190469/500000)⟩⟩, ⟨.polynomial 64, [33, 61, 84], ⟨248, true, (141349/1000000)⟩⟩, ⟨.polynomial 43, [15, 92, 8], ⟨123, true, (348039/1000000)⟩⟩, ⟨.polynomial 44, [16, 90, 8], ⟨239, true, (361821/1000000)⟩⟩]
def state48 : List Endpoint := [⟨239, true, (361821/1000000)⟩, ⟨123, true, (348039/1000000)⟩, ⟨248, true, (141349/1000000)⟩, ⟨25, true, (190469/500000)⟩, ⟨37, true, (113569/500000)⟩, ⟨23, true, (37171/125000)⟩, ⟨35, true, (7444/15625)⟩, ⟨247, true, (154831/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨239, true, (361821/1000000)⟩, ⟨123, true, (348039/1000000)⟩, ⟨248, true, (141349/1000000)⟩, ⟨25, true, (190469/500000)⟩, ⟨37, true, (113569/500000)⟩, ⟨23, true, (37171/125000)⟩, ⟨35, true, (7444/15625)⟩, ⟨247, true, (154831/1000000)⟩, ⟨137, true, (220211/1000000)⟩, ⟨369, true, (157453/1000000)⟩, ⟨136, true, (143671/1000000)⟩, ⟨56, true, (97469/500000)⟩, ⟨679, true, (84789/500000)⟩, ⟨569, true, (118873/500000)⟩, ⟨14, true, (104103/1000000)⟩, ⟨236, true, (13921/125000)⟩, ⟨13, true, (106957/1000000)⟩, ⟨127, true, (365961/1000000)⟩, ⟨125, true, (420359/1000000)⟩, ⟨124, true, (4443/10000)⟩, ⟨235, true, (16529/31250)⟩, ⟨367, true, (201289/1000000)⟩, ⟨237, true, (21433/62500)⟩, ⟨17, true, (23797/250000)⟩, ⟨134, false, (22177/31250)⟩, ⟨145, true, (9073/31250)⟩, ⟨259, true, (423407/1000000)⟩, ⟨157, true, (6521/62500)⟩, ⟨149, true, (1/5)⟩, ⟨356, false, (659989/1000000)⟩, ⟨127, false, (178379/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 35, 39, 41, 54, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 45, [7, 59, 50], ⟨245, true, (340831/1000000)⟩⟩, ⟨.polynomial 59, [0, 27, 32], ⟨249, true, (257619/500000)⟩⟩, ⟨.polynomial 21, [62, 57, 15], ⟨259, true, (211873/500000)⟩⟩, ⟨.polynomial 23, [59, 58, 15], ⟨279, true, (177789/500000)⟩⟩, ⟨.polynomial 25, [4, 47], ⟨39, true, (208531/1000000)⟩⟩, ⟨.polynomial 57, [2, 47], ⟨59, true, (68967/500000)⟩⟩, ⟨.polynomial 65, [28, 38], ⟨278, true, (129729/500000)⟩⟩, ⟨.polynomial 26, [12], ⟨234, true, (37171/125000)⟩⟩]
def state49 : List Endpoint := [⟨234, true, (37171/125000)⟩, ⟨278, true, (129729/500000)⟩, ⟨59, true, (68967/500000)⟩, ⟨39, true, (208531/1000000)⟩, ⟨279, true, (177789/500000)⟩, ⟨259, true, (211873/500000)⟩, ⟨249, true, (257619/500000)⟩, ⟨245, true, (340831/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [51, 23, 73, 74, 22, 27, 62], ⟨146, true, (49167/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [52, 24, 74, 75, 32, 26, 17], ⟨167, true, (180117/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 2,3, false⟩, [52, 70, 21, 76, 15, 30], ⟨236, true, (11137/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [52, 62, 70, 33, 14, 17], ⟨57, true, (10589/100000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [52, 22, 70, 1, 19, 65, 60], ⟨467, true, (106459/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [52, 22, 68, 2, 80, 29, 75], ⟨16, true, (94723/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 0,5, false⟩, [49, 27, 69, 74, 56, 8], ⟨56, false, (125631/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [50, 28, 70, 75, 14, 13], ⟨246, true, (105731/1000000)⟩⟩]
def state50 : List Endpoint := [⟨246, true, (105731/1000000)⟩, ⟨56, false, (125631/250000)⟩, ⟨16, true, (94723/1000000)⟩, ⟨467, true, (106459/1000000)⟩, ⟨57, true, (10589/100000)⟩, ⟨236, true, (11137/100000)⟩, ⟨167, true, (180117/1000000)⟩, ⟨146, true, (49167/200000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [45, 62, 37, 67, 32, 79, 2], ⟨17, true, (95209/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [51, 44, 65, 67, 9, 37, 18], ⟨237, true, (342969/1000000)⟩⟩, ⟨.polynomial 0, [84, 83, 7], ⟨23, true, (29737/100000)⟩⟩, ⟨.polynomial 66, [83, 7, 69], ⟨45, true, (29189/100000)⟩⟩, ⟨.polynomial 31, [2, 79, 71], ⟨235, true, (528969/1000000)⟩⟩, ⟨.polynomial 58, [10, 76, 30], ⟨239, true, (361823/1000000)⟩⟩, ⟨.polynomial 49, [6, 80, 13], ⟨124, true, (222283/500000)⟩⟩, ⟨.polynomial 67, [82, 16, 68], ⟨258, true, (222729/500000)⟩⟩]
def state51 : List Endpoint := [⟨258, true, (222729/500000)⟩, ⟨124, true, (222283/500000)⟩, ⟨239, true, (361823/1000000)⟩, ⟨235, true, (528969/1000000)⟩, ⟨45, true, (29189/100000)⟩, ⟨23, true, (29737/100000)⟩, ⟨237, true, (342969/1000000)⟩, ⟨17, true, (95209/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 33, [82, 80, 14], ⟨127, true, (366117/1000000)⟩⟩, ⟨.polynomial 50, [75, 12, 71], ⟨456, true, (292459/1000000)⟩⟩, ⟨.polynomial 4, [32, 12, 91, 89, 11], ⟨13, true, (26753/250000)⟩⟩, ⟨.polynomial 35, [8, 87, 93, 6, 69], ⟨236, true, (6961/62500)⟩⟩, ⟨.polynomial 68, [5, 77, 30, 53, 66], ⟨148, true, (29849/250000)⟩⟩, ⟨.polynomial 8, [89, 24, 84, 35, 26, 94, 72], ⟨569, true, (118951/500000)⟩⟩, ⟨.polynomial 9, [86, 25, 26, 95, 85, 34, 73], ⟨679, true, (33957/200000)⟩⟩, ⟨.polynomial 11, [23, 17, 85, 97, 8, 96, 71], ⟨46, true, (20641/125000)⟩⟩]
def state52 : List Endpoint := [⟨46, true, (20641/125000)⟩, ⟨679, true, (33957/200000)⟩, ⟨569, true, (118951/500000)⟩, ⟨148, true, (29849/250000)⟩, ⟨236, true, (6961/62500)⟩, ⟨13, true, (26753/250000)⟩, ⟨456, true, (292459/1000000)⟩, ⟨127, true, (366117/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨46, true, (20641/125000)⟩, ⟨679, true, (33957/200000)⟩, ⟨569, true, (118951/500000)⟩, ⟨148, true, (29849/250000)⟩, ⟨236, true, (6961/62500)⟩, ⟨13, true, (26753/250000)⟩, ⟨456, true, (292459/1000000)⟩, ⟨127, true, (366117/1000000)⟩, ⟨258, true, (222729/500000)⟩, ⟨239, true, (361823/1000000)⟩, ⟨235, true, (528969/1000000)⟩, ⟨45, true, (29189/100000)⟩, ⟨237, true, (342969/1000000)⟩, ⟨17, true, (95209/1000000)⟩, ⟨16, true, (94723/1000000)⟩, ⟨234, true, (37171/125000)⟩, ⟨39, true, (208531/1000000)⟩, ⟨279, true, (177789/500000)⟩, ⟨259, true, (211873/500000)⟩, ⟨249, true, (257619/500000)⟩, ⟨137, true, (220211/1000000)⟩, ⟨125, true, (420359/1000000)⟩, ⟨134, false, (22177/31250)⟩, ⟨157, true, (6521/62500)⟩, ⟨149, true, (1/5)⟩, ⟨127, false, (178379/250000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨145, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨25, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 18, 24, 27, 28, 29, 30, 40, 50, 56, 59, 60, 62, 63, 64, 65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 53, [20, 56, 7, 55, 12, 14, 33], ⟨67, true, (131843/1000000)⟩⟩, ⟨.polynomial 60, [25, 57, 50, 1, 20, 15, 32], ⟨69, true, (94423/1000000)⟩⟩, ⟨.polynomial 39, [7, 54, 16, 12, 57, 23, 37], ⟨136, true, (143697/1000000)⟩⟩, ⟨.polynomial 40, [58, 21, 1, 13, 19, 55, 38], ⟨369, true, (78803/500000)⟩⟩, ⟨.polynomial 12, [50, 21, 44, 13, 49, 53, 34], ⟨137, true, (220437/1000000)⟩⟩, ⟨.polynomial 42, [61, 60, 9], ⟨23, true, (9293/31250)⟩⟩, ⟨.polynomial 42, [42, 61, 10], ⟨26, false, (229031/1000000)⟩⟩, ⟨.polynomial 55, [63, 6, 55], ⟨27, true, (317843/1000000)⟩⟩]
def state53 : List Endpoint := [⟨27, true, (317843/1000000)⟩, ⟨26, false, (229031/1000000)⟩, ⟨23, true, (9293/31250)⟩, ⟨137, true, (220437/1000000)⟩, ⟨369, true, (78803/500000)⟩, ⟨136, true, (143697/1000000)⟩, ⟨69, true, (94423/1000000)⟩, ⟨67, true, (131843/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 64, [23, 35, 52], ⟨248, true, (17671/125000)⟩⟩, ⟨.polynomial 43, [13, 59, 6], ⟨123, true, (348073/1000000)⟩⟩, ⟨.polynomial 21, [62, 57, 12], ⟨259, true, (211951/500000)⟩⟩, ⟨.polynomial 23, [59, 58, 12], ⟨279, true, (71157/200000)⟩⟩, ⟨.polynomial 57, [1, 47], ⟨59, true, (27597/200000)⟩⟩, ⟨.polynomial 69, [24, 39], ⟨49, true, (220843/1000000)⟩⟩, ⟨.polynomial 26, [8], ⟨234, true, (9293/31250)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [51, 19, 70, 71, 28, 22, 10], ⟨167, true, (180211/1000000)⟩⟩]
def state54 : List Endpoint := [⟨167, true, (180211/1000000)⟩, ⟨234, true, (9293/31250)⟩, ⟨49, true, (220843/1000000)⟩, ⟨59, true, (27597/200000)⟩, ⟨279, true, (71157/200000)⟩, ⟨259, true, (211951/500000)⟩, ⟨123, true, (348073/1000000)⟩, ⟨248, true, (17671/125000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 4,8, true⟩, [50, 59, 67, 28, 7, 60, 57], ⟨478, true, (98973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [49, 13, 64, 21, 74, 22, 71], ⟨16, true, (9473/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 4,8, true⟩, [43, 2, 66, 68, 9, 21, 1], ⟨468, true, (56171/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [48, 42, 59, 61, 4, 29, 9], ⟨237, true, (342987/1000000)⟩⟩]
def state55 : List Endpoint := [⟨237, true, (342987/1000000)⟩, ⟨468, true, (56171/500000)⟩, ⟨16, true, (9473/100000)⟩, ⟨478, true, (98973/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-9293/31250),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-220843/1000000),[])]
def factor3 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-27597/200000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-9293/31250),[])]
def factor7 : Polynomial := [(1,[2]), (-1,[1]), ((-528969/1000000),[])]
def factor8 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-222729/500000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-211951/500000),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((22177/31250),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-1/5),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((229031/1000000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-6961/62500),[])]
def factor16 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((247407/1000000),[])]
def factor17 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-56171/500000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((707541/1000000),[]), (1,[3, 6])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-118951/500000),[])]
def factor20 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-9473/100000),[])]
def factor21 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-143697/1000000),[])]
def factor22 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-317843/1000000),[])]
def factor23 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-342987/1000000),[])]
def factor24 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-98973/1000000),[])]
def factor25 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[8, 13]), (-1,[7, 8]), (-1,[6, 13]), (-1,[9, 12]), (1,[6, 9]), (1,[7, 12]), ((-33957/200000),[])]
def factor27 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-366117/1000000),[])]
def factor33 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-71157/200000),[])]
def factor36 : Polynomial := [(1,[2]),(-1,[4])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[3]), (-1,[0]), ((-21/250),[])]
def factor44 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation45
def terms : SignedPoly := [((-279/500),[]), (1,[(0,2,4)]), (1,[(0,4,5)]), (-1,[(0,6,7)]), (1,[(4,6,7)])]
end CoordinateRelation45
def factor45 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), ((221/500),[]), (-1,[3, 4]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[3, 6]), (-1,[9]), (1,[7]), (1,[3, 8])]
def factor46 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor47 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
namespace CoordinateRelation48
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,2,3)]), (1,[(0,3,5)]), (-1,[(0,6,7)]), (1,[(3,6,7)])]
end CoordinateRelation48
def factor48 : Polynomial := [(-1,[0, 1]), (1,[2]), (1,[0, 4]), (1,[0, 6]), (-1,[0, 8]), (-1,[2, 9]), (1,[2, 7]), ((-2697/5000),[])]
namespace CoordinateRelation49
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation49
def factor49 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (9293/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((9293/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (220843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((220843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (27597/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((27597/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (9293/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((9293/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (528969/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((528969/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (222729/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((222729/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (211951/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((211951/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (22177/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((22177/31250):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (1/5)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((1/5):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, false, (229031/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((229031/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (6961/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((6961/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, false, (247407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,6)) ≤ (((247407/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (56171/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((56171/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (292459/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((292459/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (118951/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((118951/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (9473/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((9473/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (143697/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((143697/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (317843/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((317843/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (342987/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((342987/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (98973/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((98973/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (33957/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) true hs (by decide) (by decide +kernel)
    change (((33957/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (366117/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((366117/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (71157/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((71157/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.1
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation45.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 4) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 4) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 4) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (5,2,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := true) hs (by decide +kernel)))
      have hu := p.spread_area_ceilings.1
      have hS := hSpread.2 (by
        norm_num [quadArea,octagonXY,sarea] at hu ⊢
        nlinarith only [hu])
      have hg := neg_le_abs (sarea (W 4) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation45.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation45.terms) hs (by decide +kernel) hr
    unfold factor45
    norm_num [CoordinateRelation45.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := signed_clause hs CoordinateRelation48.terms (by
      have hSpread := p.quad_spread (i := 5) (j := 0) (k := 1) (l := 2) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 5) (b := 0)
          (c := 2) (d := 3) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 3) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 5) (b := 0) (c := 2) (d := 3) (r := 7) hs (by decide +kernel))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,3,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,3,7)) (sg := true) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (5,2,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (5,2,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := neg_le_abs (sarea (W 3) (W 6) (W 7)-sarea (W 0) (W 6) (W 7))
      norm_num [CoordinateRelation48.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation48.terms) hs (by decide +kernel) hr
    unfold factor48
    norm_num [CoordinateRelation48.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation49.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation49.rel.index facts true).getD [] = (CoordinateRelation49.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation49.rel.terms) hs (by decide +kernel) hr
    unfold factor49
    norm_num [CoordinateRelation49.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((270209/500000),(544067/1000000)), ((137901/500000),(279493/1000000)), ((822381/1000000),(103259/125000)), ((112141/200000),(674657/1000000)), ((147999/200000),(103259/125000)), ((761247/1000000),(421201/500000)), ((328963/1000000),(88911/250000)), ((61467/250000),(128697/500000)), ((1241/2000),(46873/62500)), ((171937/250000),(349637/500000)), ((117661/125000),1), ((6603/40000),(304149/1000000)), ((49013/200000),(419749/1000000)), ((938259/1000000),1)]

def box0 : Box := [((394927/1000000),(31657/55000)), ((193119/1000000),(179921/500000)), ((320079/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((653373/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((193119/1000000),(31657/55000)), ((127523/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(394927/1000000)⟩, ⟨0,1,false,(179921/500000)⟩, ⟨0,2,true,(320079/500000)⟩, ⟨1,1,true,(193119/1000000)⟩, ⟨1,5,true,(653373/1000000)⟩, ⟨2,13,true,(154853/250000)⟩, ⟨3,13,true,(127523/200000)⟩, ⟨4,12,true,(193119/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((394927/1000000),(31657/55000)), ((193119/1000000),(173763/500000)), ((90261/125000),(437197/500000)), ((435157/1000000),(220/251)), ((617021/1000000),(220/251)), ((653373/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((335027/500000),1), ((136089/1000000),(31657/55000)), ((193119/1000000),(452593/1000000)), ((127523/200000),1)]
def cutGroup1 : List Cut := [⟨5,11,true,(136089/1000000)⟩, ⟨6,3,true,(435157/1000000)⟩, ⟨7,1,false,(173763/500000)⟩, ⟨7,2,true,(90261/125000)⟩, ⟨8,10,true,(335027/500000)⟩, ⟨9,4,true,(617021/1000000)⟩, ⟨9,12,false,(452593/1000000)⟩, ⟨10,2,false,(437197/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((394927/1000000),(31657/55000)), ((193119/1000000),(173763/500000)), ((90261/125000),(437197/500000)), ((470727/1000000),(731329/1000000)), ((617021/1000000),(220/251)), ((653373/1000000),(863911/1000000)), ((31/251),(818777/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((435671/500000),1), ((136089/1000000),(16933/31250)), ((193119/1000000),(452593/1000000)), ((16717/20000),1)]
def cutGroup2 : List Cut := [⟨10,3,true,(470727/1000000)⟩, ⟨10,10,true,(435671/500000)⟩, ⟨10,11,false,(16933/31250)⟩, ⟨11,3,false,(731329/1000000)⟩, ⟨12,13,true,(192677/250000)⟩, ⟨13,5,false,(863911/1000000)⟩, ⟨13,13,true,(16717/20000)⟩, ⟨14,6,false,(818777/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((394927/1000000),(31657/55000)), ((193119/1000000),(173763/500000)), ((90261/125000),(437197/500000)), ((470727/1000000),(731329/1000000)), ((617021/1000000),(220/251)), ((653373/1000000),(863911/1000000)), ((201989/1000000),(542597/1000000)), ((163481/1000000),(100001/200000)), ((31/251),(220/251)), ((31/251),(220/251)), ((435671/500000),1), ((136089/1000000),(16933/31250)), ((193119/1000000),(452593/1000000)), ((16717/20000),1)]
def cutGroup3 : List Cut := [⟨15,7,true,(163481/1000000)⟩, ⟨16,7,false,(165131/250000)⟩, ⟨17,6,false,(811267/1000000)⟩, ⟨18,6,false,(90113/125000)⟩, ⟨19,7,false,(20371/31250)⟩, ⟨20,6,true,(201989/1000000)⟩, ⟨21,6,false,(542597/1000000)⟩, ⟨21,7,false,(100001/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((394927/1000000),(31657/55000)), ((193119/1000000),(173763/500000)), ((90261/125000),(437197/500000)), ((470727/1000000),(731329/1000000)), ((617021/1000000),(220/251)), ((653373/1000000),(863911/1000000)), ((201989/1000000),(464467/1000000)), ((163481/1000000),(336261/1000000)), ((198697/500000),(865103/1000000)), ((117673/200000),(220/251)), ((435671/500000),1), ((136089/1000000),(16933/31250)), ((193119/1000000),(452593/1000000)), ((16717/20000),1)]
def cutGroup4 : List Cut := [⟨22,8,true,(185263/500000)⟩, ⟨23,9,true,(62931/125000)⟩, ⟨24,8,false,(865103/1000000)⟩, ⟨25,8,true,(6107/15625)⟩, ⟨26,8,true,(198697/500000)⟩, ⟨27,9,true,(117673/200000)⟩, ⟨28,6,false,(464467/1000000)⟩, ⟨28,7,false,(336261/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((394927/1000000),(31657/55000)), ((193119/1000000),(173763/500000)), ((90261/125000),(437197/500000)), ((470727/1000000),(731329/1000000)), ((617021/1000000),(437197/500000)), ((653373/1000000),(863911/1000000)), ((286119/1000000),(216199/500000)), ((163481/1000000),(336261/1000000)), ((68613/125000),(156647/200000)), ((117673/200000),(220/251)), ((435671/500000),1), ((136089/1000000),(16933/31250)), ((193119/1000000),(452593/1000000)), ((16717/20000),1)]
def cutGroup5 : List Cut := [⟨29,6,true,(225601/1000000)⟩, ⟨30,6,true,(286119/1000000)⟩, ⟨31,8,false,(156647/200000)⟩, ⟨32,8,true,(52341/125000)⟩, ⟨33,8,true,(66941/125000)⟩, ⟨34,6,false,(216199/500000)⟩, ⟨35,8,true,(68613/125000)⟩, ⟨36,4,false,(437197/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((394927/1000000),(31657/55000)), ((201249/1000000),(173763/500000)), ((90261/125000),(843651/1000000)), ((235573/500000),(731329/1000000)), ((617021/1000000),(843651/1000000)), ((653373/1000000),(857041/1000000)), ((286119/1000000),(216199/500000)), ((163481/1000000),(336261/1000000)), ((68613/125000),(156647/200000)), ((117673/200000),(220/251)), ((435671/500000),1), ((34127/250000),(396691/1000000)), ((201249/1000000),(452593/1000000)), ((16717/20000),1)]
def cutGroup6 : List Cut := [⟨37,11,true,(34127/250000)⟩, ⟨38,2,false,(843651/1000000)⟩, ⟨38,3,true,(235573/500000)⟩, ⟨38,11,false,(396691/1000000)⟩, ⟨39,4,false,(843651/1000000)⟩, ⟨40,5,false,(857041/1000000)⟩, ⟨41,12,true,(201249/1000000)⟩, ⟨42,1,true,(201249/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((7233/15625),(279353/500000)), ((201249/1000000),(31173/100000)), ((73317/100000),(843651/1000000)), ((478927/1000000),(731329/1000000)), ((617021/1000000),(843651/1000000)), ((165633/250000),(857041/1000000)), ((286119/1000000),(216199/500000)), ((163481/1000000),(336261/1000000)), ((68613/125000),(156647/200000)), ((117673/200000),(427417/500000)), ((435671/500000),1), ((34127/250000),(396691/1000000)), ((201249/1000000),(452593/1000000)), ((16717/20000),1)]
def cutGroup7 : List Cut := [⟨42,5,true,(165633/250000)⟩, ⟨43,3,true,(478927/1000000)⟩, ⟨44,0,false,(27953/50000)⟩, ⟨45,9,false,(427417/500000)⟩, ⟨0,0,true,(7233/15625)⟩, ⟨0,1,false,(31173/100000)⟩, ⟨0,2,true,(73317/100000)⟩, ⟨1,0,false,(279353/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((7233/15625),(279353/500000)), ((235963/1000000),(31173/100000)), ((191233/250000),(843651/1000000)), ((122339/250000),(731329/1000000)), ((131973/200000),(843651/1000000)), ((761247/1000000),(857041/1000000)), ((286119/1000000),(216199/500000)), ((163481/1000000),(336261/1000000)), ((68613/125000),(156647/200000)), ((117673/200000),(427417/500000)), ((435671/500000),1), ((153039/1000000),(396691/1000000)), ((235963/1000000),(419749/1000000)), ((16717/20000),1)]
def cutGroup8 : List Cut := [⟨1,1,true,(235963/1000000)⟩, ⟨1,5,true,(761247/1000000)⟩, ⟨4,12,true,(235963/1000000)⟩, ⟨5,11,true,(153039/1000000)⟩, ⟨6,3,true,(122339/250000)⟩, ⟨7,2,true,(191233/250000)⟩, ⟨9,4,true,(131973/200000)⟩, ⟨9,12,false,(419749/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((7233/15625),(279353/500000)), ((235963/1000000),(31173/100000)), ((191233/250000),(419591/500000)), ((548669/1000000),(699779/1000000)), ((131973/200000),(843651/1000000)), ((761247/1000000),(846961/1000000)), ((286119/1000000),(216199/500000)), ((163481/1000000),(336261/1000000)), ((68613/125000),(156647/200000)), ((117673/200000),(427417/500000)), ((117661/125000),1), ((153039/1000000),(335699/1000000)), ((235963/1000000),(419749/1000000)), ((938259/1000000),1)]
def cutGroup9 : List Cut := [⟨10,2,false,(419591/500000)⟩, ⟨10,3,true,(548669/1000000)⟩, ⟨10,10,true,(117661/125000)⟩, ⟨10,11,false,(335699/1000000)⟩, ⟨11,3,false,(699779/1000000)⟩, ⟨12,13,true,(872017/1000000)⟩, ⟨13,5,false,(846961/1000000)⟩, ⟨13,13,true,(938259/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((7233/15625),(279353/500000)), ((235963/1000000),(31173/100000)), ((191233/250000),(419591/500000)), ((548669/1000000),(699779/1000000)), ((131973/200000),(843651/1000000)), ((761247/1000000),(846961/1000000)), ((328963/1000000),(395401/1000000)), ((46159/250000),(128697/500000)), ((8878/15625),(156647/200000)), ((171937/250000),(846961/1000000)), ((117661/125000),1), ((153039/1000000),(335699/1000000)), ((235963/1000000),(419749/1000000)), ((938259/1000000),1)]
def cutGroup10 : List Cut := [⟨15,7,true,(46159/250000)⟩, ⟨46,9,false,(846961/1000000)⟩, ⟨47,6,false,(423139/1000000)⟩, ⟨25,8,true,(8878/15625)⟩, ⟨27,9,true,(171937/250000)⟩, ⟨28,6,false,(395401/1000000)⟩, ⟨28,7,false,(128697/500000)⟩, ⟨30,6,true,(328963/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((7233/15625),(279353/500000)), ((137901/500000),(31173/100000)), ((191233/250000),(419591/500000)), ((548669/1000000),(699779/1000000)), ((147999/200000),(419591/500000)), ((761247/1000000),(846961/1000000)), ((328963/1000000),(88911/250000)), ((41447/200000),(128697/500000)), ((1241/2000),(46873/62500)), ((171937/250000),(846961/1000000)), ((117661/125000),1), ((6603/40000),(335699/1000000)), ((235963/1000000),(419749/1000000)), ((938259/1000000),1)]
def cutGroup11 : List Cut := [⟨31,8,false,(46873/62500)⟩, ⟨33,8,true,(1241/2000)⟩, ⟨34,1,true,(137901/500000)⟩, ⟨34,4,true,(147999/200000)⟩, ⟨34,6,false,(88911/250000)⟩, ⟨34,7,true,(41447/200000)⟩, ⟨36,4,false,(419591/500000)⟩, ⟨37,11,true,(6603/40000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((7233/15625),(544067/1000000)), ((137901/500000),(31173/100000)), ((191233/250000),(103259/125000)), ((112141/200000),(699779/1000000)), ((147999/200000),(103259/125000)), ((761247/1000000),(421201/500000)), ((328963/1000000),(88911/250000)), ((41447/200000),(128697/500000)), ((1241/2000),(46873/62500)), ((171937/250000),(198101/250000)), ((117661/125000),1), ((6603/40000),(304149/1000000)), ((49013/200000),(419749/1000000)), ((938259/1000000),1)]
def cutGroup12 : List Cut := [⟨38,2,false,(103259/125000)⟩, ⟨38,3,true,(112141/200000)⟩, ⟨38,11,false,(304149/1000000)⟩, ⟨39,4,false,(103259/125000)⟩, ⟨40,5,false,(421201/500000)⟩, ⟨41,12,true,(49013/200000)⟩, ⟨42,0,false,(544067/1000000)⟩, ⟨48,9,false,(198101/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨45,7,true,(61467/250000)⟩, ⟨45,9,false,(349637/500000)⟩, ⟨49,3,false,(674657/1000000)⟩, ⟨0,0,true,(270209/500000)⟩, ⟨0,1,false,(279493/1000000)⟩, ⟨0,2,true,(822381/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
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
  have hbox := refineBox_sound hbox hf cutCheck7
  have hbox := refineBox_sound hbox hf cutCheck8
  have hbox := refineBox_sound hbox hf cutCheck9
  have hbox := refineBox_sound hbox hf cutCheck10
  have hbox := refineBox_sound hbox hf cutCheck11
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state55, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor1.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor1 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hACP hBHP hBPS hCFQ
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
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
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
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
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  exact coordinate_false p hs hstate55

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmmmpp
