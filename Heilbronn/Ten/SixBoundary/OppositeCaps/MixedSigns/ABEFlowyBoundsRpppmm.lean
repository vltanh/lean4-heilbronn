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

/-! The scalar contradiction of the AB/EF route BoundsRpppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRpppmm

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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (6,9,0) true, Bracket.fact (6,8,2) false, Bracket.fact (4,6,0) false, Bracket.fact (6,8,9) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,6,1) false) :: (Bracket.fact (4,6,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central false, .hull 3, false, false⟩, ⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (4,6,0) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩]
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
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,9) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-105001787101/607420000000))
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (1,[249, 57]), (-1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C15.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C15.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [45, 35, 43, 39, 2], ⟨246, true, (157213/1000000)⟩⟩, ⟨.polynomial 1, [67, 25, 56, 46, 9], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 2, [47, 28, 46, 30, 9], ⟨148, true, (22037/200000)⟩⟩, ⟨.polynomial 3, [48, 22, 41, 31, 7], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 4, [43, 58, 39, 61, 42, 60, 18], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 5, [50, 54, 2, 68, 49, 57, 8], ⟨46, true, (9941/100000)⟩⟩, ⟨.polynomial 6, [63, 46, 30, 71, 61, 48, 13], ⟨17, true, (112813/1000000)⟩⟩, ⟨.polynomial 7, [69, 3, 41, 64, 68, 31, 13], ⟨79, true, (96751/1000000)⟩⟩]
def state0 : List Endpoint := [⟨79, true, (96751/1000000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨46, true, (9941/100000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨246, true, (157213/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 25, 4, 48, 46, 35, 13], ⟨157, true, (57877/500000)⟩⟩, ⟨.polynomial 9, [72, 3, 8], ⟨24, true, (349623/1000000)⟩⟩, ⟨.polynomial 10, [65, 3, 34], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 11, [66, 3, 32], ⟨49, true, (282751/1000000)⟩⟩, ⟨.polynomial 12, [51, 47, 7], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 13, [2, 22], ⟨15, true, (97267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [28, 13, 8, 77, 72, 60, 46], ⟨368, true, (135379/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [27, 51, 64, 78, 70, 13, 37], ⟨467, true, (9739/100000)⟩⟩]
def state1 : List Endpoint := [⟨467, true, (9739/100000)⟩, ⟨368, true, (135379/1000000)⟩, ⟨15, true, (97267/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨49, true, (282751/1000000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨24, true, (349623/1000000)⟩, ⟨157, true, (57877/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [28, 52, 65, 79, 67, 3, 31], ⟨169, true, (63127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [27, 2, 66, 76, 3, 47, 37], ⟨156, true, (162341/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [26, 42, 11, 73, 32, 31], ⟨27, false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [27, 43, 12, 74, 9, 64], ⟨247, true, (25779/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [27, 47, 60, 0, 81, 8, 73], ⟨79, true, (35911/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [28, 48, 61, 1, 8, 17, 40], ⟨179, true, (62051/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [29, 49, 62, 2, 57, 45, 40], ⟨679, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [25, 6, 58, 62, 29, 19], ⟨146, false, (143549/250000)⟩⟩]
def state2 : List Endpoint := [⟨146, false, (143549/250000)⟩, ⟨679, true, (118069/1000000)⟩, ⟨179, true, (62051/500000)⟩, ⟨79, true, (35911/250000)⟩, ⟨247, true, (25779/200000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨156, true, (162341/1000000)⟩, ⟨169, true, (63127/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [26, 7, 59, 63, 29, 24], ⟨469, false, (343127/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [27, 8, 60, 64, 65, 16, 42], ⟨567, true, (24169/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 3, 47, 10, 15, 78, 77], ⟨17, true, (128409/1000000)⟩⟩, ⟨.polynomial 14, [72, 29], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 15, [65, 12], ⟨124, true, (17431/25000)⟩⟩, ⟨.polynomial 16, [88, 78, 14], ⟨38, true, (321379/1000000)⟩⟩, ⟨.polynomial 17, [85, 3, 54], ⟨14, true, (314409/1000000)⟩⟩, ⟨.polynomial 18, [86, 10, 52], ⟨49, true, (82411/250000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (82411/250000)⟩, ⟨14, true, (314409/1000000)⟩, ⟨38, true, (321379/1000000)⟩, ⟨124, true, (17431/25000)⟩, ⟨249, true, (24029/62500)⟩, ⟨17, true, (128409/1000000)⟩, ⟨567, true, (24169/250000)⟩, ⟨469, false, (343127/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨49, true, (82411/250000)⟩, ⟨14, true, (314409/1000000)⟩, ⟨38, true, (321379/1000000)⟩, ⟨124, true, (17431/25000)⟩, ⟨249, true, (24029/62500)⟩, ⟨567, true, (24169/250000)⟩, ⟨469, false, (343127/500000)⟩, ⟨146, false, (143549/250000)⟩, ⟨679, true, (118069/1000000)⟩, ⟨179, true, (62051/500000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨156, true, (162341/1000000)⟩, ⟨169, true, (63127/500000)⟩, ⟨467, true, (9739/100000)⟩, ⟨46, true, (9941/100000)⟩, ⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 15, 16, 26, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 91, 92, 95, 96] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [50, 48, 11], ⟨125, true, (348341/1000000)⟩⟩, ⟨.polynomial 20, [49, 46, 13], ⟨129, true, (156127/500000)⟩⟩, ⟨.polynomial 21, [40, 15, 7], ⟨456, true, (143533/500000)⟩⟩, ⟨.polynomial 22, [38, 16, 32], ⟨146, true, (28339/100000)⟩⟩, ⟨.polynomial 23, [17, 37, 12], ⟨469, true, (308459/1000000)⟩⟩, ⟨.polynomial 0, [8, 50, 9, 53, 22], ⟨246, true, (174777/1000000)⟩⟩, ⟨.polynomial 2, [9, 43, 57, 45, 28], ⟨148, true, (55311/500000)⟩⟩, ⟨.polynomial 24, [10, 20, 1, 42, 14], ⟨247, true, (146567/1000000)⟩⟩]
def state4 : List Endpoint := [⟨247, true, (146567/1000000)⟩, ⟨148, true, (55311/500000)⟩, ⟨246, true, (174777/1000000)⟩, ⟨469, true, (308459/1000000)⟩, ⟨146, true, (28339/100000)⟩, ⟨456, true, (143533/500000)⟩, ⟨129, true, (156127/500000)⟩, ⟨125, true, (348341/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 3, [11, 39, 6, 47, 27], ⟨149, true, (123203/1000000)⟩⟩, ⟨.polynomial 25, [13, 40, 7, 45, 24], ⟨259, true, (28143/250000)⟩⟩, ⟨.polynomial 4, [58, 10, 55, 11, 8, 24, 38], ⟨169, true, (65897/500000)⟩⟩, ⟨.polynomial 5, [14, 66, 4, 74, 62, 69, 29], ⟨46, true, (99817/1000000)⟩⟩, ⟨.polynomial 26, [8, 61, 25, 11, 47, 62, 34], ⟨167, true, (99897/1000000)⟩⟩, ⟨.polynomial 27, [1, 11, 8, 77, 13, 61, 34], ⟨69, true, (20653/200000)⟩⟩, ⟨.polynomial 8, [17, 44, 5, 63, 12, 52, 34], ⟨157, true, (15023/125000)⟩⟩, ⟨.polynomial 9, [78, 3, 9], ⟨24, true, (183797/500000)⟩⟩]
def state5 : List Endpoint := [⟨24, true, (183797/500000)⟩, ⟨157, true, (15023/125000)⟩, ⟨69, true, (20653/200000)⟩, ⟨167, true, (99897/1000000)⟩, ⟨46, true, (99817/1000000)⟩, ⟨169, true, (65897/500000)⟩, ⟨259, true, (28143/250000)⟩, ⟨149, true, (123203/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [79, 2, 61], ⟨29, true, (57853/200000)⟩⟩, ⟨.polynomial 29, [65, 64, 4], ⟨127, true, (285897/1000000)⟩⟩, ⟨.polynomial 12, [66, 63, 7], ⟨129, true, (158897/500000)⟩⟩, ⟨.polynomial 30, [54, 32, 6], ⟨146, true, (290287/1000000)⟩⟩, ⟨.polynomial 13, [21, 43], ⟨15, true, (12793/125000)⟩⟩, ⟨.polynomial 31, [18, 28], ⟨145, true, (125939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [50, 16, 10, 85, 24, 74, 65], ⟨368, true, (2357/15625)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [33, 70, 79, 86, 82, 13, 53], ⟨569, true, (6011/62500)⟩⟩]
def state6 : List Endpoint := [⟨569, true, (6011/62500)⟩, ⟨368, true, (2357/15625)⟩, ⟨145, true, (125939/1000000)⟩, ⟨15, true, (12793/125000)⟩, ⟨146, true, (290287/1000000)⟩, ⟨129, true, (158897/500000)⟩, ⟨127, true, (285897/1000000)⟩, ⟨29, true, (57853/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [34, 71, 80, 87, 81, 5, 33], ⟨169, true, (67263/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 71, 80, 88, 85, 17, 59], ⟨467, true, (20331/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [50, 3, 81, 87, 5, 67, 58], ⟨156, true, (165777/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [49, 65, 76, 19, 10, 27, 86], ⟨79, true, (37837/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [50, 66, 77, 20, 9, 19, 59], ⟨179, true, (127369/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [51, 67, 78, 21, 74, 24, 5], ⟨679, true, (61357/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [51, 10, 78, 24, 20, 66, 61], ⟨569, true, (49741/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [52, 66, 13, 23, 21, 67, 62], ⟨579, true, (23769/250000)⟩⟩]
def state7 : List Endpoint := [⟨579, true, (23769/250000)⟩, ⟨569, true, (49741/500000)⟩, ⟨679, true, (61357/500000)⟩, ⟨179, true, (127369/1000000)⟩, ⟨79, true, (37837/250000)⟩, ⟨156, true, (165777/1000000)⟩, ⟨467, true, (20331/200000)⟩, ⟨169, true, (67263/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [49, 7, 77, 80, 53, 23], ⟨146, false, (143337/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [50, 8, 78, 81, 82, 18, 1], ⟨567, true, (97727/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [40, 4, 67, 8, 35, 92, 91], ⟨17, true, (132591/1000000)⟩⟩, ⟨.polynomial 14, [38, 52], ⟨249, true, (386259/1000000)⟩⟩, ⟨.polynomial 15, [83, 10], ⟨124, true, (140301/200000)⟩⟩, ⟨.polynomial 16, [98, 92, 14], ⟨38, true, (21053/62500)⟩⟩, ⟨.polynomial 17, [98, 3, 73], ⟨14, true, (318591/1000000)⟩⟩, ⟨.polynomial 18, [99, 11, 72], ⟨49, true, (84337/250000)⟩⟩]
def state8 : List Endpoint := [⟨49, true, (84337/250000)⟩, ⟨14, true, (318591/1000000)⟩, ⟨38, true, (21053/62500)⟩, ⟨124, true, (140301/200000)⟩, ⟨249, true, (386259/1000000)⟩, ⟨17, true, (132591/1000000)⟩, ⟨567, true, (97727/1000000)⟩, ⟨146, false, (143337/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨49, true, (84337/250000)⟩, ⟨14, true, (318591/1000000)⟩, ⟨38, true, (21053/62500)⟩, ⟨124, true, (140301/200000)⟩, ⟨249, true, (386259/1000000)⟩, ⟨567, true, (97727/1000000)⟩, ⟨146, false, (143337/250000)⟩, ⟨579, true, (23769/250000)⟩, ⟨569, true, (49741/500000)⟩, ⟨679, true, (61357/500000)⟩, ⟨179, true, (127369/1000000)⟩, ⟨156, true, (165777/1000000)⟩, ⟨467, true, (20331/200000)⟩, ⟨169, true, (67263/500000)⟩, ⟨145, true, (125939/1000000)⟩, ⟨29, true, (57853/200000)⟩, ⟨24, true, (183797/500000)⟩, ⟨167, true, (99897/1000000)⟩, ⟨46, true, (99817/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 23, 24, 27, 28, 46, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 19, [53, 51, 11], ⟨125, true, (351777/1000000)⟩⟩, ⟨.polynomial 20, [52, 49, 14], ⟨129, true, (160263/500000)⟩⟩, ⟨.polynomial 21, [44, 14, 7], ⟨456, true, (146191/500000)⟩⟩, ⟨.polynomial 22, [42, 15, 20], ⟨146, true, (36819/125000)⟩⟩, ⟨.polynomial 23, [16, 41, 13], ⟨469, true, (317369/1000000)⟩⟩, ⟨.polynomial 32, [62, 59, 60, 8, 29], ⟨234, true, (54321/500000)⟩⟩, ⟨.polynomial 0, [9, 54, 10, 57, 29], ⟨246, true, (43939/250000)⟩⟩, ⟨.polynomial 2, [10, 48, 61, 21, 35], ⟨148, true, (4461/40000)⟩⟩]
def state9 : List Endpoint := [⟨148, true, (4461/40000)⟩, ⟨246, true, (43939/250000)⟩, ⟨234, true, (54321/500000)⟩, ⟨469, true, (317369/1000000)⟩, ⟨146, true, (36819/125000)⟩, ⟨456, true, (146191/500000)⟩, ⟨129, true, (160263/500000)⟩, ⟨125, true, (351777/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 24, [11, 20, 1, 47, 14], ⟨247, true, (30577/200000)⟩⟩, ⟨.polynomial 3, [12, 44, 7, 23, 34], ⟨149, true, (62911/500000)⟩⟩, ⟨.polynomial 25, [14, 45, 8, 50, 31], ⟨259, true, (114199/1000000)⟩⟩, ⟨.polynomial 4, [62, 11, 59, 12, 9, 29, 45], ⟨169, true, (134777/1000000)⟩⟩, ⟨.polynomial 5, [15, 70, 4, 78, 66, 73, 36], ⟨46, true, (10039/100000)⟩⟩, ⟨.polynomial 26, [9, 65, 25, 12, 52, 66, 41], ⟨167, true, (104061/1000000)⟩⟩, ⟨.polynomial 27, [1, 12, 9, 81, 14, 65, 41], ⟨69, true, (5309/50000)⟩⟩, ⟨.polynomial 33, [31, 22, 15, 67, 30, 57, 41], ⟨57, true, (2659/25000)⟩⟩]
def state10 : List Endpoint := [⟨57, true, (2659/25000)⟩, ⟨69, true, (5309/50000)⟩, ⟨167, true, (104061/1000000)⟩, ⟨46, true, (10039/100000)⟩, ⟨169, true, (134777/1000000)⟩, ⟨259, true, (114199/1000000)⟩, ⟨149, true, (62911/500000)⟩, ⟨247, true, (30577/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 8, [19, 23, 6, 68, 14, 58, 42], ⟨157, true, (123453/1000000)⟩⟩, ⟨.polynomial 9, [83, 4, 10], ⟨24, true, (184573/500000)⟩⟩, ⟨.polynomial 28, [84, 3, 66], ⟨29, true, (14609/50000)⟩⟩, ⟨.polynomial 34, [82, 3, 61], ⟨45, true, (7309/25000)⟩⟩, ⟨.polynomial 29, [71, 70, 6], ⟨127, true, (290061/1000000)⟩⟩, ⟨.polynomial 12, [72, 69, 9], ⟨129, true, (320777/1000000)⟩⟩, ⟨.polynomial 30, [61, 34, 8], ⟨146, true, (74679/250000)⟩⟩, ⟨.polynomial 13, [24, 52], ⟨15, true, (20741/200000)⟩⟩]
def state11 : List Endpoint := [⟨15, true, (20741/200000)⟩, ⟨146, true, (74679/250000)⟩, ⟨129, true, (320777/1000000)⟩, ⟨127, true, (290061/1000000)⟩, ⟨45, true, (7309/25000)⟩, ⟨29, true, (14609/50000)⟩, ⟨24, true, (184573/500000)⟩, ⟨157, true, (123453/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 31, [21, 30], ⟨145, true, (64257/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [59, 18, 12, 91, 27, 80, 71], ⟨368, true, (19389/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [46, 76, 85, 92, 86, 4, 36], ⟨169, true, (6777/50000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 76, 85, 93, 90, 18, 65], ⟨467, true, (4107/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [58, 2, 86, 92, 4, 72, 64], ⟨156, true, (166699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [57, 71, 81, 20, 10, 29, 91], ⟨79, true, (152779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [58, 72, 82, 21, 8, 20, 65], ⟨179, true, (32031/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [59, 73, 83, 22, 79, 26, 39], ⟨679, true, (124677/1000000)⟩⟩]
def state12 : List Endpoint := [⟨679, true, (124677/1000000)⟩, ⟨179, true, (32031/250000)⟩, ⟨79, true, (152779/1000000)⟩, ⟨156, true, (166699/1000000)⟩, ⟨467, true, (4107/40000)⟩, ⟨169, true, (6777/50000)⟩, ⟨368, true, (19389/125000)⟩, ⟨145, true, (64257/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [59, 9, 83, 25, 21, 72, 67], ⟨569, true, (1566/15625)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [60, 72, 12, 24, 67, 66], ⟨27, false, (572031/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 73, 13, 25, 23, 74, 69], ⟨579, true, (95249/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [58, 8, 83, 86, 29, 82, 80], ⟨346, true, (4251/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [59, 9, 84, 87, 63, 26], ⟨146, false, (22917/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [60, 10, 85, 88, 89, 20, 2], ⟨567, true, (98283/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [57, 6, 75, 10, 39, 99, 98], ⟨17, true, (4187/31250)⟩⟩, ⟨.polynomial 14, [42, 62], ⟨249, true, (194311/500000)⟩⟩]
def state13 : List Endpoint := [⟨249, true, (194311/500000)⟩, ⟨17, true, (4187/31250)⟩, ⟨567, true, (98283/1000000)⟩, ⟨146, false, (22917/40000)⟩, ⟨346, true, (4251/25000)⟩, ⟨579, true, (95249/1000000)⟩, ⟨27, false, (572031/1000000)⟩, ⟨569, true, (1566/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨249, true, (194311/500000)⟩, ⟨17, true, (4187/31250)⟩, ⟨567, true, (98283/1000000)⟩, ⟨146, false, (22917/40000)⟩, ⟨346, true, (4251/25000)⟩, ⟨579, true, (95249/1000000)⟩, ⟨27, false, (572031/1000000)⟩, ⟨569, true, (1566/15625)⟩, ⟨679, true, (124677/1000000)⟩, ⟨179, true, (32031/250000)⟩, ⟨79, true, (152779/1000000)⟩, ⟨156, true, (166699/1000000)⟩, ⟨467, true, (4107/40000)⟩, ⟨169, true, (6777/50000)⟩, ⟨368, true, (19389/125000)⟩, ⟨145, true, (64257/500000)⟩, ⟨45, true, (7309/25000)⟩, ⟨29, true, (14609/50000)⟩, ⟨24, true, (184573/500000)⟩, ⟨167, true, (104061/1000000)⟩, ⟨46, true, (10039/100000)⟩, ⟨469, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22, 26, 27, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 15, [50, 12], ⟨124, true, (28101/40000)⟩⟩, ⟨.polynomial 35, [65, 21, 5], ⟨34, true, (36343/100000)⟩⟩, ⟨.polynomial 16, [66, 60, 16], ⟨38, true, (42639/125000)⟩⟩, ⟨.polynomial 17, [66, 4, 43], ⟨14, true, (19999/62500)⟩⟩, ⟨.polynomial 18, [67, 14, 42], ⟨49, true, (338779/1000000)⟩⟩, ⟨.polynomial 19, [58, 56, 16], ⟨125, true, (352699/1000000)⟩⟩, ⟨.polynomial 20, [57, 55, 19], ⟨129, true, (16077/50000)⟩⟩, ⟨.polynomial 21, [50, 19, 9], ⟨456, true, (146979/500000)⟩⟩]
def state14 : List Endpoint := [⟨456, true, (146979/500000)⟩, ⟨129, true, (16077/50000)⟩, ⟨125, true, (352699/1000000)⟩, ⟨49, true, (338779/1000000)⟩, ⟨14, true, (19999/62500)⟩, ⟨38, true, (42639/125000)⟩, ⟨34, true, (36343/100000)⟩, ⟨124, true, (28101/40000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 22, [48, 20, 27], ⟨146, true, (37467/125000)⟩⟩, ⟨.polynomial 23, [21, 47, 17], ⟨469, true, (10011/31250)⟩⟩, ⟨.polynomial 32, [67, 64, 65, 9, 35], ⟨234, true, (21751/200000)⟩⟩, ⟨.polynomial 0, [10, 60, 11, 62, 35], ⟨246, true, (88151/500000)⟩⟩, ⟨.polynomial 36, [10, 54, 28, 59, 35], ⟨48, true, (105959/1000000)⟩⟩, ⟨.polynomial 2, [12, 55, 67, 28, 42], ⟨148, true, (112009/1000000)⟩⟩, ⟨.polynomial 24, [13, 26, 2, 54, 17], ⟨247, true, (154519/1000000)⟩⟩, ⟨.polynomial 3, [14, 51, 8, 30, 41], ⟨149, true, (63537/500000)⟩⟩]
def state15 : List Endpoint := [⟨149, true, (63537/500000)⟩, ⟨247, true, (154519/1000000)⟩, ⟨148, true, (112009/1000000)⟩, ⟨48, true, (105959/1000000)⟩, ⟨246, true, (88151/500000)⟩, ⟨234, true, (21751/200000)⟩, ⟨469, true, (10011/31250)⟩, ⟨146, true, (37467/125000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 25, [16, 52, 9, 57, 38], ⟨259, true, (14343/125000)⟩⟩, ⟨.polynomial 4, [68, 12, 66, 13, 10, 37, 52], ⟨169, true, (135571/1000000)⟩⟩, ⟨.polynomial 5, [17, 76, 4, 84, 72, 79, 43], ⟨46, true, (100557/1000000)⟩⟩, ⟨.polynomial 26, [10, 71, 31, 13, 59, 72, 48], ⟨167, true, (105417/1000000)⟩⟩, ⟨.polynomial 27, [1, 13, 10, 87, 15, 71, 48], ⟨69, true, (4273/40000)⟩⟩, ⟨.polynomial 37, [68, 87, 8, 77, 18, 9, 53], ⟨268, true, (1464/15625)⟩⟩, ⟨.polynomial 33, [40, 27, 17, 74, 39, 65, 49], ⟨57, true, (53531/500000)⟩⟩, ⟨.polynomial 8, [22, 28, 7, 75, 16, 66, 50], ⟨157, true, (123943/1000000)⟩⟩]
def state16 : List Endpoint := [⟨157, true, (123943/1000000)⟩, ⟨57, true, (53531/500000)⟩, ⟨268, true, (1464/15625)⟩, ⟨69, true, (4273/40000)⟩, ⟨167, true, (105417/1000000)⟩, ⟨46, true, (100557/1000000)⟩, ⟨169, true, (135571/1000000)⟩, ⟨259, true, (14343/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [90, 5, 12], ⟨24, true, (369859/1000000)⟩⟩, ⟨.polynomial 28, [91, 4, 74], ⟨29, true, (11713/40000)⟩⟩, ⟨.polynomial 34, [89, 3, 69], ⟨45, true, (146531/500000)⟩⟩, ⟨.polynomial 29, [78, 77, 7], ⟨127, true, (291417/1000000)⟩⟩, ⟨.polynomial 12, [79, 77, 10], ⟨129, true, (321571/1000000)⟩⟩, ⟨.polynomial 30, [69, 41, 9], ⟨146, true, (75273/250000)⟩⟩, ⟨.polynomial 13, [26, 60], ⟨15, true, (104159/1000000)⟩⟩, ⟨.polynomial 31, [23, 34], ⟨145, true, (8083/62500)⟩⟩]
def state17 : List Endpoint := [⟨145, true, (8083/62500)⟩, ⟨15, true, (104159/1000000)⟩, ⟨146, true, (75273/250000)⟩, ⟨129, true, (321571/1000000)⟩, ⟨127, true, (291417/1000000)⟩, ⟨45, true, (146531/500000)⟩, ⟨29, true, (11713/40000)⟩, ⟨24, true, (369859/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 20, 13, 98, 29, 87, 79], ⟨368, true, (31279/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [39, 83, 92, 99, 93, 4, 42], ⟨169, true, (135871/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 12, 92, 100, 97, 19, 73], ⟨467, true, (102939/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [66, 2, 93, 99, 4, 80, 72], ⟨156, true, (83503/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [65, 79, 88, 21, 10, 31, 98], ⟨79, true, (153059/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [66, 80, 89, 22, 8, 21, 73], ⟨179, true, (128399/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [67, 81, 90, 23, 87, 28, 45], ⟨679, true, (6263/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [67, 9, 90, 27, 22, 80, 75], ⟨569, true, (100469/1000000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (100469/1000000)⟩, ⟨679, true, (6263/50000)⟩, ⟨179, true, (128399/1000000)⟩, ⟨79, true, (153059/1000000)⟩, ⟨156, true, (83503/500000)⟩, ⟨467, true, (102939/1000000)⟩, ⟨169, true, (135871/1000000)⟩, ⟨368, true, (31279/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨569, true, (100469/1000000)⟩, ⟨679, true, (6263/50000)⟩, ⟨179, true, (128399/1000000)⟩, ⟨79, true, (153059/1000000)⟩, ⟨156, true, (83503/500000)⟩, ⟨467, true, (102939/1000000)⟩, ⟨169, true, (135871/1000000)⟩, ⟨368, true, (31279/200000)⟩, ⟨145, true, (8083/62500)⟩, ⟨127, true, (291417/1000000)⟩, ⟨45, true, (146531/500000)⟩, ⟨29, true, (11713/40000)⟩, ⟨24, true, (369859/1000000)⟩, ⟨157, true, (123943/1000000)⟩, ⟨167, true, (105417/1000000)⟩, ⟨46, true, (100557/1000000)⟩, ⟨259, true, (14343/125000)⟩, ⟨149, true, (63537/500000)⟩, ⟨247, true, (154519/1000000)⟩, ⟨234, true, (21751/200000)⟩, ⟨14, true, (19999/62500)⟩, ⟨124, true, (28101/40000)⟩, ⟨469, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 20, 21, 23, 24, 25, 29, 36, 39, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [29, 41, 9, 18, 36, 35], ⟨27, false, (571553/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [30, 42, 10, 19, 17, 43, 38], ⟨579, true, (95307/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [27, 8, 52, 54, 21, 51, 49], ⟨346, true, (170117/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [28, 9, 53, 55, 32, 20], ⟨146, false, (286361/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [29, 10, 54, 56, 57, 17, 2], ⟨567, true, (24593/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [27, 6, 44, 10, 25, 67, 66], ⟨17, true, (13443/100000)⟩⟩, ⟨.polynomial 14, [27, 31], ⟨249, true, (389187/1000000)⟩⟩, ⟨.polynomial 15, [58, 12], ⟨124, true, (702789/1000000)⟩⟩]
def state19 : List Endpoint := [⟨124, true, (702789/1000000)⟩, ⟨249, true, (389187/1000000)⟩, ⟨17, true, (13443/100000)⟩, ⟨567, true, (24593/250000)⟩, ⟨146, false, (286361/500000)⟩, ⟨346, true, (170117/1000000)⟩, ⟨579, true, (95307/1000000)⟩, ⟨27, false, (571553/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 35, [73, 23, 5], ⟨34, true, (181837/500000)⟩⟩, ⟨.polynomial 16, [74, 68, 16], ⟨38, true, (68479/200000)⟩⟩, ⟨.polynomial 17, [74, 4, 51], ⟨14, true, (32043/100000)⟩⟩, ⟨.polynomial 18, [75, 14, 50], ⟨49, true, (339059/1000000)⟩⟩, ⟨.polynomial 19, [66, 64, 16], ⟨125, true, (176503/500000)⟩⟩, ⟨.polynomial 20, [65, 63, 19], ⟨129, true, (321871/1000000)⟩⟩, ⟨.polynomial 21, [58, 19, 9], ⟨456, true, (294311/1000000)⟩⟩, ⟨.polynomial 22, [56, 20, 29], ⟨146, true, (75339/250000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (75339/250000)⟩, ⟨456, true, (294311/1000000)⟩, ⟨129, true, (321871/1000000)⟩, ⟨125, true, (176503/500000)⟩, ⟨49, true, (339059/1000000)⟩, ⟨14, true, (32043/100000)⟩, ⟨38, true, (68479/200000)⟩, ⟨34, true, (181837/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 23, [21, 55, 17], ⟨469, true, (321199/1000000)⟩⟩, ⟨.polynomial 32, [75, 72, 73, 9, 43], ⟨234, true, (6799/62500)⟩⟩, ⟨.polynomial 0, [10, 68, 11, 70, 43], ⟨246, true, (44109/250000)⟩⟩, ⟨.polynomial 36, [10, 62, 29, 67, 43], ⟨48, true, (1658/15625)⟩⟩, ⟨.polynomial 2, [12, 63, 75, 28, 50], ⟨148, true, (56077/500000)⟩⟩, ⟨.polynomial 24, [13, 26, 2, 62, 17], ⟨247, true, (77483/500000)⟩⟩, ⟨.polynomial 3, [14, 59, 8, 30, 49], ⟨149, true, (63733/500000)⟩⟩, ⟨.polynomial 25, [16, 60, 9, 65, 46], ⟨259, true, (114889/1000000)⟩⟩]
def state21 : List Endpoint := [⟨259, true, (114889/1000000)⟩, ⟨149, true, (63733/500000)⟩, ⟨247, true, (77483/500000)⟩, ⟨148, true, (56077/500000)⟩, ⟨48, true, (1658/15625)⟩, ⟨246, true, (44109/250000)⟩, ⟨234, true, (6799/62500)⟩, ⟨469, true, (321199/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 5, [16, 83, 3, 91, 79, 86, 50], ⟨46, true, (50301/500000)⟩⟩, ⟨.polynomial 26, [9, 78, 30, 12, 66, 79, 55], ⟨167, true, (13227/125000)⟩⟩, ⟨.polynomial 27, [1, 12, 9, 94, 14, 78, 55], ⟨69, true, (106999/1000000)⟩⟩, ⟨.polynomial 37, [75, 94, 7, 84, 17, 8, 60], ⟨268, true, (94037/1000000)⟩⟩, ⟨.polynomial 33, [40, 26, 16, 81, 39, 72, 56], ⟨57, true, (53631/500000)⟩⟩, ⟨.polynomial 8, [21, 27, 6, 82, 15, 73, 57], ⟨157, true, (24819/200000)⟩⟩, ⟨.polynomial 9, [97, 5, 11], ⟨24, true, (185019/500000)⟩⟩, ⟨.polynomial 28, [98, 4, 81], ⟨29, true, (292999/1000000)⟩⟩]
def state22 : List Endpoint := [⟨29, true, (292999/1000000)⟩, ⟨24, true, (185019/500000)⟩, ⟨157, true, (24819/200000)⟩, ⟨57, true, (53631/500000)⟩, ⟨268, true, (94037/1000000)⟩, ⟨69, true, (106999/1000000)⟩, ⟨167, true, (13227/125000)⟩, ⟨46, true, (50301/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 34, [96, 3, 76], ⟨45, true, (146631/500000)⟩⟩, ⟨.polynomial 29, [85, 84, 7], ⟨127, true, (36477/125000)⟩⟩, ⟨.polynomial 30, [75, 39, 8], ⟨146, true, (60351/200000)⟩⟩, ⟨.polynomial 13, [24, 66], ⟨15, true, (6519/62500)⟩⟩, ⟨.polynomial 31, [21, 32], ⟨145, true, (64771/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [73, 18, 12, 104, 27, 93, 85], ⟨368, true, (156771/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [37, 89, 98, 105, 99, 24, 40], ⟨169, true, (17/125)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [73, 11, 98, 106, 103, 17, 79], ⟨467, true, (25753/250000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (25753/250000)⟩, ⟨169, true, (17/125)⟩, ⟨368, true, (156771/1000000)⟩, ⟨145, true, (64771/500000)⟩, ⟨15, true, (6519/62500)⟩, ⟨146, true, (60351/200000)⟩, ⟨127, true, (36477/125000)⟩, ⟨45, true, (146631/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨467, true, (25753/250000)⟩, ⟨169, true, (17/125)⟩, ⟨368, true, (156771/1000000)⟩, ⟨145, true, (64771/500000)⟩, ⟨15, true, (6519/62500)⟩, ⟨146, true, (60351/200000)⟩, ⟨127, true, (36477/125000)⟩, ⟨45, true, (146631/500000)⟩, ⟨29, true, (292999/1000000)⟩, ⟨24, true, (185019/500000)⟩, ⟨157, true, (24819/200000)⟩, ⟨167, true, (13227/125000)⟩, ⟨46, true, (50301/500000)⟩, ⟨259, true, (114889/1000000)⟩, ⟨149, true, (63733/500000)⟩, ⟨247, true, (77483/500000)⟩, ⟨246, true, (44109/250000)⟩, ⟨234, true, (6799/62500)⟩, ⟨469, true, (321199/1000000)⟩, ⟨129, true, (321871/1000000)⟩, ⟨49, true, (339059/1000000)⟩, ⟨14, true, (32043/100000)⟩, ⟨124, true, (702789/1000000)⟩, ⟨569, true, (100469/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 21, 22, 23, 26, 28, 29, 32, 40, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [34, 2, 61, 67, 4, 48, 40], ⟨156, true, (2611/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [33, 47, 56, 16, 9, 21, 66], ⟨79, true, (957/6250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [34, 48, 57, 17, 21, 16, 41], ⟨179, true, (128493/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [35, 49, 58, 18, 55, 21, 26], ⟨679, true, (62717/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [35, 9, 58, 20, 17, 48, 43], ⟨569, true, (20107/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [36, 48, 11, 20, 43, 42], ⟨27, false, (285711/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [37, 49, 12, 21, 19, 50, 45], ⟨579, true, (47661/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [34, 8, 59, 61, 24, 58, 56], ⟨346, true, (21267/125000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (21267/125000)⟩, ⟨579, true, (47661/500000)⟩, ⟨27, false, (285711/500000)⟩, ⟨569, true, (20107/200000)⟩, ⟨679, true, (62717/500000)⟩, ⟨179, true, (128493/1000000)⟩, ⟨79, true, (957/6250)⟩, ⟨156, true, (2611/15625)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [35, 9, 60, 62, 39, 22], ⟨146, false, (572659/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [36, 10, 61, 63, 64, 19, 2], ⟨567, true, (98399/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [34, 6, 51, 10, 31, 74, 73], ⟨17, true, (134569/1000000)⟩⟩, ⟨.polynomial 14, [33, 38], ⟨249, true, (389333/1000000)⟩⟩, ⟨.polynomial 15, [65, 12], ⟨124, true, (351431/500000)⟩⟩, ⟨.polynomial 35, [80, 25, 5], ⟨34, true, (181869/500000)⟩⟩, ⟨.polynomial 16, [81, 75, 16], ⟨38, true, (342771/1000000)⟩⟩, ⟨.polynomial 17, [81, 4, 58], ⟨14, true, (320569/1000000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (320569/1000000)⟩, ⟨38, true, (342771/1000000)⟩, ⟨34, true, (181869/500000)⟩, ⟨124, true, (351431/500000)⟩, ⟨249, true, (389333/1000000)⟩, ⟨17, true, (134569/1000000)⟩, ⟨567, true, (98399/1000000)⟩, ⟨146, false, (572659/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 18, [82, 14, 57], ⟨49, true, (4239/12500)⟩⟩, ⟨.polynomial 19, [73, 71, 16], ⟨125, true, (22069/62500)⟩⟩, ⟨.polynomial 20, [72, 70, 19], ⟨129, true, (161/500)⟩⟩, ⟨.polynomial 21, [65, 19, 9], ⟨456, true, (294411/1000000)⟩⟩, ⟨.polynomial 22, [63, 20, 31], ⟨146, true, (75457/250000)⟩⟩, ⟨.polynomial 23, [21, 62, 17], ⟨469, true, (160723/500000)⟩⟩, ⟨.polynomial 32, [82, 79, 80, 9, 50], ⟨234, true, (13599/125000)⟩⟩, ⟨.polynomial 0, [10, 75, 11, 77, 50], ⟨246, true, (22059/125000)⟩⟩]
def state26 : List Endpoint := [⟨246, true, (22059/125000)⟩, ⟨234, true, (13599/125000)⟩, ⟨469, true, (160723/500000)⟩, ⟨146, true, (75457/250000)⟩, ⟨456, true, (294411/1000000)⟩, ⟨129, true, (161/500)⟩, ⟨125, true, (22069/62500)⟩, ⟨49, true, (4239/12500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 36, [10, 69, 31, 74, 50], ⟨48, true, (21231/200000)⟩⟩, ⟨.polynomial 2, [12, 70, 82, 28, 57], ⟨148, true, (112193/1000000)⟩⟩, ⟨.polynomial 24, [13, 26, 2, 69, 17], ⟨247, true, (38773/250000)⟩⟩, ⟨.polynomial 3, [14, 66, 8, 30, 56], ⟨149, true, (15947/125000)⟩⟩, ⟨.polynomial 25, [16, 67, 9, 72, 53], ⟨259, true, (57467/500000)⟩⟩, ⟨.polynomial 5, [16, 90, 3, 98, 86, 93, 57], ⟨46, true, (50307/500000)⟩⟩, ⟨.polynomial 26, [9, 85, 30, 12, 73, 86, 62], ⟨167, true, (105931/1000000)⟩⟩, ⟨.polynomial 27, [1, 12, 9, 101, 14, 85, 62], ⟨69, true, (107051/1000000)⟩⟩]
def state27 : List Endpoint := [⟨69, true, (107051/1000000)⟩, ⟨167, true, (105931/1000000)⟩, ⟨46, true, (50307/500000)⟩, ⟨259, true, (57467/500000)⟩, ⟨149, true, (15947/125000)⟩, ⟨247, true, (38773/250000)⟩, ⟨148, true, (112193/1000000)⟩, ⟨48, true, (21231/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨69, true, (107051/1000000)⟩, ⟨167, true, (105931/1000000)⟩, ⟨46, true, (50307/500000)⟩, ⟨259, true, (57467/500000)⟩, ⟨149, true, (15947/125000)⟩, ⟨247, true, (38773/250000)⟩, ⟨48, true, (21231/200000)⟩, ⟨246, true, (22059/125000)⟩, ⟨234, true, (13599/125000)⟩, ⟨469, true, (160723/500000)⟩, ⟨456, true, (294411/1000000)⟩, ⟨129, true, (161/500)⟩, ⟨49, true, (4239/12500)⟩, ⟨14, true, (320569/1000000)⟩, ⟨38, true, (342771/1000000)⟩, ⟨124, true, (351431/500000)⟩, ⟨146, false, (572659/1000000)⟩, ⟨579, true, (47661/500000)⟩, ⟨27, false, (285711/500000)⟩, ⟨569, true, (20107/200000)⟩, ⟨179, true, (128493/1000000)⟩, ⟨467, true, (25753/250000)⟩, ⟨29, true, (292999/1000000)⟩, ⟨24, true, (185019/500000)⟩, ⟨469, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 19, 23, 25, 26, 27, 29, 32, 40, 41, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 37, [50, 69, 6, 59, 14, 7, 35], ⟨268, true, (18827/200000)⟩⟩, ⟨.polynomial 33, [24, 18, 13, 56, 23, 47, 31], ⟨57, true, (107313/1000000)⟩⟩, ⟨.polynomial 8, [17, 19, 6, 57, 13, 48, 32], ⟨157, true, (6207/50000)⟩⟩, ⟨.polynomial 9, [72, 5, 10], ⟨24, true, (185043/500000)⟩⟩, ⟨.polynomial 28, [73, 4, 56], ⟨29, true, (293051/1000000)⟩⟩, ⟨.polynomial 34, [71, 3, 51], ⟨45, true, (293313/1000000)⟩⟩, ⟨.polynomial 29, [60, 59, 7], ⟨127, true, (291931/1000000)⟩⟩, ⟨.polynomial 30, [50, 28, 8], ⟨146, true, (301943/1000000)⟩⟩]
def state28 : List Endpoint := [⟨146, true, (301943/1000000)⟩, ⟨127, true, (291931/1000000)⟩, ⟨45, true, (293313/1000000)⟩, ⟨29, true, (293051/1000000)⟩, ⟨24, true, (185043/500000)⟩, ⟨157, true, (6207/50000)⟩, ⟨57, true, (107313/1000000)⟩, ⟨268, true, (18827/200000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 13, [21, 41], ⟨15, true, (104349/1000000)⟩⟩, ⟨.polynomial 31, [19, 25], ⟨145, true, (32401/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 17, 12, 79, 24, 68, 60], ⟨368, true, (1961/12500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [29, 64, 73, 80, 74, 22, 31], ⟨169, true, (68023/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 11, 73, 81, 78, 17, 54], ⟨467, true, (12879/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [47, 2, 74, 80, 4, 61, 53], ⟨156, true, (83567/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [46, 60, 69, 19, 9, 26, 79], ⟨79, true, (9571/62500)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [47, 61, 70, 20, 26, 19, 54], ⟨179, true, (5141/40000)⟩⟩]
def state29 : List Endpoint := [⟨179, true, (5141/40000)⟩, ⟨79, true, (9571/62500)⟩, ⟨156, true, (83567/500000)⟩, ⟨467, true, (12879/125000)⟩, ⟨169, true, (68023/500000)⟩, ⟨368, true, (1961/12500)⟩, ⟨145, true, (32401/250000)⟩, ⟨15, true, (104349/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [48, 62, 71, 21, 68, 25, 35], ⟨679, true, (31371/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [48, 9, 71, 24, 20, 61, 56], ⟨569, true, (25139/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [49, 61, 11, 23, 56, 55], ⟨27, false, (114277/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [50, 62, 12, 24, 22, 63, 58], ⟨579, true, (95327/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [47, 8, 72, 74, 28, 71, 69], ⟨346, true, (85071/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [48, 9, 73, 75, 52, 25], ⟨146, false, (572641/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [49, 10, 74, 76, 77, 19, 2], ⟨567, true, (98407/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [47, 6, 64, 10, 36, 87, 86], ⟨17, true, (134611/1000000)⟩⟩]
def state30 : List Endpoint := [⟨17, true, (134611/1000000)⟩, ⟨567, true, (98407/1000000)⟩, ⟨146, false, (572641/1000000)⟩, ⟨346, true, (85071/500000)⟩, ⟨579, true, (95327/1000000)⟩, ⟨27, false, (114277/200000)⟩, ⟨569, true, (25139/250000)⟩, ⟨679, true, (31371/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 14, [39, 51], ⟨249, true, (194687/500000)⟩⟩, ⟨.polynomial 15, [78, 12], ⟨124, true, (351441/500000)⟩⟩, ⟨.polynomial 35, [93, 28, 5], ⟨34, true, (90939/250000)⟩⟩, ⟨.polynomial 16, [94, 88, 16], ⟨38, true, (2143/6250)⟩⟩, ⟨.polynomial 17, [94, 4, 71], ⟨14, true, (320611/1000000)⟩⟩, ⟨.polynomial 18, [95, 14, 70], ⟨49, true, (5299/15625)⟩⟩, ⟨.polynomial 19, [86, 84, 16], ⟨125, true, (176567/500000)⟩⟩, ⟨.polynomial 20, [85, 83, 19], ⟨129, true, (161023/500000)⟩⟩]
def state31 : List Endpoint := [⟨129, true, (161023/500000)⟩, ⟨125, true, (176567/500000)⟩, ⟨49, true, (5299/15625)⟩, ⟨14, true, (320611/1000000)⟩, ⟨38, true, (2143/6250)⟩, ⟨34, true, (90939/250000)⟩, ⟨124, true, (351441/500000)⟩, ⟨249, true, (194687/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨129, true, (161023/500000)⟩, ⟨125, true, (176567/500000)⟩, ⟨49, true, (5299/15625)⟩, ⟨14, true, (320611/1000000)⟩, ⟨38, true, (2143/6250)⟩, ⟨34, true, (90939/250000)⟩, ⟨124, true, (351441/500000)⟩, ⟨249, true, (194687/500000)⟩, ⟨567, true, (98407/1000000)⟩, ⟨146, false, (572641/1000000)⟩, ⟨579, true, (95327/1000000)⟩, ⟨27, false, (114277/200000)⟩, ⟨569, true, (25139/250000)⟩, ⟨679, true, (31371/250000)⟩, ⟨179, true, (5141/40000)⟩, ⟨467, true, (12879/125000)⟩, ⟨145, true, (32401/250000)⟩, ⟨45, true, (293313/1000000)⟩, ⟨29, true, (293051/1000000)⟩, ⟨24, true, (185043/500000)⟩, ⟨167, true, (105931/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (105001787101/607420000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 16, 19, 22, 26, 27, 28, 33, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 21, [43, 15, 8], ⟨456, true, (294439/1000000)⟩⟩, ⟨.polynomial 22, [41, 16, 21], ⟨146, true, (301963/1000000)⟩⟩, ⟨.polynomial 23, [17, 40, 15], ⟨469, true, (80379/250000)⟩⟩, ⟨.polynomial 32, [60, 57, 58, 9, 28], ⟨234, true, (21759/200000)⟩⟩, ⟨.polynomial 0, [10, 53, 11, 55, 28], ⟨246, true, (176481/1000000)⟩⟩, ⟨.polynomial 36, [10, 47, 22, 52, 28], ⟨48, true, (53083/500000)⟩⟩, ⟨.polynomial 2, [12, 48, 60, 22, 35], ⟨148, true, (28051/250000)⟩⟩, ⟨.polynomial 24, [13, 22, 2, 47, 16], ⟨247, true, (77563/500000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (77563/500000)⟩, ⟨148, true, (28051/250000)⟩, ⟨48, true, (53083/500000)⟩, ⟨246, true, (176481/1000000)⟩, ⟨234, true, (21759/200000)⟩, ⟨469, true, (80379/250000)⟩, ⟨146, true, (301963/1000000)⟩, ⟨456, true, (294439/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 3, [14, 44, 8, 24, 34], ⟨149, true, (127609/1000000)⟩⟩, ⟨.polynomial 25, [16, 45, 9, 50, 31], ⟨259, true, (28737/250000)⟩⟩, ⟨.polynomial 5, [16, 68, 3, 76, 64, 71, 35], ⟨46, true, (50309/500000)⟩⟩, ⟨.polynomial 26, [9, 63, 26, 12, 51, 64, 40], ⟨167, true, (26491/250000)⟩⟩, ⟨.polynomial 27, [1, 12, 9, 79, 14, 63, 40], ⟨69, true, (107067/1000000)⟩⟩, ⟨.polynomial 37, [60, 79, 7, 69, 17, 8, 45], ⟨268, true, (94163/1000000)⟩⟩, ⟨.polynomial 33, [33, 24, 16, 66, 32, 57, 41], ⟨57, true, (1677/15625)⟩⟩, ⟨.polynomial 8, [21, 25, 6, 67, 15, 58, 42], ⟨157, true, (24831/200000)⟩⟩]
def state33 : List Endpoint := [⟨157, true, (24831/200000)⟩, ⟨57, true, (1677/15625)⟩, ⟨268, true, (94163/1000000)⟩, ⟨69, true, (107067/1000000)⟩, ⟨167, true, (26491/250000)⟩, ⟨46, true, (50309/500000)⟩, ⟨259, true, (28737/250000)⟩, ⟨149, true, (127609/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 9, [82, 5, 11], ⟨24, true, (370099/1000000)⟩⟩, ⟨.polynomial 28, [83, 4, 66], ⟨29, true, (293067/1000000)⟩⟩, ⟨.polynomial 34, [81, 3, 61], ⟨45, true, (18333/62500)⟩⟩, ⟨.polynomial 29, [70, 69, 7], ⟨127, true, (72991/250000)⟩⟩, ⟨.polynomial 30, [60, 35, 8], ⟨146, true, (75499/250000)⟩⟩, ⟨.polynomial 13, [24, 51], ⟨15, true, (104363/1000000)⟩⟩, ⟨.polynomial 31, [21, 31], ⟨145, true, (129621/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 18, 12, 89, 27, 78, 70], ⟨368, true, (156911/1000000)⟩⟩]
def state34 : List Endpoint := [⟨368, true, (156911/1000000)⟩, ⟨145, true, (129621/1000000)⟩, ⟨15, true, (104363/1000000)⟩, ⟨146, true, (75499/250000)⟩, ⟨127, true, (72991/250000)⟩, ⟨45, true, (18333/62500)⟩, ⟨29, true, (293067/1000000)⟩, ⟨24, true, (370099/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [35, 74, 83, 90, 84, 24, 38], ⟨169, true, (68031/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [58, 11, 83, 91, 88, 17, 64], ⟨467, true, (51519/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [57, 2, 84, 90, 4, 71, 63], ⟨156, true, (20893/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [56, 70, 79, 19, 9, 29, 89], ⟨79, true, (7657/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [57, 71, 80, 20, 28, 19, 64], ⟨179, true, (16067/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [58, 72, 81, 21, 78, 26, 41], ⟨679, true, (62749/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [58, 9, 81, 25, 20, 71, 66], ⟨569, true, (50281/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [59, 71, 11, 23, 66, 65], ⟨27, false, (4571/8000)⟩⟩]
def state35 : List Endpoint := [⟨27, false, (4571/8000)⟩, ⟨569, true, (50281/500000)⟩, ⟨679, true, (62749/500000)⟩, ⟨179, true, (16067/125000)⟩, ⟨79, true, (7657/50000)⟩, ⟨156, true, (20893/125000)⟩, ⟨467, true, (51519/500000)⟩, ⟨169, true, (68031/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 72, 12, 24, 22, 73, 68], ⟨579, true, (2979/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [57, 8, 82, 84, 29, 81, 79], ⟨346, true, (5317/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [58, 9, 83, 85, 62, 25], ⟨146, false, (143159/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [59, 10, 84, 86, 87, 19, 2], ⟨567, true, (9841/100000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [57, 6, 74, 10, 39, 97, 96], ⟨17, true, (4207/31250)⟩⟩, ⟨.polynomial 14, [43, 61], ⟨249, true, (77877/200000)⟩⟩, ⟨.polynomial 15, [88, 12], ⟨124, true, (87861/125000)⟩⟩, ⟨.polynomial 35, [103, 28, 5], ⟨34, true, (181881/500000)⟩⟩]
def state36 : List Endpoint := [⟨34, true, (181881/500000)⟩, ⟨124, true, (87861/125000)⟩, ⟨249, true, (77877/200000)⟩, ⟨17, true, (4207/31250)⟩, ⟨567, true, (9841/100000)⟩, ⟨146, false, (143159/250000)⟩, ⟨346, true, (5317/31250)⟩, ⟨579, true, (2979/31250)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨34, true, (181881/500000)⟩, ⟨124, true, (87861/125000)⟩, ⟨249, true, (77877/200000)⟩, ⟨17, true, (4207/31250)⟩, ⟨567, true, (9841/100000)⟩, ⟨146, false, (143159/250000)⟩, ⟨346, true, (5317/31250)⟩, ⟨579, true, (2979/31250)⟩, ⟨27, false, (4571/8000)⟩, ⟨569, true, (50281/500000)⟩, ⟨679, true, (62749/500000)⟩, ⟨179, true, (16067/125000)⟩, ⟨79, true, (7657/50000)⟩, ⟨156, true, (20893/125000)⟩, ⟨467, true, (51519/500000)⟩, ⟨169, true, (68031/500000)⟩, ⟨368, true, (156911/1000000)⟩, ⟨145, true, (129621/1000000)⟩, ⟨45, true, (18333/62500)⟩, ⟨29, true, (293067/1000000)⟩, ⟨24, true, (370099/1000000)⟩, ⟨167, true, (26491/250000)⟩, ⟨234, true, (21759/200000)⟩, ⟨469, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23, 28, 36, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 16, [63, 58, 16], ⟨38, true, (342911/1000000)⟩⟩, ⟨.polynomial 17, [63, 4, 43], ⟨14, true, (20039/62500)⟩⟩, ⟨.polynomial 18, [64, 14, 42], ⟨49, true, (16957/50000)⟩⟩, ⟨.polynomial 19, [56, 54, 16], ⟨125, true, (44143/125000)⟩⟩, ⟨.polynomial 20, [55, 53, 19], ⟨129, true, (161031/500000)⟩⟩, ⟨.polynomial 22, [47, 19, 26], ⟨146, true, (151001/500000)⟩⟩, ⟨.polynomial 23, [20, 46, 16], ⟨469, true, (5024/15625)⟩⟩, ⟨.polynomial 0, [8, 56, 9, 58, 33], ⟨246, true, (44121/250000)⟩⟩]
def state37 : List Endpoint := [⟨246, true, (44121/250000)⟩, ⟨469, true, (5024/15625)⟩, ⟨146, true, (151001/500000)⟩, ⟨129, true, (161031/500000)⟩, ⟨125, true, (44143/125000)⟩, ⟨49, true, (16957/50000)⟩, ⟨14, true, (20039/62500)⟩, ⟨38, true, (342911/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 36, [8, 52, 26, 56, 33], ⟨48, true, (106169/1000000)⟩⟩, ⟨.polynomial 2, [10, 53, 63, 26, 40], ⟨148, true, (112207/1000000)⟩⟩, ⟨.polynomial 24, [11, 24, 2, 52, 15], ⟨247, true, (155137/1000000)⟩⟩, ⟨.polynomial 3, [12, 49, 6, 28, 39], ⟨149, true, (127619/1000000)⟩⟩, ⟨.polynomial 25, [14, 50, 7, 55, 36], ⟨259, true, (14369/125000)⟩⟩, ⟨.polynomial 5, [14, 71, 3, 78, 67, 74, 40], ⟨46, true, (100619/1000000)⟩⟩, ⟨.polynomial 26, [8, 66, 28, 10, 56, 67, 45], ⟨167, true, (52987/500000)⟩⟩, ⟨.polynomial 37, [63, 80, 6, 71, 14, 7, 49], ⟨268, true, (94171/1000000)⟩⟩]
def state38 : List Endpoint := [⟨268, true, (94171/1000000)⟩, ⟨167, true, (52987/500000)⟩, ⟨46, true, (100619/1000000)⟩, ⟨259, true, (14369/125000)⟩, ⟨149, true, (127619/1000000)⟩, ⟨247, true, (155137/1000000)⟩, ⟨148, true, (112207/1000000)⟩, ⟨48, true, (106169/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 33, [36, 23, 13, 68, 35, 61, 45], ⟨57, true, (26833/250000)⟩⟩, ⟨.polynomial 38, [80, 3, 23], ⟨34, true, (363763/1000000)⟩⟩, ⟨.polynomial 34, [80, 1, 63], ⟨45, true, (73333/250000)⟩⟩, ⟨.polynomial 29, [70, 69, 4], ⟨127, true, (145987/500000)⟩⟩, ⟨.polynomial 30, [62, 34, 5], ⟨146, true, (75503/250000)⟩⟩, ⟨.polynomial 13, [19, 53], ⟨15, true, (104367/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [59, 14, 8, 87, 21, 77, 70], ⟨368, true, (3923/25000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [31, 73, 82, 88, 83, 18, 34], ⟨169, true, (136067/1000000)⟩⟩]
def state39 : List Endpoint := [⟨169, true, (136067/1000000)⟩, ⟨368, true, (3923/25000)⟩, ⟨15, true, (104367/1000000)⟩, ⟨146, true, (75503/250000)⟩, ⟨127, true, (145987/500000)⟩, ⟨45, true, (73333/250000)⟩, ⟨34, true, (363763/1000000)⟩, ⟨57, true, (26833/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 8, 82, 89, 86, 13, 65], ⟨467, true, (103039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [58, 2, 83, 88, 3, 72, 64], ⟨156, true, (167147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [57, 71, 78, 15, 21, 14, 64], ⟨179, true, (128539/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [58, 72, 79, 16, 76, 20, 36], ⟨679, true, (62751/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [58, 7, 79, 20, 15, 71, 66], ⟨569, true, (100563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [59, 71, 9, 18, 66, 65], ⟨27, false, (142843/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [56, 6, 79, 81, 60, 18], ⟨146, false, (286317/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 16, 6, 73, 32, 23], ⟨247, true, (155139/1000000)⟩⟩]
def state40 : List Endpoint := [⟨247, true, (155139/1000000)⟩, ⟨146, false, (286317/500000)⟩, ⟨27, false, (142843/250000)⟩, ⟨569, true, (100563/1000000)⟩, ⟨679, true, (62751/500000)⟩, ⟨179, true, (128539/1000000)⟩, ⟨156, true, (167147/1000000)⟩, ⟨467, true, (103039/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨247, true, (155139/1000000)⟩, ⟨146, false, (286317/500000)⟩, ⟨27, false, (142843/250000)⟩, ⟨569, true, (100563/1000000)⟩, ⟨679, true, (62751/500000)⟩, ⟨179, true, (128539/1000000)⟩, ⟨156, true, (167147/1000000)⟩, ⟨467, true, (103039/1000000)⟩, ⟨169, true, (136067/1000000)⟩, ⟨368, true, (3923/25000)⟩, ⟨45, true, (73333/250000)⟩, ⟨34, true, (363763/1000000)⟩, ⟨167, true, (52987/500000)⟩, ⟨46, true, (100619/1000000)⟩, ⟨14, true, (20039/62500)⟩, ⟨124, true, (87861/125000)⟩, ⟨567, true, (9841/100000)⟩, ⟨234, true, (21759/200000)⟩, ⟨469, false, (343127/500000)⟩, ⟨149, false, (31657/55000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 17, 18, 30, 33, 36, 54, 55, 56, 57, 58, 60, 62, 63, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [18, 4, 29, 7, 14, 48, 47], ⟨17, true, (134627/1000000)⟩⟩, ⟨.polynomial 14, [16, 22], ⟨249, true, (97347/250000)⟩⟩, ⟨.polynomial 15, [40, 9], ⟨124, true, (702889/1000000)⟩⟩, ⟨.polynomial 16, [53, 48, 12], ⟨38, true, (8573/25000)⟩⟩, ⟨.polynomial 17, [53, 3, 35], ⟨14, true, (320627/1000000)⟩⟩, ⟨.polynomial 19, [46, 44, 11], ⟨125, true, (353147/1000000)⟩⟩, ⟨.polynomial 20, [45, 43, 14], ⟨129, true, (322067/1000000)⟩⟩, ⟨.polynomial 21, [41, 14, 23], ⟨456, true, (294449/1000000)⟩⟩]
def state41 : List Endpoint := [⟨456, true, (294449/1000000)⟩, ⟨129, true, (322067/1000000)⟩, ⟨125, true, (353147/1000000)⟩, ⟨14, true, (320627/1000000)⟩, ⟨38, true, (8573/25000)⟩, ⟨124, true, (702889/1000000)⟩, ⟨249, true, (97347/250000)⟩, ⟨17, true, (134627/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 22, [39, 15, 20], ⟨146, true, (302013/1000000)⟩⟩, ⟨.polynomial 23, [16, 38, 13], ⟨469, true, (321541/1000000)⟩⟩, ⟨.polynomial 0, [7, 47, 8, 49, 31], ⟨246, true, (35297/200000)⟩⟩, ⟨.polynomial 36, [22, 44, 21, 47, 31], ⟨48, true, (10617/100000)⟩⟩, ⟨.polynomial 25, [10, 40, 5, 44, 31], ⟨259, true, (114953/1000000)⟩⟩, ⟨.polynomial 26, [4, 53, 20, 7, 44, 54, 37], ⟨167, true, (13247/125000)⟩⟩, ⟨.polynomial 37, [50, 66, 2, 57, 10, 3, 39], ⟨268, true, (47087/500000)⟩⟩, ⟨.polynomial 30, [46, 22, 1], ⟨146, true, (60403/200000)⟩⟩]
def state42 : List Endpoint := [⟨146, true, (60403/200000)⟩, ⟨268, true, (47087/500000)⟩, ⟨167, true, (13247/125000)⟩, ⟨259, true, (114953/1000000)⟩, ⟨48, true, (10617/100000)⟩, ⟨246, true, (35297/200000)⟩, ⟨469, true, (321541/1000000)⟩, ⟨146, true, (302013/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 31, [8, 17], ⟨145, true, (32407/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [44, 6, 30, 69, 13, 59, 53], ⟨368, true, (156923/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [20, 56, 64, 70, 65, 11, 23], ⟨169, true, (34017/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 4, 64, 71, 68, 19, 49], ⟨467, true, (322/3125)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [44, 54, 60, 20, 57, 10, 23], ⟨679, true, (125503/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [44, 5, 60, 10, 8, 53, 49], ⟨569, true, (25141/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [23, 8, 2, 53, 39, 66, 65], ⟨237, true, (8087/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [24, 9, 3, 54, 20, 12], ⟨247, true, (7757/50000)⟩⟩]
def state43 : List Endpoint := [⟨247, true, (7757/50000)⟩, ⟨237, true, (8087/62500)⟩, ⟨569, true, (25141/250000)⟩, ⟨679, true, (125503/1000000)⟩, ⟨467, true, (322/3125)⟩, ⟨169, true, (34017/250000)⟩, ⟨368, true, (156923/1000000)⟩, ⟨145, true, (32407/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨247, true, (7757/50000)⟩, ⟨237, true, (8087/62500)⟩, ⟨569, true, (25141/250000)⟩, ⟨679, true, (125503/1000000)⟩, ⟨467, true, (322/3125)⟩, ⟨169, true, (34017/250000)⟩, ⟨368, true, (156923/1000000)⟩, ⟨145, true, (32407/250000)⟩, ⟨167, true, (13247/125000)⟩, ⟨125, true, (353147/1000000)⟩, ⟨14, true, (320627/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨245, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 10, 18, 19, 42, 46, 48, 52, 53, 55, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 77] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [11, 3, 15, 4, 10, 29, 28], ⟨17, true, (33657/250000)⟩⟩, ⟨.polynomial 15, [22, 5], ⟨124, true, (70289/100000)⟩⟩, ⟨.polynomial 16, [33, 29, 8], ⟨38, true, (342923/1000000)⟩⟩, ⟨.polynomial 17, [33, 2, 19], ⟨14, true, (80157/250000)⟩⟩, ⟨.polynomial 20, [26, 24, 9], ⟨129, true, (80517/250000)⟩⟩, ⟨.polynomial 22, [21, 9, 13], ⟨146, true, (4719/15625)⟩⟩, ⟨.polynomial 23, [10, 21, 9], ⟨469, true, (321543/1000000)⟩⟩, ⟨.polynomial 3, [5, 21, 2, 14, 19], ⟨149, true, (127623/1000000)⟩⟩]
def state44 : List Endpoint := [⟨149, true, (127623/1000000)⟩, ⟨469, true, (321543/1000000)⟩, ⟨146, true, (4719/15625)⟩, ⟨129, true, (80517/250000)⟩, ⟨14, true, (80157/250000)⟩, ⟨38, true, (342923/1000000)⟩, ⟨124, true, (70289/100000)⟩, ⟨17, true, (33657/250000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 26, [2, 31, 12, 17, 24, 32, 21], ⟨167, true, (105977/1000000)⟩⟩, ⟨.polynomial 29, [31, 30, 0], ⟨127, true, (291977/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [23, 27, 33, 10, 30, 3, 12], ⟨679, true, (1961/15625)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [22, 0, 26, 15, 7, 40, 39], ⟨17, true, (134629/1000000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (134629/1000000)⟩, ⟨679, true, (1961/15625)⟩, ⟨127, true, (291977/1000000)⟩, ⟨167, true, (105977/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-80157/250000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-70289/100000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-127623/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-8087/62500),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-134629/1000000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-291977/1000000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor18 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor19 : Polynomial := [(1,[6]), (-1,[1])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]
def factor22 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-342923/1000000),[])]
def factor23 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-80517/250000),[])]
def factor24 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5]),(-1,[3])]
def factor27 : Polynomial := [(1,[2]),(-1,[4])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[7]), (1,[0])]
def factor35 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor36 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (80157/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((80157/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨124, true, (70289/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((70289/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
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
  · have he := hb (⟨149, true, (127623/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((127623/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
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
  · have he := hb (⟨237, true, (8087/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((8087/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (134629/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((134629/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (291977/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((291977/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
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
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation20.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation20.rel.index facts true).getD [] = (CoordinateRelation20.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation20.rel.terms) hs (by decide +kernel) hr
    unfold factor20
    norm_num [CoordinateRelation20.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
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
  · have he := hb (⟨38, true, (342923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((342923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (80517/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((80517/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]

def terminalBox : Box := [((189753/1000000),(540577/1000000)), ((135477/1000000),(100909/250000)), ((558749/1000000),(216087/250000)), ((86059/200000),(849589/1000000)), ((469467/1000000),(216087/250000)), ((583749/1000000),(849589/1000000)), ((85031/500000),(100909/250000)), ((189753/1000000),(462583/1000000)), ((186559/500000),(220/251)), ((392809/1000000),(191829/250000)), ((740083/1000000),1), ((82557/500000),(31657/55000)), ((49209/200000),(31657/55000)), ((808649/1000000),1)]

def box0 : Box := [((31/251),(555867/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((483563/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(558181/1000000)⟩, ⟨0,5,true,(441819/1000000)⟩, ⟨1,0,false,(555867/1000000)⟩, ⟨1,5,true,(444133/1000000)⟩, ⟨2,1,false,(558181/1000000)⟩, ⟨2,2,true,(441819/1000000)⟩, ⟨3,5,true,(483563/1000000)⟩, ⟨4,10,true,(39161/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(555867/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((483563/1000000),(220/251)), ((31/251),(161721/250000)), ((31/251),(475621/1000000)), ((178793/1000000),(220/251)), ((85919/500000),(156699/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((331219/500000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(577143/1000000)⟩, ⟨6,13,true,(331219/500000)⟩, ⟨7,6,false,(161721/250000)⟩, ⟨7,7,false,(161721/250000)⟩, ⟨8,9,true,(85919/500000)⟩, ⟨9,8,true,(178793/1000000)⟩, ⟨10,9,false,(156699/200000)⟩, ⟨11,7,false,(475621/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(555867/1000000)), ((31/251),(236729/500000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((483563/1000000),(220/251)), ((162591/1000000),(236729/500000)), ((31/251),(475621/1000000)), ((365647/1000000),(220/251)), ((163281/500000),(156699/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((331219/500000),1)]
def cutGroup2 : List Cut := [⟨12,6,true,(162591/1000000)⟩, ⟨13,6,false,(236729/500000)⟩, ⟨14,8,true,(257589/1000000)⟩, ⟨15,9,true,(294017/1000000)⟩, ⟨16,8,true,(304979/1000000)⟩, ⟨17,8,true,(365647/1000000)⟩, ⟨18,9,true,(163281/500000)⟩, ⟨19,1,false,(236729/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(555867/1000000)), ((31/251),(236729/500000)), ((529671/1000000),(871309/1000000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((136697/250000),(220/251)), ((162591/1000000),(236729/500000)), ((31/251),(475621/1000000)), ((365647/1000000),(220/251)), ((17501/50000),(156699/200000)), ((179581/250000),1), ((38459/250000),(31657/55000)), ((98293/500000),(31657/55000)), ((331219/500000),1)]
def cutGroup3 : List Cut := [⟨20,2,true,(529671/1000000)⟩, ⟨20,5,true,(529671/1000000)⟩, ⟨21,9,true,(17501/50000)⟩, ⟨22,11,true,(38459/250000)⟩, ⟨3,5,true,(136697/250000)⟩, ⟨23,12,true,(98293/500000)⟩, ⟨4,2,false,(871309/1000000)⟩, ⟨4,10,true,(179581/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(555867/1000000)), ((31/251),(236729/500000)), ((529671/1000000),(871309/1000000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((136697/250000),(863217/1000000)), ((163681/1000000),(214341/500000)), ((16313/100000),(236101/500000)), ((365647/1000000),(220/251)), ((17501/50000),(156371/200000)), ((179581/250000),1), ((38459/250000),(31657/55000)), ((98293/500000),(31657/55000)), ((754541/1000000),1)]
def cutGroup4 : List Cut := [⟨6,5,false,(863217/1000000)⟩, ⟨6,13,true,(754541/1000000)⟩, ⟨24,7,true,(31091/250000)⟩, ⟨10,9,false,(156371/200000)⟩, ⟨25,7,true,(16313/100000)⟩, ⟨11,7,false,(236101/500000)⟩, ⟨12,6,true,(163681/1000000)⟩, ⟨13,6,false,(214341/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31091/250000),(555867/1000000)), ((63067/500000),(236729/500000)), ((529671/1000000),(8689/10000)), ((23343/55000),(107709/125000)), ((23343/55000),(8689/10000)), ((136697/250000),(107709/125000)), ((163681/1000000),(214341/500000)), ((16313/100000),(236101/500000)), ((365647/1000000),(220/251)), ((17501/50000),(156371/200000)), ((179581/250000),1), ((38459/250000),(31657/55000)), ((98293/500000),(31657/55000)), ((754541/1000000),1)]
def cutGroup5 : List Cut := [⟨26,3,false,(863217/1000000)⟩, ⟨27,4,false,(871309/1000000)⟩, ⟨28,0,true,(31091/250000)⟩, ⟨29,2,false,(8689/10000)⟩, ⟨30,4,false,(8689/10000)⟩, ⟨31,3,false,(107709/125000)⟩, ⟨32,5,false,(107709/125000)⟩, ⟨33,1,true,(63067/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((16313/100000),(555867/1000000)), ((66567/500000),(214341/500000)), ((544959/1000000),(8689/10000)), ((212847/500000),(107709/125000)), ((444513/1000000),(8689/10000)), ((136697/250000),(107709/125000)), ((163681/1000000),(214341/500000)), ((16313/100000),(236101/500000)), ((366737/1000000),(220/251)), ((183093/500000),(156371/200000)), ((179581/250000),1), ((38459/250000),(31657/55000)), ((98293/500000),(31657/55000)), ((754541/1000000),1)]
def cutGroup6 : List Cut := [⟨17,8,true,(366737/1000000)⟩, ⟨18,9,true,(183093/500000)⟩, ⟨19,1,false,(214341/500000)⟩, ⟨34,0,true,(16313/100000)⟩, ⟨35,3,true,(212847/500000)⟩, ⟨36,4,true,(444513/1000000)⟩, ⟨20,2,true,(544959/1000000)⟩, ⟨37,1,true,(66567/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((16313/100000),(540577/1000000)), ((66567/500000),(214341/500000)), ((544959/1000000),(866487/1000000)), ((212847/500000),(107709/125000)), ((469467/1000000),(8689/10000)), ((583749/1000000),(13292/15625)), ((163681/1000000),(214341/500000)), ((16313/100000),(236101/500000)), ((366737/1000000),(220/251)), ((183093/500000),(156371/200000)), ((740083/1000000),1), ((82557/500000),(31657/55000)), ((49209/200000),(31657/55000)), ((754541/1000000),1)]
def cutGroup7 : List Cut := [⟨22,11,true,(82557/500000)⟩, ⟨0,0,false,(540577/1000000)⟩, ⟨3,5,true,(583749/1000000)⟩, ⟨23,12,true,(49209/200000)⟩, ⟨4,2,false,(866487/1000000)⟩, ⟨4,10,true,(740083/1000000)⟩, ⟨6,4,true,(469467/1000000)⟩, ⟨6,5,false,(13292/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((16313/100000),(540577/1000000)), ((66567/500000),(214341/500000)), ((544959/1000000),(866487/1000000)), ((212847/500000),(13292/15625)), ((469467/1000000),(866487/1000000)), ((583749/1000000),(13292/15625)), ((85031/500000),(100909/250000)), ((189753/1000000),(462583/1000000)), ((366737/1000000),(220/251)), ((183093/500000),(191829/250000)), ((740083/1000000),1), ((82557/500000),(31657/55000)), ((49209/200000),(31657/55000)), ((808649/1000000),1)]
def cutGroup8 : List Cut := [⟨6,13,true,(808649/1000000)⟩, ⟨10,9,false,(191829/250000)⟩, ⟨25,7,true,(189753/1000000)⟩, ⟨11,7,false,(462583/1000000)⟩, ⟨12,6,true,(85031/500000)⟩, ⟨13,6,false,(100909/250000)⟩, ⟨26,3,false,(13292/15625)⟩, ⟨27,4,false,(866487/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((16313/100000),(540577/1000000)), ((135477/1000000),(214341/500000)), ((544959/1000000),(216087/250000)), ((107283/250000),(849589/1000000)), ((469467/1000000),(216087/250000)), ((583749/1000000),(849589/1000000)), ((85031/500000),(100909/250000)), ((189753/1000000),(462583/1000000)), ((186559/500000),(220/251)), ((392809/1000000),(191829/250000)), ((740083/1000000),1), ((82557/500000),(31657/55000)), ((49209/200000),(31657/55000)), ((808649/1000000),1)]
def cutGroup9 : List Cut := [⟨38,3,true,(107283/250000)⟩, ⟨29,2,false,(216087/250000)⟩, ⟨30,4,false,(216087/250000)⟩, ⟨31,3,false,(849589/1000000)⟩, ⟨32,5,false,(849589/1000000)⟩, ⟨33,1,true,(135477/1000000)⟩, ⟨17,8,true,(186559/500000)⟩, ⟨18,9,true,(392809/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨19,1,false,(100909/250000)⟩, ⟨34,0,true,(189753/1000000)⟩, ⟨35,3,true,(86059/200000)⟩, ⟨20,2,true,(558749/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state45, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  exact coordinate_bounds p hs hstate45


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,2,8) true, Bracket.fact (7,0,9) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-36988016911/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((35602390933/687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-66312048211/500000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((217919033551/5500000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-56906332297/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((3843916419/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,6,9) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-7403305157/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-35825548317/275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-208668253039/2200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((39651630041/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (1,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-69554430323/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (6,8,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,0,9) false) :: tb11
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (13875849139/27500000000)⟩, ⟨145, false, (68611082249/125000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (258552002549/500000000000)⟩, ⟨129, false, (1511728008239/2750000000000)⟩, ⟨128, false, (8937140619317/11000000000000)⟩, ⟨125, false, (99381480921/125000000000)⟩, ⟨249, false, (20423653561/25000000000)⟩, ⟨124, false, (849589/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (619240784019/1000000000000)⟩, ⟨14, false, (164959/250000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (1569791697611/2750000000000)⟩, ⟨13, false, (35645495433/62500000000)⟩, ⟨34, false, (50479431511/62500000000)⟩, ⟨29, false, (1365611375027/2750000000000)⟩, ⟨28, false, (1525442063177/2750000000000)⟩, ⟨26, false, (103814972417/500000000000)⟩, ⟨12, false, (16645847731/62500000000)⟩, ⟨25, false, (81585788853/125000000000)⟩, ⟨24, false, (41581585477/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (41242085799/171875000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (150411/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (241447997451/500000000000)⟩, ⟨349, true, (80420140059/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (75236524669/500000000000)⟩, ⟨134, true, (56388917751/125000000000)⟩, ⟨345, true, (33913/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (33044332851/100000000000)⟩, ⟨249, true, (178853095879/550000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (585551258959/2200000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (255242602143/500000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (13875849139/27500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((13875849139/27500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (68611082249/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((68611082249/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,5) true (258552002549/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((258552002549/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (1511728008239/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((1511728008239/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (8937140619317/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((8937140619317/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (99381480921/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((99381480921/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (20423653561/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((20423653561/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (849589/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((849589/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (619240784019/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((619240784019/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (164959/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((164959/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (1569791697611/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((1569791697611/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (35645495433/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((35645495433/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (50479431511/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((50479431511/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (1365611375027/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((1365611375027/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (1525442063177/2750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((1525442063177/2750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (103814972417/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((103814972417/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (16645847731/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((16645847731/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (81585788853/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((81585788853/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (41581585477/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((41581585477/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (41242085799/171875000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-41242085799/171875000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (150411/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-150411/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (241447997451/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-241447997451/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (80420140059/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-80420140059/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (75236524669/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-75236524669/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (56388917751/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-56388917751/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (33913/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-33913/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (33044332851/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-33044332851/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (178853095879/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-178853095879/550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (585551258959/2200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-585551258959/2200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (255242602143/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-255242602143/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,0,4,8,9⟩
def clause : Clause := [[(1,[24, 289]), (-1,[28, 249]), (-1,[29, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,3,4,1,9⟩
def clause : Clause := [[(-1,[234, 129]), (-1,[123, 249]), (1,[239, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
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
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 7 0 4 5 9
def clause : Clause := [[(1,[45, 279]), (-1,[459, 27]), (-1,[59, 247]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 9 0 3 6 8
def clause : Clause := [[(-1,[36, 289]), (1,[368, 29]), (-1,[68, 239]), (-1,[38, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (2,7,5,9,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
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
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 9 0 1 6 7
def clause : Clause := [[(-1,[16, 279]), (1,[167, 29]), (-1,[67, 129]), (-1,[17, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,5,9,0) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [67, 63, 38], ⟨34, true, (336473/1000000)⟩⟩, ⟨.polynomial 1, [70, 56, 68, 61, 14], ⟨56, true, (12653/100000)⟩⟩, ⟨.polynomial 2, [73, 51, 72, 52, 23], ⟨289, true, (175369/1000000)⟩⟩, ⟨.polynomial 3, [57, 53, 55, 54, 8], ⟨234, true, (891/8000)⟩⟩, ⟨.polynomial 4, [0, 48, 58, 53, 12], ⟨239, true, (35841/250000)⟩⟩, ⟨.polynomial 5, [56, 46, 54, 50, 9], ⟨246, true, (172423/1000000)⟩⟩, ⟨.polynomial 6, [82, 34, 68, 57, 17], ⟨247, true, (68569/500000)⟩⟩, ⟨.polynomial 7, [6, 38, 72, 44, 10], ⟨48, true, (110691/1000000)⟩⟩]
def state0 : List Endpoint := [⟨48, true, (110691/1000000)⟩, ⟨247, true, (68569/500000)⟩, ⟨246, true, (172423/1000000)⟩, ⟨239, true, (35841/250000)⟩, ⟨234, true, (891/8000)⟩, ⟨289, true, (175369/1000000)⟩, ⟨56, true, (12653/100000)⟩, ⟨34, true, (336473/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 39, 58, 41, 17], ⟨148, true, (113811/1000000)⟩⟩, ⟨.polynomial 9, [49, 31, 44, 39, 10], ⟨359, true, (52401/500000)⟩⟩, ⟨.polynomial 10, [78, 32, 67, 45, 12], ⟨15, true, (10269/100000)⟩⟩, ⟨.polynomial 11, [62, 33, 55, 44, 17], ⟨149, true, (133961/1000000)⟩⟩, ⟨.polynomial 12, [61, 34, 56, 42, 12], ⟨259, true, (111359/1000000)⟩⟩, ⟨.polynomial 13, [58, 74, 54, 77, 57, 76, 34], ⟨169, true, (117/1000)⟩⟩, ⟨.polynomial 14, [65, 69, 5, 87, 64, 72, 19], ⟨46, true, (12889/125000)⟩⟩, ⟨.polynomial 15, [79, 61, 43, 90, 77, 63, 24], ⟨17, true, (59873/500000)⟩⟩]
def state1 : List Endpoint := [⟨17, true, (59873/500000)⟩, ⟨46, true, (12889/125000)⟩, ⟨169, true, (117/1000)⟩, ⟨259, true, (111359/1000000)⟩, ⟨149, true, (133961/1000000)⟩, ⟨15, true, (10269/100000)⟩, ⟨359, true, (52401/500000)⟩, ⟨148, true, (113811/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [45, 62, 43, 64, 44, 63, 25], ⟨167, true, (94677/1000000)⟩⟩, ⟨.polynomial 17, [2, 61, 43, 91, 78, 62, 25], ⟨69, true, (47471/500000)⟩⟩, ⟨.polynomial 18, [48, 90, 77, 11, 79, 64, 30], ⟨279, true, (23423/250000)⟩⟩, ⟨.polynomial 19, [86, 16, 74, 14, 85, 60, 35], ⟨368, true, (55971/500000)⟩⟩, ⟨.polynomial 20, [95, 48, 66, 84, 92, 53, 28], ⟨57, true, (4419/40000)⟩⟩, ⟨.polynomial 21, [93, 9, 2, 85, 91, 49, 29], ⟨79, true, (1053/10000)⟩⟩, ⟨.polynomial 22, [95, 7, 16], ⟨24, true, (73707/200000)⟩⟩, ⟨.polynomial 23, [96, 21, 70], ⟨25, true, (31253/100000)⟩⟩]
def state2 : List Endpoint := [⟨25, true, (31253/100000)⟩, ⟨24, true, (73707/200000)⟩, ⟨79, true, (1053/10000)⟩, ⟨57, true, (4419/40000)⟩, ⟨368, true, (55971/500000)⟩, ⟨279, true, (23423/250000)⟩, ⟨69, true, (47471/500000)⟩, ⟨167, true, (94677/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [97, 6, 65], ⟨29, true, (140471/500000)⟩⟩, ⟨.polynomial 25, [92, 80, 5], ⟨38, true, (148971/500000)⟩⟩, ⟨.polynomial 26, [88, 5, 58], ⟨45, true, (11859/40000)⟩⟩, ⟨.polynomial 27, [89, 11, 55], ⟨14, true, (152873/500000)⟩⟩, ⟨.polynomial 28, [90, 6, 52], ⟨49, true, (2913/10000)⟩⟩, ⟨.polynomial 29, [74, 70, 15], ⟨129, true, (303/1000)⟩⟩, ⟨.polynomial 30, [102, 46], ⟨279, true, (143567/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [52, 25, 16, 104, 5, 83, 68], ⟨368, true, (146113/1000000)⟩⟩]
def state3 : List Endpoint := [⟨368, true, (146113/1000000)⟩, ⟨279, true, (143567/1000000)⟩, ⟨129, true, (303/1000)⟩, ⟨49, true, (2913/10000)⟩, ⟨14, true, (152873/500000)⟩, ⟨45, true, (11859/40000)⟩, ⟨38, true, (148971/500000)⟩, ⟨29, true, (140471/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [52, 79, 30, 105, 89, 2, 54], ⟨169, true, (13371/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [50, 75, 88, 106, 95, 26, 58], ⟨467, true, (251/2500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [48, 68, 92, 101, 26, 71, 25], ⟨468, true, (49639/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [48, 3, 90, 102, 24, 70, 58], ⟨156, true, (46749/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [47, 64, 20, 98, 13, 87], ⟨247, true, (74879/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [47, 71, 82, 90, 24, 27, 59], ⟨569, true, (97529/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [47, 70, 84, 1, 13, 9, 97], ⟨79, true, (72529/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [48, 71, 85, 2, 80, 65, 1], ⟨679, true, (29763/250000)⟩⟩]
def state4 : List Endpoint := [⟨679, true, (29763/250000)⟩, ⟨79, true, (72529/500000)⟩, ⟨569, true, (97529/1000000)⟩, ⟨247, true, (74879/500000)⟩, ⟨156, true, (46749/250000)⟩, ⟨468, true, (49639/500000)⟩, ⟨467, true, (251/2500)⟩, ⟨169, true, (13371/100000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨679, true, (29763/250000)⟩, ⟨79, true, (72529/500000)⟩, ⟨156, true, (46749/250000)⟩, ⟨468, true, (49639/500000)⟩, ⟨467, true, (251/2500)⟩, ⟨169, true, (13371/100000)⟩, ⟨368, true, (146113/1000000)⟩, ⟨279, true, (143567/1000000)⟩, ⟨14, true, (152873/500000)⟩, ⟨45, true, (11859/40000)⟩, ⟨25, true, (31253/100000)⟩, ⟨167, true, (94677/1000000)⟩, ⟨46, true, (12889/125000)⟩, ⟨149, true, (133961/1000000)⟩, ⟨359, true, (52401/500000)⟩, ⟨234, true, (891/8000)⟩, ⟨149, false, (13875849139/27500000000)⟩, ⟨345, false, (258552002549/500000000000)⟩, ⟨129, false, (1511728008239/2750000000000)⟩, ⟨128, false, (8937140619317/11000000000000)⟩, ⟨125, false, (99381480921/125000000000)⟩, ⟨249, false, (20423653561/25000000000)⟩, ⟨124, false, (849589/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (619240784019/1000000000000)⟩, ⟨38, false, (1569791697611/2750000000000)⟩, ⟨13, false, (35645495433/62500000000)⟩, ⟨34, false, (50479431511/62500000000)⟩, ⟨29, false, (1365611375027/2750000000000)⟩, ⟨28, false, (1525442063177/2750000000000)⟩, ⟨26, false, (103814972417/500000000000)⟩, ⟨12, false, (16645847731/62500000000)⟩, ⟨24, false, (41581585477/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (150411/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (80420140059/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56388917751/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (255242602143/500000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 16, 23, 25, 28, 30, 36, 40, 43, 44, 45, 46, 47, 48, 49, 50, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 65, 68, 70, 71, 72, 73, 74, 76, 77, 79, 81, 83, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102, 107, 108, 109, 112, 113, 114] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [18, 5, 45, 47, 15, 44, 42], ⟨346, true, (189587/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [19, 6, 46, 48, 23, 14], ⟨146, false, (67433/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [20, 7, 47, 49, 23, 18], ⟨469, false, (156473/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, true⟩, [1, 14, 7, 39, 35, 34, 33], ⟨27, false, (512153/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 4, 38, 8, 12, 62, 61], ⟨17, true, (66733/500000)⟩⟩, ⟨.polynomial 31, [68, 30], ⟨58, true, (284679/1000000)⟩⟩, ⟨.polynomial 32, [57, 24], ⟨249, true, (398373/1000000)⟩⟩, ⟨.polynomial 33, [53, 11], ⟨124, true, (2801/4000)⟩⟩]
def state5 : List Endpoint := [⟨124, true, (2801/4000)⟩, ⟨249, true, (398373/1000000)⟩, ⟨58, true, (284679/1000000)⟩, ⟨17, true, (66733/500000)⟩, ⟨27, false, (512153/1000000)⟩, ⟨469, false, (156473/250000)⟩, ⟨146, false, (67433/125000)⟩, ⟨346, true, (189587/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 0, [69, 20, 7], ⟨34, true, (385699/1000000)⟩⟩, ⟨.polynomial 34, [70, 64, 15], ⟨38, true, (332113/1000000)⟩⟩, ⟨.polynomial 35, [70, 5, 46], ⟨14, true, (159733/500000)⟩⟩, ⟨.polynomial 36, [71, 12, 45], ⟨49, true, (165529/500000)⟩⟩, ⟨.polynomial 37, [61, 59, 14], ⟨125, true, (93249/250000)⟩⟩, ⟨.polynomial 38, [60, 58, 18], ⟨129, true, (31971/100000)⟩⟩, ⟨.polynomial 39, [18, 48, 14], ⟨469, true, (78113/250000)⟩⟩, ⟨.polynomial 1, [78, 70, 76, 9, 40], ⟨56, true, (129547/1000000)⟩⟩]
def state6 : List Endpoint := [⟨56, true, (129547/1000000)⟩, ⟨469, true, (78113/250000)⟩, ⟨129, true, (31971/100000)⟩, ⟨125, true, (93249/250000)⟩, ⟨49, true, (165529/500000)⟩, ⟨14, true, (159733/500000)⟩, ⟨38, true, (332113/1000000)⟩, ⟨34, true, (385699/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 3, [70, 66, 68, 8, 35], ⟨234, true, (11209/100000)⟩⟩, ⟨.polynomial 5, [9, 62, 10, 64, 35], ⟨246, true, (92931/500000)⟩⟩, ⟨.polynomial 7, [9, 56, 27, 61, 35], ⟨48, true, (122687/1000000)⟩⟩, ⟨.polynomial 8, [11, 57, 69, 59, 42], ⟨148, true, (57327/500000)⟩⟩, ⟨.polynomial 40, [12, 24, 2, 56, 18], ⟨247, true, (32473/200000)⟩⟩, ⟨.polynomial 11, [13, 54, 7, 61, 41], ⟨149, true, (71197/500000)⟩⟩, ⟨.polynomial 12, [15, 55, 8, 59, 38], ⟨259, true, (2068/15625)⟩⟩, ⟨.polynomial 13, [70, 11, 68, 12, 9, 35, 55], ⟨169, true, (140483/1000000)⟩⟩]
def state7 : List Endpoint := [⟨169, true, (140483/1000000)⟩, ⟨259, true, (2068/15625)⟩, ⟨149, true, (71197/500000)⟩, ⟨247, true, (32473/200000)⟩, ⟨148, true, (57327/500000)⟩, ⟨48, true, (122687/1000000)⟩, ⟨246, true, (92931/500000)⟩, ⟨234, true, (11209/100000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 15, [13, 72, 60, 34, 84, 11, 47], ⟨17, true, (27091/200000)⟩⟩, ⟨.polynomial 41, [28, 91, 80, 17, 6, 72, 44], ⟨46, true, (52781/500000)⟩⟩, ⟨.polynomial 17, [0, 12, 11, 92, 14, 73, 48], ⟨69, true, (22033/200000)⟩⟩, ⟨.polynomial 42, [70, 92, 8, 80, 17, 9, 54], ⟨268, true, (101261/1000000)⟩⟩, ⟨.polynomial 43, [86, 35, 84, 14, 3, 73, 56], ⟨167, true, (112129/1000000)⟩⟩, ⟨.polynomial 20, [39, 65, 77, 18, 93, 69, 51], ⟨57, true, (4743/40000)⟩⟩, ⟨.polynomial 23, [95, 14, 79], ⟨25, true, (315547/1000000)⟩⟩, ⟨.polynomial 24, [96, 4, 76], ⟨29, true, (59233/200000)⟩⟩]
def state8 : List Endpoint := [⟨29, true, (59233/200000)⟩, ⟨25, true, (315547/1000000)⟩, ⟨57, true, (4743/40000)⟩, ⟨167, true, (112129/1000000)⟩, ⟨268, true, (101261/1000000)⟩, ⟨69, true, (22033/200000)⟩, ⟨46, true, (52781/500000)⟩, ⟨17, true, (27091/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 26, [92, 2, 71], ⟨45, true, (12183/40000)⟩⟩, ⟨.polynomial 27, [93, 8, 69], ⟨14, true, (64291/200000)⟩⟩, ⟨.polynomial 44, [56, 13, 70], ⟨127, false, (37139/62500)⟩⟩, ⟨.polynomial 45, [14, 42, 69], ⟨249, true, (99733/250000)⟩⟩, ⟨.polynomial 29, [83, 81, 12], ⟨129, true, (326483/1000000)⟩⟩, ⟨.polynomial 46, [73, 41, 8], ⟨146, true, (305529/1000000)⟩⟩, ⟨.polynomial 47, [1, 3], ⟨179, true, (3421/25000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [71, 21, 13, 104, 29, 91, 82], ⟨368, true, (159799/1000000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (159799/1000000)⟩, ⟨179, true, (3421/25000)⟩, ⟨146, true, (305529/1000000)⟩, ⟨129, true, (326483/1000000)⟩, ⟨249, true, (99733/250000)⟩, ⟨127, false, (37139/62500)⟩, ⟨14, true, (64291/200000)⟩, ⟨45, true, (12183/40000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨368, true, (159799/1000000)⟩, ⟨179, true, (3421/25000)⟩, ⟨146, true, (305529/1000000)⟩, ⟨129, true, (326483/1000000)⟩, ⟨249, true, (99733/250000)⟩, ⟨14, true, (64291/200000)⟩, ⟨45, true, (12183/40000)⟩, ⟨29, true, (59233/200000)⟩, ⟨25, true, (315547/1000000)⟩, ⟨167, true, (112129/1000000)⟩, ⟨268, true, (101261/1000000)⟩, ⟨46, true, (52781/500000)⟩, ⟨259, true, (2068/15625)⟩, ⟨149, true, (71197/500000)⟩, ⟨247, true, (32473/200000)⟩, ⟨148, true, (57327/500000)⟩, ⟨48, true, (122687/1000000)⟩, ⟨246, true, (92931/500000)⟩, ⟨234, true, (11209/100000)⟩, ⟨469, true, (78113/250000)⟩, ⟨49, true, (165529/500000)⟩, ⟨124, true, (2801/4000)⟩, ⟨27, false, (512153/1000000)⟩, ⟨469, false, (156473/250000)⟩, ⟨279, true, (143567/1000000)⟩, ⟨359, true, (52401/500000)⟩, ⟨149, false, (13875849139/27500000000)⟩, ⟨345, false, (258552002549/500000000000)⟩, ⟨129, false, (1511728008239/2750000000000)⟩, ⟨128, false, (8937140619317/11000000000000)⟩, ⟨125, false, (99381480921/125000000000)⟩, ⟨124, false, (849589/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (619240784019/1000000000000)⟩, ⟨13, false, (35645495433/62500000000)⟩, ⟨34, false, (50479431511/62500000000)⟩, ⟨29, false, (1365611375027/2750000000000)⟩, ⟨28, false, (1525442063177/2750000000000)⟩, ⟨26, false, (103814972417/500000000000)⟩, ⟨12, false, (16645847731/62500000000)⟩, ⟨24, false, (41581585477/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (150411/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (80420140059/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56388917751/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 14, 17, 18, 19, 20, 21, 22, 23, 25, 28, 32, 36, 37, 47, 54, 56, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [22, 54, 62, 70, 63, 3, 1], ⟨169, true, (71679/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [38, 11, 62, 71, 67, 15, 44], ⟨467, true, (104629/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [36, 51, 66, 69, 18, 53, 17], ⟨468, true, (101371/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [36, 52, 58, 62, 15, 28, 44], ⟨569, true, (50341/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [36, 51, 60, 18, 11, 24, 69], ⟨79, true, (152469/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [37, 52, 61, 19, 58, 24, 1], ⟨679, true, (24877/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [37, 8, 61, 23, 18, 51, 47], ⟨569, true, (107151/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [35, 6, 60, 62, 28, 11], ⟨246, true, (46489/250000)⟩⟩]
def state10 : List Endpoint := [⟨246, true, (46489/250000)⟩, ⟨569, true, (107151/1000000)⟩, ⟨679, true, (24877/200000)⟩, ⟨79, true, (152469/1000000)⟩, ⟨569, true, (50341/500000)⟩, ⟨468, true, (101371/1000000)⟩, ⟨467, true, (104629/1000000)⟩, ⟨169, true, (71679/500000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [36, 7, 61, 63, 26, 60, 58], ⟨346, true, (9503/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [37, 8, 62, 64, 40, 22], ⟨146, false, (538037/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,2, true⟩, [0, 19, 8, 54, 50, 49, 48], ⟨27, false, (508611/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 20, 9, 55, 32, 3], ⟨247, true, (42079/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [35, 6, 54, 10, 17, 76, 75], ⟨17, true, (138401/1000000)⟩⟩, ⟨.polynomial 33, [67, 11], ⟨124, true, (704479/1000000)⟩⟩, ⟨.polynomial 0, [81, 25, 5], ⟨34, true, (194311/500000)⟩⟩, ⟨.polynomial 34, [82, 76, 15], ⟨38, true, (345799/1000000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (345799/1000000)⟩, ⟨34, true, (194311/500000)⟩, ⟨124, true, (704479/1000000)⟩, ⟨17, true, (138401/1000000)⟩, ⟨247, true, (42079/250000)⟩, ⟨27, false, (508611/1000000)⟩, ⟨146, false, (538037/1000000)⟩, ⟨346, true, (9503/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 35, [82, 3, 60], ⟨14, true, (324401/1000000)⟩⟩, ⟨.polynomial 36, [83, 12, 59], ⟨49, true, (338469/1000000)⟩⟩, ⟨.polynomial 48, [6, 42, 60], ⟨249, true, (404883/1000000)⟩⟩, ⟨.polynomial 38, [74, 72, 18], ⟨129, true, (164679/500000)⟩⟩, ⟨.polynomial 39, [18, 62, 14], ⟨469, true, (161007/500000)⟩⟩, ⟨.polynomial 3, [81, 78, 79, 7, 50], ⟨234, true, (4503/40000)⟩⟩, ⟨.polynomial 5, [8, 75, 3, 77, 50], ⟨246, true, (93839/500000)⟩⟩, ⟨.polynomial 7, [8, 69, 29, 74, 50], ⟨48, true, (124669/1000000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (124669/1000000)⟩, ⟨246, true, (93839/500000)⟩, ⟨234, true, (4503/40000)⟩, ⟨469, true, (161007/500000)⟩, ⟨129, true, (164679/500000)⟩, ⟨249, true, (404883/1000000)⟩, ⟨49, true, (338469/1000000)⟩, ⟨14, true, (324401/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨48, true, (124669/1000000)⟩, ⟨246, true, (93839/500000)⟩, ⟨234, true, (4503/40000)⟩, ⟨469, true, (161007/500000)⟩, ⟨129, true, (164679/500000)⟩, ⟨249, true, (404883/1000000)⟩, ⟨49, true, (338469/1000000)⟩, ⟨14, true, (324401/1000000)⟩, ⟨38, true, (345799/1000000)⟩, ⟨124, true, (704479/1000000)⟩, ⟨17, true, (138401/1000000)⟩, ⟨27, false, (508611/1000000)⟩, ⟨146, false, (538037/1000000)⟩, ⟨569, true, (107151/1000000)⟩, ⟨468, true, (101371/1000000)⟩, ⟨467, true, (104629/1000000)⟩, ⟨25, true, (315547/1000000)⟩, ⟨46, true, (52781/500000)⟩, ⟨469, false, (156473/250000)⟩, ⟨279, true, (143567/1000000)⟩, ⟨149, false, (13875849139/27500000000)⟩, ⟨345, false, (258552002549/500000000000)⟩, ⟨129, false, (1511728008239/2750000000000)⟩, ⟨128, false, (8937140619317/11000000000000)⟩, ⟨125, false, (99381480921/125000000000)⟩, ⟨124, false, (849589/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨13, false, (35645495433/62500000000)⟩, ⟨34, false, (50479431511/62500000000)⟩, ⟨29, false, (1365611375027/2750000000000)⟩, ⟨28, false, (1525442063177/2750000000000)⟩, ⟨24, false, (41581585477/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (150411/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (80420140059/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56388917751/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 17, 21, 22, 32, 35, 47, 48, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 8, [9, 37, 48, 39, 26], ⟨148, true, (14403/125000)⟩⟩, ⟨.polynomial 40, [10, 16, 2, 36, 13], ⟨247, true, (42359/250000)⟩⟩, ⟨.polynomial 11, [11, 34, 6, 41, 26], ⟨149, true, (72357/500000)⟩⟩, ⟨.polynomial 12, [8, 35, 7, 39, 23], ⟨259, true, (13533/100000)⟩⟩, ⟨.polynomial 13, [50, 10, 48, 11, 8, 21, 35], ⟨169, true, (144917/1000000)⟩⟩, ⟨.polynomial 41, [19, 67, 57, 14, 5, 51, 28], ⟨46, true, (6657/62500)⟩⟩, ⟨.polynomial 17, [0, 10, 9, 68, 12, 52, 31], ⟨69, true, (11359/100000)⟩⟩, ⟨.polynomial 42, [49, 68, 7, 57, 15, 8, 35], ⟨268, true, (13177/125000)⟩⟩]
def state13 : List Endpoint := [⟨268, true, (13177/125000)⟩, ⟨69, true, (11359/100000)⟩, ⟨46, true, (6657/62500)⟩, ⟨169, true, (144917/1000000)⟩, ⟨259, true, (13533/100000)⟩, ⟨149, true, (72357/500000)⟩, ⟨247, true, (42359/250000)⟩, ⟨148, true, (14403/125000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 43, [63, 27, 61, 12, 18, 52, 37], ⟨167, true, (14311/125000)⟩⟩, ⟨.polynomial 20, [25, 44, 56, 16, 69, 48, 34], ⟨57, true, (23889/200000)⟩⟩, ⟨.polynomial 24, [71, 3, 54], ⟨29, true, (29959/100000)⟩⟩, ⟨.polynomial 26, [68, 1, 49], ⟨45, true, (61089/200000)⟩⟩, ⟨.polynomial 44, [37, 10, 47], ⟨127, false, (587153/1000000)⟩⟩, ⟨.polynomial 45, [11, 32, 46], ⟨249, true, (406003/1000000)⟩⟩, ⟨.polynomial 29, [60, 58, 9], ⟨129, true, (330917/1000000)⟩⟩, ⟨.polynomial 46, [50, 30, 6], ⟨146, true, (312117/1000000)⟩⟩]
def state14 : List Endpoint := [⟨146, true, (312117/1000000)⟩, ⟨129, true, (330917/1000000)⟩, ⟨249, true, (406003/1000000)⟩, ⟨127, false, (587153/1000000)⟩, ⟨45, true, (61089/200000)⟩, ⟨29, true, (29959/100000)⟩, ⟨57, true, (23889/200000)⟩, ⟨167, true, (14311/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 47, [1, 3], ⟨179, true, (70493/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 18, 11, 78, 25, 66, 59], ⟨368, true, (20539/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [29, 63, 71, 79, 72, 3, 1], ⟨169, true, (145277/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [49, 11, 71, 80, 76, 17, 53], ⟨467, true, (52907/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [47, 60, 75, 78, 20, 62, 19], ⟨468, true, (25447/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [47, 59, 68, 19, 10, 27, 77], ⟨79, true, (153929/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [48, 60, 69, 20, 66, 25, 35], ⟨679, true, (63671/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [48, 7, 69, 24, 19, 59, 55], ⟨569, true, (2171/20000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (2171/20000)⟩, ⟨679, true, (63671/500000)⟩, ⟨79, true, (153929/1000000)⟩, ⟨468, true, (25447/250000)⟩, ⟨467, true, (52907/500000)⟩, ⟨169, true, (145277/1000000)⟩, ⟨368, true, (20539/125000)⟩, ⟨179, true, (70493/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [46, 5, 68, 70, 33, 10], ⟨246, true, (46967/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [47, 6, 69, 71, 27, 68, 66], ⟨346, true, (190381/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [48, 7, 70, 72, 51, 23], ⟨146, false, (107529/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 18, 7, 62, 36, 2], ⟨247, true, (34229/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [46, 5, 61, 8, 35, 83, 82], ⟨17, true, (1751/12500)⟩⟩, ⟨.polynomial 33, [74, 9], ⟨124, true, (11026/15625)⟩⟩, ⟨.polynomial 0, [88, 24, 4], ⟨34, true, (389893/1000000)⟩⟩, ⟨.polynomial 34, [89, 83, 13], ⟨38, true, (43789/125000)⟩⟩]
def state16 : List Endpoint := [⟨38, true, (43789/125000)⟩, ⟨34, true, (389893/1000000)⟩, ⟨124, true, (11026/15625)⟩, ⟨17, true, (1751/12500)⟩, ⟨247, true, (34229/200000)⟩, ⟨146, false, (107529/200000)⟩, ⟨346, true, (190381/1000000)⟩, ⟨246, true, (46967/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨38, true, (43789/125000)⟩, ⟨34, true, (389893/1000000)⟩, ⟨124, true, (11026/15625)⟩, ⟨17, true, (1751/12500)⟩, ⟨247, true, (34229/200000)⟩, ⟨146, false, (107529/200000)⟩, ⟨569, true, (2171/20000)⟩, ⟨679, true, (63671/500000)⟩, ⟨79, true, (153929/1000000)⟩, ⟨468, true, (25447/250000)⟩, ⟨467, true, (52907/500000)⟩, ⟨169, true, (145277/1000000)⟩, ⟨45, true, (61089/200000)⟩, ⟨46, true, (6657/62500)⟩, ⟨25, true, (315547/1000000)⟩, ⟨469, false, (156473/250000)⟩, ⟨279, true, (143567/1000000)⟩, ⟨149, false, (13875849139/27500000000)⟩, ⟨345, false, (258552002549/500000000000)⟩, ⟨129, false, (1511728008239/2750000000000)⟩, ⟨128, false, (8937140619317/11000000000000)⟩, ⟨125, false, (99381480921/125000000000)⟩, ⟨124, false, (849589/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨13, false, (35645495433/62500000000)⟩, ⟨34, false, (50479431511/62500000000)⟩, ⟨29, false, (1365611375027/2750000000000)⟩, ⟨28, false, (1525442063177/2750000000000)⟩, ⟨24, false, (41581585477/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (150411/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (80420140059/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56388917751/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 8, 9, 10, 11, 12, 13, 20, 26, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 35, [54, 3, 32], ⟨14, true, (1019/3125)⟩⟩, ⟨.polynomial 36, [55, 9, 31], ⟨49, true, (339929/1000000)⟩⟩, ⟨.polynomial 48, [6, 18, 32], ⟨249, true, (12741/31250)⟩⟩, ⟨.polynomial 38, [46, 44, 14], ⟨129, true, (331277/1000000)⟩⟩, ⟨.polynomial 39, [14, 34, 11], ⟨469, true, (81539/250000)⟩⟩, ⟨.polynomial 3, [53, 50, 51, 7, 25], ⟨234, true, (11271/100000)⟩⟩, ⟨.polynomial 5, [8, 47, 3, 49, 25], ⟨246, true, (188357/1000000)⟩⟩, ⟨.polynomial 7, [8, 41, 19, 46, 25], ⟨48, true, (62527/500000)⟩⟩]
def state17 : List Endpoint := [⟨48, true, (62527/500000)⟩, ⟨246, true, (188357/1000000)⟩, ⟨234, true, (11271/100000)⟩, ⟨469, true, (81539/250000)⟩, ⟨129, true, (331277/1000000)⟩, ⟨249, true, (12741/31250)⟩, ⟨49, true, (339929/1000000)⟩, ⟨14, true, (1019/3125)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 8, [10, 42, 53, 44, 31], ⟨148, true, (14423/125000)⟩⟩, ⟨.polynomial 40, [11, 19, 2, 41, 14], ⟨247, true, (171463/1000000)⟩⟩, ⟨.polynomial 11, [12, 39, 6, 46, 31], ⟨149, true, (2269/15625)⟩⟩, ⟨.polynomial 12, [8, 40, 7, 44, 28], ⟨259, true, (27241/200000)⟩⟩, ⟨.polynomial 13, [55, 10, 53, 11, 8, 25, 40], ⟨169, true, (73067/500000)⟩⟩, ⟨.polynomial 41, [22, 72, 62, 15, 5, 56, 33], ⟨46, true, (5337/50000)⟩⟩, ⟨.polynomial 17, [0, 10, 9, 73, 12, 57, 36], ⟨69, true, (114533/1000000)⟩⟩, ⟨.polynomial 42, [54, 73, 7, 62, 15, 8, 40], ⟨268, true, (26701/250000)⟩⟩]
def state18 : List Endpoint := [⟨268, true, (26701/250000)⟩, ⟨69, true, (114533/1000000)⟩, ⟨46, true, (5337/50000)⟩, ⟨169, true, (73067/500000)⟩, ⟨259, true, (27241/200000)⟩, ⟨149, true, (2269/15625)⟩, ⟨247, true, (171463/1000000)⟩, ⟨148, true, (14423/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 43, [68, 32, 66, 12, 19, 57, 42], ⟨167, true, (57581/500000)⟩⟩, ⟨.polynomial 20, [31, 49, 61, 16, 74, 53, 39], ⟨57, true, (119629/1000000)⟩⟩, ⟨.polynomial 24, [76, 3, 59], ⟨29, true, (300533/1000000)⟩⟩, ⟨.polynomial 26, [73, 1, 54], ⟨45, true, (305629/1000000)⟩⟩, ⟨.polynomial 45, [10, 36, 50], ⟨249, true, (40803/100000)⟩⟩, ⟨.polynomial 29, [64, 62, 8], ⟨129, true, (166067/500000)⟩⟩, ⟨.polynomial 46, [54, 32, 5], ⟨146, true, (39247/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 16, 9, 81, 23, 69, 62], ⟨368, true, (20731/125000)⟩⟩]
def state19 : List Endpoint := [⟨368, true, (20731/125000)⟩, ⟨146, true, (39247/125000)⟩, ⟨129, true, (166067/500000)⟩, ⟨249, true, (40803/100000)⟩, ⟨45, true, (305629/1000000)⟩, ⟨29, true, (300533/1000000)⟩, ⟨57, true, (119629/1000000)⟩, ⟨167, true, (57581/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 8, 73, 82, 78, 14, 55], ⟨467, true, (53077/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [49, 62, 77, 80, 17, 64, 16], ⟨468, true, (25469/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [49, 61, 70, 16, 7, 24, 79], ⟨79, true, (154253/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [50, 62, 71, 17, 68, 22, 33], ⟨679, true, (128289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 5, 71, 21, 16, 61, 57], ⟨569, true, (54483/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [48, 16, 70, 72, 31, 8], ⟨246, true, (188411/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [49, 17, 71, 73, 24, 70, 68], ⟨346, true, (19047/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [50, 18, 72, 74, 53, 20], ⟨146, false, (13439/25000)⟩⟩]
def state20 : List Endpoint := [⟨146, false, (13439/25000)⟩, ⟨346, true, (19047/100000)⟩, ⟨246, true, (188411/1000000)⟩, ⟨569, true, (54483/500000)⟩, ⟨679, true, (128289/1000000)⟩, ⟨79, true, (154253/1000000)⟩, ⟨468, true, (25469/250000)⟩, ⟨467, true, (53077/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 15, 7, 64, 34, 2], ⟨247, true, (34389/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [48, 5, 63, 8, 32, 85, 84], ⟨17, true, (70387/500000)⟩⟩, ⟨.polynomial 33, [76, 9], ⟨124, true, (176501/250000)⟩⟩, ⟨.polynomial 0, [90, 21, 4], ⟨34, true, (39021/100000)⟩⟩, ⟨.polynomial 34, [91, 85, 12], ⟨38, true, (43981/125000)⟩⟩, ⟨.polynomial 35, [91, 3, 69], ⟨14, true, (163387/500000)⟩⟩, ⟨.polynomial 36, [92, 11, 68], ⟨49, true, (340253/1000000)⟩⟩, ⟨.polynomial 48, [6, 55, 69], ⟨249, true, (6383/15625)⟩⟩]
def state21 : List Endpoint := [⟨249, true, (6383/15625)⟩, ⟨49, true, (340253/1000000)⟩, ⟨14, true, (163387/500000)⟩, ⟨38, true, (43981/125000)⟩, ⟨34, true, (39021/100000)⟩, ⟨124, true, (176501/250000)⟩, ⟨17, true, (70387/500000)⟩, ⟨247, true, (34389/200000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨249, true, (6383/15625)⟩, ⟨49, true, (340253/1000000)⟩, ⟨14, true, (163387/500000)⟩, ⟨38, true, (43981/125000)⟩, ⟨34, true, (39021/100000)⟩, ⟨124, true, (176501/250000)⟩, ⟨17, true, (70387/500000)⟩, ⟨146, false, (13439/25000)⟩, ⟨569, true, (54483/500000)⟩, ⟨679, true, (128289/1000000)⟩, ⟨468, true, (25469/250000)⟩, ⟨467, true, (53077/500000)⟩, ⟨129, true, (166067/500000)⟩, ⟨45, true, (305629/1000000)⟩, ⟨46, true, (5337/50000)⟩, ⟨25, true, (315547/1000000)⟩, ⟨469, false, (156473/250000)⟩, ⟨279, true, (143567/1000000)⟩, ⟨149, false, (13875849139/27500000000)⟩, ⟨345, false, (258552002549/500000000000)⟩, ⟨129, false, (1511728008239/2750000000000)⟩, ⟨128, false, (8937140619317/11000000000000)⟩, ⟨125, false, (99381480921/125000000000)⟩, ⟨124, false, (849589/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨13, false, (35645495433/62500000000)⟩, ⟨34, false, (50479431511/62500000000)⟩, ⟨29, false, (1365611375027/2750000000000)⟩, ⟨28, false, (1525442063177/2750000000000)⟩, ⟨24, false, (41581585477/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (150411/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (80420140059/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56388917751/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 18, 20, 26, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 39, [11, 31, 9], ⟨469, true, (327443/1000000)⟩⟩, ⟨.polynomial 3, [50, 47, 48, 6, 22], ⟨234, true, (112749/1000000)⟩⟩, ⟨.polynomial 5, [7, 44, 2, 46, 22], ⟨246, true, (3771/20000)⟩⟩, ⟨.polynomial 7, [7, 38, 16, 43, 22], ⟨48, true, (25029/200000)⟩⟩, ⟨.polynomial 8, [9, 39, 50, 41, 28], ⟨148, true, (115429/1000000)⟩⟩, ⟨.polynomial 40, [10, 16, 2, 38, 12], ⟨247, true, (172037/1000000)⟩⟩, ⟨.polynomial 11, [11, 36, 18, 43, 28], ⟨149, true, (72709/500000)⟩⟩, ⟨.polynomial 12, [7, 37, 19, 41, 25], ⟨259, true, (13651/100000)⟩⟩]
def state22 : List Endpoint := [⟨259, true, (13651/100000)⟩, ⟨149, true, (72709/500000)⟩, ⟨247, true, (172037/1000000)⟩, ⟨148, true, (115429/1000000)⟩, ⟨48, true, (25029/200000)⟩, ⟨246, true, (3771/20000)⟩, ⟨234, true, (112749/1000000)⟩, ⟨469, true, (327443/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 13, [52, 9, 50, 10, 20, 22, 37], ⟨169, true, (146527/1000000)⟩⟩, ⟨.polynomial 41, [19, 69, 59, 14, 5, 53, 30], ⟨46, true, (106799/1000000)⟩⟩, ⟨.polynomial 17, [0, 22, 9, 70, 11, 54, 33], ⟨69, true, (2871/25000)⟩⟩, ⟨.polynomial 42, [51, 70, 7, 59, 14, 8, 37], ⟨268, true, (107257/1000000)⟩⟩, ⟨.polynomial 43, [65, 29, 63, 24, 18, 54, 39], ⟨167, true, (28863/250000)⟩⟩, ⟨.polynomial 20, [28, 46, 58, 15, 71, 50, 36], ⟨57, true, (23941/200000)⟩⟩, ⟨.polynomial 24, [73, 3, 56], ⟨29, true, (7521/25000)⟩⟩, ⟨.polynomial 26, [70, 1, 51], ⟨45, true, (61141/200000)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (61141/200000)⟩, ⟨29, true, (7521/25000)⟩, ⟨57, true, (23941/200000)⟩, ⟨167, true, (28863/250000)⟩, ⟨268, true, (107257/1000000)⟩, ⟨69, true, (2871/25000)⟩, ⟨46, true, (106799/1000000)⟩, ⟨169, true, (146527/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 45, [10, 33, 47], ⟨249, true, (102151/250000)⟩⟩, ⟨.polynomial 29, [61, 59, 8], ⟨129, true, (332527/1000000)⟩⟩, ⟨.polynomial 46, [51, 29, 5], ⟨146, true, (157303/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 16, 9, 78, 22, 66, 59], ⟨368, true, (83179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 8, 70, 79, 75, 14, 52], ⟨467, true, (106251/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [46, 59, 74, 77, 17, 61, 16], ⟨468, true, (101899/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [46, 58, 67, 16, 7, 23, 76], ⟨79, true, (77169/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [47, 59, 68, 17, 65, 22, 31], ⟨679, true, (128579/1000000)⟩⟩]
def state24 : List Endpoint := [⟨679, true, (128579/1000000)⟩, ⟨79, true, (77169/500000)⟩, ⟨468, true, (101899/1000000)⟩, ⟨467, true, (106251/1000000)⟩, ⟨368, true, (83179/500000)⟩, ⟨146, true, (157303/500000)⟩, ⟨129, true, (332527/1000000)⟩, ⟨249, true, (102151/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [47, 5, 68, 21, 16, 58, 54], ⟨569, true, (109111/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [45, 16, 67, 69, 30, 8], ⟨246, true, (94283/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [46, 17, 68, 70, 24, 67, 65], ⟨346, true, (5953/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [47, 18, 69, 71, 50, 20], ⟨146, false, (268763/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 15, 7, 61, 33, 2], ⟨247, true, (86089/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [45, 5, 60, 8, 31, 82, 81], ⟨17, true, (4407/31250)⟩⟩, ⟨.polynomial 33, [73, 9], ⟨124, true, (706101/1000000)⟩⟩, ⟨.polynomial 0, [87, 21, 4], ⟨34, true, (78059/200000)⟩⟩]
def state25 : List Endpoint := [⟨34, true, (78059/200000)⟩, ⟨124, true, (706101/1000000)⟩, ⟨17, true, (4407/31250)⟩, ⟨247, true, (86089/500000)⟩, ⟨146, false, (268763/500000)⟩, ⟨346, true, (5953/31250)⟩, ⟨246, true, (94283/500000)⟩, ⟨569, true, (109111/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨34, true, (78059/200000)⟩, ⟨124, true, (706101/1000000)⟩, ⟨17, true, (4407/31250)⟩, ⟨247, true, (86089/500000)⟩, ⟨146, false, (268763/500000)⟩, ⟨569, true, (109111/1000000)⟩, ⟨679, true, (128579/1000000)⟩, ⟨79, true, (77169/500000)⟩, ⟨468, true, (101899/1000000)⟩, ⟨467, true, (106251/1000000)⟩, ⟨368, true, (83179/500000)⟩, ⟨129, true, (332527/1000000)⟩, ⟨45, true, (61141/200000)⟩, ⟨46, true, (106799/1000000)⟩, ⟨25, true, (315547/1000000)⟩, ⟨469, false, (156473/250000)⟩, ⟨279, true, (143567/1000000)⟩, ⟨149, false, (13875849139/27500000000)⟩, ⟨345, false, (258552002549/500000000000)⟩, ⟨129, false, (1511728008239/2750000000000)⟩, ⟨128, false, (8937140619317/11000000000000)⟩, ⟨125, false, (99381480921/125000000000)⟩, ⟨124, false, (849589/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨13, false, (35645495433/62500000000)⟩, ⟨34, false, (50479431511/62500000000)⟩, ⟨29, false, (1365611375027/2750000000000)⟩, ⟨28, false, (1525442063177/2750000000000)⟩, ⟨24, false, (41581585477/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (150411/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (80420140059/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56388917751/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 16, 22, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [55, 49, 10], ⟨38, true, (176179/500000)⟩⟩, ⟨.polynomial 35, [55, 3, 33], ⟨14, true, (20439/62500)⟩⟩, ⟨.polynomial 36, [56, 9, 32], ⟨49, true, (170169/500000)⟩⟩, ⟨.polynomial 48, [6, 19, 33], ⟨249, true, (81749/200000)⟩⟩, ⟨.polynomial 39, [13, 34, 10], ⟨469, true, (32783/100000)⟩⟩, ⟨.polynomial 3, [53, 50, 51, 6, 25], ⟨234, true, (2819/25000)⟩⟩, ⟨.polynomial 5, [7, 47, 2, 49, 25], ⟨246, true, (94303/500000)⟩⟩, ⟨.polynomial 7, [7, 41, 19, 46, 25], ⟨48, true, (62587/500000)⟩⟩]
def state26 : List Endpoint := [⟨48, true, (62587/500000)⟩, ⟨246, true, (94303/500000)⟩, ⟨234, true, (2819/25000)⟩, ⟨469, true, (32783/100000)⟩, ⟨249, true, (81749/200000)⟩, ⟨49, true, (170169/500000)⟩, ⟨14, true, (20439/62500)⟩, ⟨38, true, (176179/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 8, [9, 42, 53, 44, 31], ⟨148, true, (57721/500000)⟩⟩, ⟨.polynomial 40, [10, 18, 2, 41, 13], ⟨247, true, (43051/250000)⟩⟩, ⟨.polynomial 11, [11, 39, 21, 46, 31], ⟨149, true, (145503/1000000)⟩⟩, ⟨.polynomial 12, [7, 40, 22, 44, 28], ⟨259, true, (68313/500000)⟩⟩, ⟨.polynomial 13, [55, 9, 53, 10, 23, 25, 40], ⟨169, true, (73333/500000)⟩⟩, ⟨.polynomial 41, [21, 72, 62, 14, 5, 56, 33], ⟨46, true, (1669/15625)⟩⟩, ⟨.polynomial 17, [0, 25, 9, 73, 11, 57, 36], ⟨69, true, (28737/250000)⟩⟩, ⟨.polynomial 42, [54, 73, 7, 62, 14, 8, 40], ⟨268, true, (107403/1000000)⟩⟩]
def state27 : List Endpoint := [⟨268, true, (107403/1000000)⟩, ⟨69, true, (28737/250000)⟩, ⟨46, true, (1669/15625)⟩, ⟨169, true, (73333/500000)⟩, ⟨259, true, (68313/500000)⟩, ⟨149, true, (145503/1000000)⟩, ⟨247, true, (43051/250000)⟩, ⟨148, true, (57721/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 43, [68, 32, 66, 27, 18, 57, 42], ⟨167, true, (115573/1000000)⟩⟩, ⟨.polynomial 20, [31, 49, 61, 15, 74, 53, 39], ⟨57, true, (29933/250000)⟩⟩, ⟨.polynomial 24, [76, 3, 59], ⟨29, true, (75237/250000)⟩⟩, ⟨.polynomial 26, [73, 1, 54], ⟨45, true, (76433/250000)⟩⟩, ⟨.polynomial 45, [10, 36, 50], ⟨249, true, (408771/1000000)⟩⟩, ⟨.polynomial 29, [64, 62, 8], ⟨129, true, (166333/500000)⟩⟩, ⟨.polynomial 46, [54, 31, 5], ⟨146, true, (39353/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [51, 16, 9, 81, 22, 69, 62], ⟨368, true, (41631/250000)⟩⟩]
def state28 : List Endpoint := [⟨368, true, (41631/250000)⟩, ⟨146, true, (39353/125000)⟩, ⟨129, true, (166333/500000)⟩, ⟨249, true, (408771/1000000)⟩, ⟨45, true, (76433/250000)⟩, ⟨29, true, (75237/250000)⟩, ⟨57, true, (29933/250000)⟩, ⟨167, true, (115573/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [51, 8, 73, 82, 78, 14, 55], ⟨467, true, (106279/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [49, 62, 77, 80, 17, 64, 16], ⟨468, true, (20381/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [49, 61, 70, 16, 7, 23, 79], ⟨79, true, (38591/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [50, 62, 71, 17, 68, 22, 32], ⟨679, true, (128671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 5, 71, 21, 16, 61, 57], ⟨569, true, (54583/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [48, 16, 70, 72, 30, 8], ⟨246, true, (18861/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [49, 17, 71, 73, 24, 70, 68], ⟨346, true, (190503/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [50, 18, 72, 74, 53, 20], ⟨146, false, (537511/1000000)⟩⟩]
def state29 : List Endpoint := [⟨146, false, (537511/1000000)⟩, ⟨346, true, (190503/1000000)⟩, ⟨246, true, (18861/100000)⟩, ⟨569, true, (54583/500000)⟩, ⟨679, true, (128671/1000000)⟩, ⟨79, true, (38591/250000)⟩, ⟨468, true, (20381/200000)⟩, ⟨467, true, (106279/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 15, 7, 64, 33, 2], ⟨247, true, (86123/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [48, 5, 63, 8, 31, 85, 84], ⟨17, true, (14111/100000)⟩⟩, ⟨.polynomial 33, [76, 9], ⟨124, true, (706129/1000000)⟩⟩, ⟨.polynomial 0, [90, 21, 4], ⟨34, true, (390319/1000000)⟩⟩, ⟨.polynomial 34, [91, 85, 12], ⟨38, true, (88131/250000)⟩⟩, ⟨.polynomial 35, [91, 3, 69], ⟨14, true, (32711/100000)⟩⟩, ⟨.polynomial 36, [92, 11, 68], ⟨49, true, (85091/250000)⟩⟩, ⟨.polynomial 48, [6, 55, 69], ⟨249, true, (408813/1000000)⟩⟩]
def state30 : List Endpoint := [⟨249, true, (408813/1000000)⟩, ⟨49, true, (85091/250000)⟩, ⟨14, true, (32711/100000)⟩, ⟨38, true, (88131/250000)⟩, ⟨34, true, (390319/1000000)⟩, ⟨124, true, (706129/1000000)⟩, ⟨17, true, (14111/100000)⟩, ⟨247, true, (86123/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨249, true, (408813/1000000)⟩, ⟨49, true, (85091/250000)⟩, ⟨14, true, (32711/100000)⟩, ⟨38, true, (88131/250000)⟩, ⟨34, true, (390319/1000000)⟩, ⟨124, true, (706129/1000000)⟩, ⟨17, true, (14111/100000)⟩, ⟨146, false, (537511/1000000)⟩, ⟨569, true, (54583/500000)⟩, ⟨679, true, (128671/1000000)⟩, ⟨468, true, (20381/200000)⟩, ⟨467, true, (106279/1000000)⟩, ⟨129, true, (166333/500000)⟩, ⟨45, true, (76433/250000)⟩, ⟨46, true, (1669/15625)⟩, ⟨25, true, (315547/1000000)⟩, ⟨469, false, (156473/250000)⟩, ⟨279, true, (143567/1000000)⟩, ⟨149, false, (13875849139/27500000000)⟩, ⟨345, false, (258552002549/500000000000)⟩, ⟨129, false, (1511728008239/2750000000000)⟩, ⟨128, false, (8937140619317/11000000000000)⟩, ⟨125, false, (99381480921/125000000000)⟩, ⟨124, false, (849589/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨13, false, (35645495433/62500000000)⟩, ⟨34, false, (50479431511/62500000000)⟩, ⟨29, false, (1365611375027/2750000000000)⟩, ⟨28, false, (1525442063177/2750000000000)⟩, ⟨24, false, (41581585477/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (150411/1000000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (80420140059/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56388917751/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 14, 15, 18, 20, 26, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 39, [11, 31, 9], ⟨469, true, (6559/20000)⟩⟩, ⟨.polynomial 3, [50, 47, 48, 6, 22], ⟨234, true, (112763/1000000)⟩⟩, ⟨.polynomial 5, [7, 44, 2, 46, 22], ⟨246, true, (94311/500000)⟩⟩, ⟨.polynomial 7, [7, 38, 16, 43, 22], ⟨48, true, (125183/1000000)⟩⟩, ⟨.polynomial 8, [9, 39, 50, 41, 28], ⟨148, true, (57723/500000)⟩⟩, ⟨.polynomial 40, [10, 16, 2, 38, 12], ⟨247, true, (86127/500000)⟩⟩, ⟨.polynomial 11, [11, 36, 18, 43, 28], ⟨149, true, (145533/1000000)⟩⟩, ⟨.polynomial 12, [7, 37, 19, 41, 25], ⟨259, true, (17083/125000)⟩⟩]
def state31 : List Endpoint := [⟨259, true, (17083/125000)⟩, ⟨149, true, (145533/1000000)⟩, ⟨247, true, (86127/500000)⟩, ⟨148, true, (57723/500000)⟩, ⟨48, true, (125183/1000000)⟩, ⟨246, true, (94311/500000)⟩, ⟨234, true, (112763/1000000)⟩, ⟨469, true, (6559/20000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 13, [52, 9, 50, 10, 20, 22, 37], ⟨169, true, (146713/1000000)⟩⟩, ⟨.polynomial 41, [19, 69, 59, 14, 5, 53, 30], ⟨46, true, (106821/1000000)⟩⟩, ⟨.polynomial 17, [0, 22, 9, 70, 11, 54, 33], ⟨69, true, (114983/1000000)⟩⟩, ⟨.polynomial 42, [51, 70, 7, 59, 14, 8, 37], ⟨268, true, (2149/20000)⟩⟩, ⟨.polynomial 43, [65, 29, 63, 24, 18, 54, 39], ⟨167, true, (23123/200000)⟩⟩, ⟨.polynomial 20, [28, 46, 58, 15, 71, 50, 36], ⟨57, true, (59871/500000)⟩⟩, ⟨.polynomial 24, [73, 3, 56], ⟨29, true, (300983/1000000)⟩⟩, ⟨.polynomial 26, [70, 1, 51], ⟨45, true, (152871/500000)⟩⟩]
def state32 : List Endpoint := [⟨45, true, (152871/500000)⟩, ⟨29, true, (300983/1000000)⟩, ⟨57, true, (59871/500000)⟩, ⟨167, true, (23123/200000)⟩, ⟨268, true, (2149/20000)⟩, ⟨69, true, (114983/1000000)⟩, ⟨46, true, (106821/1000000)⟩, ⟨169, true, (146713/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [10, 33, 47], ⟨249, true, (408821/1000000)⟩⟩, ⟨.polynomial 29, [61, 59, 8], ⟨129, true, (332713/1000000)⟩⟩, ⟨.polynomial 46, [51, 29, 5], ⟨146, true, (157447/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 16, 9, 78, 22, 66, 59], ⟨368, true, (83289/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 8, 70, 79, 75, 14, 52], ⟨467, true, (106287/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [46, 59, 74, 77, 17, 61, 16], ⟨468, true, (25477/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [46, 58, 67, 16, 7, 23, 76], ⟨79, true, (38593/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [47, 59, 68, 17, 65, 22, 31], ⟨679, true, (64351/500000)⟩⟩]
def state33 : List Endpoint := [⟨679, true, (64351/500000)⟩, ⟨79, true, (38593/250000)⟩, ⟨468, true, (25477/250000)⟩, ⟨467, true, (106287/1000000)⟩, ⟨368, true, (83289/500000)⟩, ⟨146, true, (157447/500000)⟩, ⟨129, true, (332713/1000000)⟩, ⟨249, true, (408821/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [47, 5, 68, 21, 16, 58, 54], ⟨569, true, (109183/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [45, 16, 67, 69, 30, 8], ⟨246, true, (11789/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [46, 17, 68, 70, 24, 67, 65], ⟨346, true, (38101/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [47, 18, 69, 71, 50, 20], ⟨146, false, (268753/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 15, 7, 61, 33, 2], ⟨247, true, (86133/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [45, 5, 60, 8, 31, 82, 81], ⟨17, true, (141139/1000000)⟩⟩, ⟨.polynomial 33, [73, 9], ⟨124, true, (706137/1000000)⟩⟩, ⟨.polynomial 0, [87, 21, 4], ⟨34, true, (195163/500000)⟩⟩]
def state34 : List Endpoint := [⟨34, true, (195163/500000)⟩, ⟨124, true, (706137/1000000)⟩, ⟨17, true, (141139/1000000)⟩, ⟨247, true, (86133/500000)⟩, ⟨146, false, (268753/500000)⟩, ⟨346, true, (38101/200000)⟩, ⟨246, true, (11789/62500)⟩, ⟨569, true, (109183/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨34, true, (195163/500000)⟩, ⟨124, true, (706137/1000000)⟩, ⟨17, true, (141139/1000000)⟩, ⟨247, true, (86133/500000)⟩, ⟨146, false, (268753/500000)⟩, ⟨569, true, (109183/1000000)⟩, ⟨679, true, (64351/500000)⟩, ⟨79, true, (38593/250000)⟩, ⟨468, true, (25477/250000)⟩, ⟨467, true, (106287/1000000)⟩, ⟨368, true, (83289/500000)⟩, ⟨129, true, (332713/1000000)⟩, ⟨45, true, (152871/500000)⟩, ⟨46, true, (106821/1000000)⟩, ⟨25, true, (315547/1000000)⟩, ⟨469, false, (156473/250000)⟩, ⟨279, true, (143567/1000000)⟩, ⟨149, false, (13875849139/27500000000)⟩, ⟨345, false, (258552002549/500000000000)⟩, ⟨129, false, (1511728008239/2750000000000)⟩, ⟨128, false, (8937140619317/11000000000000)⟩, ⟨125, false, (99381480921/125000000000)⟩, ⟨124, false, (849589/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨34, false, (50479431511/62500000000)⟩, ⟨29, false, (1365611375027/2750000000000)⟩, ⟨28, false, (1525442063177/2750000000000)⟩, ⟨24, false, (41581585477/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (150411/1000000)⟩, ⟨349, true, (80420140059/343750000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (56388917751/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 14, 16, 22, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 34, [53, 47, 10], ⟨38, true, (176289/500000)⟩⟩, ⟨.polynomial 35, [53, 3, 32], ⟨14, true, (327139/1000000)⟩⟩, ⟨.polynomial 36, [54, 9, 31], ⟨49, true, (85093/250000)⟩⟩, ⟨.polynomial 48, [6, 19, 32], ⟨249, true, (408833/1000000)⟩⟩, ⟨.polynomial 39, [13, 33, 10], ⟨469, true, (327989/1000000)⟩⟩, ⟨.polynomial 3, [51, 48, 49, 6, 25], ⟨234, true, (28191/250000)⟩⟩, ⟨.polynomial 5, [7, 45, 2, 47, 25], ⟨246, true, (188627/1000000)⟩⟩, ⟨.polynomial 7, [7, 40, 19, 44, 25], ⟨48, true, (62593/500000)⟩⟩]
def state35 : List Endpoint := [⟨48, true, (62593/500000)⟩, ⟨246, true, (188627/1000000)⟩, ⟨234, true, (28191/250000)⟩, ⟨469, true, (327989/1000000)⟩, ⟨249, true, (408833/1000000)⟩, ⟨49, true, (85093/250000)⟩, ⟨14, true, (327139/1000000)⟩, ⟨38, true, (176289/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 40, [9, 17, 1, 39, 12], ⟨247, true, (43067/250000)⟩⟩, ⟨.polynomial 11, [10, 37, 20, 44, 30], ⟨149, true, (145543/1000000)⟩⟩, ⟨.polynomial 12, [6, 38, 21, 42, 27], ⟨259, true, (34169/250000)⟩⟩, ⟨.polynomial 13, [52, 8, 50, 9, 22, 24, 38], ⟨169, true, (18341/125000)⟩⟩, ⟨.polynomial 41, [20, 69, 59, 13, 4, 53, 32], ⟨46, true, (106823/1000000)⟩⟩, ⟨.polynomial 17, [0, 24, 8, 70, 10, 54, 35], ⟨69, true, (22999/200000)⟩⟩, ⟨.polynomial 42, [51, 70, 6, 59, 13, 7, 38], ⟨268, true, (21493/200000)⟩⟩, ⟨.polynomial 43, [65, 31, 63, 26, 17, 54, 40], ⟨167, true, (115629/1000000)⟩⟩]
def state36 : List Endpoint := [⟨167, true, (115629/1000000)⟩, ⟨268, true, (21493/200000)⟩, ⟨69, true, (22999/200000)⟩, ⟨46, true, (106823/1000000)⟩, ⟨169, true, (18341/125000)⟩, ⟨259, true, (34169/250000)⟩, ⟨149, true, (145543/1000000)⟩, ⟨247, true, (43067/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 20, [30, 47, 58, 14, 71, 51, 38], ⟨57, true, (23949/200000)⟩⟩, ⟨.polynomial 24, [73, 3, 56], ⟨29, true, (60199/200000)⟩⟩, ⟨.polynomial 26, [70, 1, 52], ⟨45, true, (61149/200000)⟩⟩, ⟨.polynomial 29, [60, 58, 7], ⟨129, true, (41591/125000)⟩⟩, ⟨.polynomial 46, [51, 29, 4], ⟨146, true, (78729/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 14, 8, 77, 20, 65, 58], ⟨368, true, (33319/200000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 7, 69, 78, 74, 13, 52], ⟨467, true, (106289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [46, 57, 65, 14, 5, 20, 74], ⟨79, true, (247/1600)⟩⟩]
def state37 : List Endpoint := [⟨79, true, (247/1600)⟩, ⟨467, true, (106289/1000000)⟩, ⟨368, true, (33319/200000)⟩, ⟨146, true, (78729/250000)⟩, ⟨129, true, (41591/125000)⟩, ⟨45, true, (61149/200000)⟩, ⟨29, true, (60199/200000)⟩, ⟨57, true, (23949/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [47, 58, 66, 15, 63, 19, 29], ⟨679, true, (16089/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [47, 4, 66, 18, 14, 57, 53], ⟨569, true, (109189/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [45, 14, 65, 67, 20, 64, 62], ⟨346, true, (95253/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [46, 15, 66, 68, 49, 17], ⟨146, false, (107501/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 12, 5, 59, 29, 21], ⟨247, true, (172271/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [44, 4, 58, 6, 27, 79, 78], ⟨17, true, (141149/1000000)⟩⟩, ⟨.polynomial 33, [70, 7], ⟨124, true, (706139/1000000)⟩⟩, ⟨.polynomial 0, [84, 18, 4], ⟨34, true, (390329/1000000)⟩⟩]
def state38 : List Endpoint := [⟨34, true, (390329/1000000)⟩, ⟨124, true, (706139/1000000)⟩, ⟨17, true, (141149/1000000)⟩, ⟨247, true, (172271/1000000)⟩, ⟨146, false, (107501/200000)⟩, ⟨346, true, (95253/500000)⟩, ⟨569, true, (109189/1000000)⟩, ⟨679, true, (16089/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨34, true, (390329/1000000)⟩, ⟨124, true, (706139/1000000)⟩, ⟨17, true, (141149/1000000)⟩, ⟨247, true, (172271/1000000)⟩, ⟨146, false, (107501/200000)⟩, ⟨569, true, (109189/1000000)⟩, ⟨679, true, (16089/125000)⟩, ⟨79, true, (247/1600)⟩, ⟨467, true, (106289/1000000)⟩, ⟨368, true, (33319/200000)⟩, ⟨129, true, (41591/125000)⟩, ⟨45, true, (61149/200000)⟩, ⟨46, true, (106823/1000000)⟩, ⟨469, false, (156473/250000)⟩, ⟨279, true, (143567/1000000)⟩, ⟨345, false, (258552002549/500000000000)⟩, ⟨129, false, (1511728008239/2750000000000)⟩, ⟨124, false, (849589/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨34, false, (50479431511/62500000000)⟩, ⟨29, false, (1365611375027/2750000000000)⟩, ⟨28, false, (1525442063177/2750000000000)⟩, ⟨24, false, (41581585477/62500000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 19, 47, 48, 50, 51, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 69, 71, 72, 73, 74, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 34, [42, 36, 9], ⟨38, true, (70519/200000)⟩⟩, ⟨.polynomial 35, [42, 3, 27], ⟨14, true, (327149/1000000)⟩⟩, ⟨.polynomial 36, [43, 9, 26], ⟨49, true, (2723/8000)⟩⟩, ⟨.polynomial 48, [6, 17, 27], ⟨249, true, (204419/500000)⟩⟩, ⟨.polynomial 39, [12, 28, 10], ⟨469, true, (328001/1000000)⟩⟩, ⟨.polynomial 5, [6, 35, 1, 37, 21], ⟨246, true, (47157/250000)⟩⟩, ⟨.polynomial 7, [6, 33, 17, 35, 21], ⟨48, true, (125187/1000000)⟩⟩, ⟨.polynomial 40, [8, 15, 1, 33, 11], ⟨247, true, (10767/62500)⟩⟩]
def state39 : List Endpoint := [⟨247, true, (10767/62500)⟩, ⟨48, true, (125187/1000000)⟩, ⟨246, true, (47157/250000)⟩, ⟨469, true, (328001/1000000)⟩, ⟨249, true, (204419/500000)⟩, ⟨49, true, (2723/8000)⟩, ⟨14, true, (327149/1000000)⟩, ⟨38, true, (70519/200000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 13, [40, 5, 38, 6, 18, 20, 30], ⟨169, true, (146733/1000000)⟩⟩, ⟨.polynomial 17, [21, 19, 4, 54, 6, 41, 26], ⟨69, true, (114999/1000000)⟩⟩, ⟨.polynomial 42, [39, 54, 3, 45, 9, 4, 29], ⟨268, true, (10747/100000)⟩⟩, ⟨.polynomial 24, [55, 1, 41], ⟨29, true, (300999/1000000)⟩⟩, ⟨.polynomial 29, [44, 42, 3], ⟨129, true, (332733/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [35, 7, 25, 57, 12, 47, 42], ⟨368, true, (833/5000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [35, 3, 50, 58, 55, 6, 39], ⟨467, true, (10629/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [33, 43, 48, 7, 3, 12, 55], ⟨79, true, (19297/125000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (19297/125000)⟩, ⟨467, true, (10629/100000)⟩, ⟨368, true, (833/5000)⟩, ⟨129, true, (332733/1000000)⟩, ⟨29, true, (300999/1000000)⟩, ⟨268, true, (10747/100000)⟩, ⟨69, true, (114999/1000000)⟩, ⟨169, true, (146733/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [34, 44, 49, 8, 46, 11, 21], ⟨679, true, (25743/200000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [30, 0, 41, 2, 15, 56, 55], ⟨17, true, (4411/31250)⟩⟩, ⟨.polynomial 33, [49, 3], ⟨124, true, (35307/50000)⟩⟩, ⟨.polynomial 34, [61, 55, 5], ⟨38, true, (1763/5000)⟩⟩, ⟨.polynomial 35, [61, 2, 46], ⟨14, true, (20447/62500)⟩⟩, ⟨.polynomial 36, [62, 5, 45], ⟨49, true, (42547/125000)⟩⟩, ⟨.polynomial 13, [54, 0, 52, 1, 9, 34, 44], ⟨169, true, (29347/200000)⟩⟩, ⟨.polynomial 43, [62, 37, 60, 10, 5, 53, 43], ⟨167, true, (23127/200000)⟩⟩]
def state41 : List Endpoint := [⟨167, true, (23127/200000)⟩, ⟨169, true, (29347/200000)⟩, ⟨49, true, (42547/125000)⟩, ⟨14, true, (20447/62500)⟩, ⟨38, true, (1763/5000)⟩, ⟨124, true, (35307/50000)⟩, ⟨17, true, (4411/31250)⟩, ⟨679, true, (25743/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨167, true, (23127/200000)⟩, ⟨169, true, (29347/200000)⟩, ⟨14, true, (20447/62500)⟩, ⟨38, true, (1763/5000)⟩, ⟨124, true, (35307/50000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 3, 4, 5, 47, 49, 50, 53, 54, 55, 56, 57, 60, 66, 67, 69] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 49, [11, 10, 0], ⟨127, true, (60327/200000)⟩⟩, ⟨.polynomial 29, [12, 10, 2], ⟨129, true, (66547/200000)⟩⟩]
def state42 : List Endpoint := [⟨129, true, (66547/200000)⟩, ⟨127, true, (60327/200000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-1763/5000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-20447/62500),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-35307/50000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-66547/200000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-60327/200000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[5]),(-1,[3])]
def factor16 : Polynomial := [(1,[2]),(-1,[4])]
def factor17 : Polynomial := [(1,[3, 10]), (-1,[1, 3]), ((-93/250),[])]
def factor18 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor24 : Polynomial := [(1,[6]), (-1,[1])]
def factor25 : Polynomial := [(-1,[7]), (1,[0])]
def factor26 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,7,9) [6] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[8, 13]), (-1,[9, 12]), (1,[0, 12]), ((-449/1000),[])]
def factor29 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (1763/5000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((1763/5000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (20447/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((20447/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (35307/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((35307/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (66547/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((66547/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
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
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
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
  · have he := hb (⟨127, true, (60327/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((60327/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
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
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.depth_factors.1
    have hExtra := mul_nonneg (sub_nonneg.mpr (p.square 2).2.1) (p.square 2).2.2.1
    change 0 ≤ (1-(X 2).1)*(X 2).2 at hExtra
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he,hExtra]
  · have he := p.projected_budgets.2.t4
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation27.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation27.rel.index facts true).getD [] = (CoordinateRelation27.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.rel.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,7,9) [6] false (by decide +kernel)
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
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((29167/125000),(20019/40000)), ((77069/500000),(371079/1000000)), ((586897/1000000),(841757/1000000)), ((231097/500000),(826321/1000000)), ((22329/40000),(841757/1000000)), ((630859/1000000),(826321/1000000)), ((1479/8000),(371079/1000000)), ((29167/125000),(435861/1000000)), ((83749/200000),(168469/200000)), ((54549/125000),(368353/500000)), ((101797/125000),1), ((120079/500000),(31657/55000)), ((306289/1000000),(31657/55000)), ((874277/1000000),1)]

def box0 : Box := [((189753/1000000),(522437/1000000)), ((8809/62500),(100909/250000)), ((558749/1000000),(106989/125000)), ((86059/200000),(849589/1000000)), ((469467/1000000),(216087/250000)), ((609049/1000000),(849589/1000000)), ((85031/500000),(100909/250000)), ((189753/1000000),(462583/1000000)), ((186559/500000),(220/251)), ((392809/1000000),(191829/250000)), ((193561/250000),1), ((25519/125000),(31657/55000)), ((287223/1000000),(31657/55000)), ((808649/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(8809/62500)⟩, ⟨1,11,true,(25519/125000)⟩, ⟨2,0,false,(526803/1000000)⟩, ⟨3,0,false,(522437/1000000)⟩, ⟨4,5,true,(609049/1000000)⟩, ⟨5,12,true,(287223/1000000)⟩, ⟨6,2,false,(106989/125000)⟩, ⟨6,10,true,(193561/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((189753/1000000),(522437/1000000)), ((8809/62500),(100909/250000)), ((558749/1000000),(106989/125000)), ((86059/200000),(849589/1000000)), ((32819/62500),(216087/250000)), ((609049/1000000),(838857/1000000)), ((176051/1000000),(77633/200000)), ((52231/250000),(450889/1000000)), ((186559/500000),(220/251)), ((392809/1000000),(11801/15625)), ((193561/250000),1), ((25519/125000),(31657/55000)), ((287223/1000000),(31657/55000)), ((846557/1000000),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(32819/62500)⟩, ⟨7,5,false,(838857/1000000)⟩, ⟨7,13,true,(846557/1000000)⟩, ⟨8,9,false,(11801/15625)⟩, ⟨9,7,true,(52231/250000)⟩, ⟨10,7,false,(450889/1000000)⟩, ⟨11,6,true,(176051/1000000)⟩, ⟨12,6,false,(77633/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((189753/1000000),(522437/1000000)), ((8809/62500),(100909/250000)), ((558749/1000000),(213369/250000)), ((433033/1000000),(835763/1000000)), ((32819/62500),(213369/250000)), ((609049/1000000),(838857/1000000)), ((176051/1000000),(77633/200000)), ((52231/250000),(450889/1000000)), ((76969/200000),(220/251)), ((392809/1000000),(11801/15625)), ((193561/250000),1), ((25519/125000),(31657/55000)), ((287223/1000000),(31657/55000)), ((846557/1000000),1)]
def cutGroup2 : List Cut := [⟨13,8,true,(373623/1000000)⟩, ⟨14,8,true,(76969/200000)⟩, ⟨15,3,false,(838857/1000000)⟩, ⟨16,4,false,(106989/125000)⟩, ⟨17,3,true,(433033/1000000)⟩, ⟨18,2,false,(213369/250000)⟩, ⟨19,4,false,(213369/250000)⟩, ⟨20,3,false,(835763/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((52231/250000),(522437/1000000)), ((3599/25000),(77633/200000)), ((28661/50000),(213369/250000)), ((434559/1000000),(835763/1000000)), ((32819/62500),(213369/250000)), ((609049/1000000),(835763/1000000)), ((176051/1000000),(77633/200000)), ((52231/250000),(450889/1000000)), ((393851/1000000),(220/251)), ((20599/50000),(11801/15625)), ((193561/250000),1), ((25519/125000),(31657/55000)), ((287223/1000000),(31657/55000)), ((846557/1000000),1)]
def cutGroup3 : List Cut := [⟨21,5,false,(835763/1000000)⟩, ⟨22,1,true,(3599/25000)⟩, ⟨23,9,true,(20599/50000)⟩, ⟨24,1,false,(77633/200000)⟩, ⟨25,0,true,(52231/250000)⟩, ⟨26,3,true,(434559/1000000)⟩, ⟨27,2,true,(28661/50000)⟩, ⟨28,8,true,(393851/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((52231/250000),(508611/1000000)), ((148363/1000000),(77633/200000)), ((28661/50000),(211861/250000)), ((444061/1000000),(835763/1000000)), ((32819/62500),(213369/250000)), ((623903/1000000),(835763/1000000)), ((176051/1000000),(77633/200000)), ((52231/250000),(450889/1000000)), ((393851/1000000),(220/251)), ((20599/50000),(11801/15625)), ((193561/250000),1), ((226151/1000000),(31657/55000)), ((299321/1000000),(31657/55000)), ((846557/1000000),1)]
def cutGroup4 : List Cut := [⟨0,1,true,(148363/1000000)⟩, ⟨1,11,true,(226151/1000000)⟩, ⟨2,0,false,(101773/200000)⟩, ⟨3,0,false,(508611/1000000)⟩, ⟨4,5,true,(623903/1000000)⟩, ⟨5,12,true,(299321/1000000)⟩, ⟨6,2,false,(211861/250000)⟩, ⟨6,3,true,(444061/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((52231/250000),(508611/1000000)), ((148363/1000000),(77633/200000)), ((28661/50000),(211861/250000)), ((444061/1000000),(835763/1000000)), ((546597/1000000),(213369/250000)), ((623903/1000000),(832177/1000000)), ((176051/1000000),(77633/200000)), ((222969/1000000),(441607/1000000)), ((393851/1000000),(6871/8000)), ((20599/50000),(742257/1000000)), ((399989/500000),1), ((226151/1000000),(31657/55000)), ((299321/1000000),(31657/55000)), ((864769/1000000),1)]
def cutGroup5 : List Cut := [⟨6,10,true,(399989/500000)⟩, ⟨7,4,true,(546597/1000000)⟩, ⟨7,5,false,(832177/1000000)⟩, ⟨7,13,true,(864769/1000000)⟩, ⟨29,8,false,(6871/8000)⟩, ⟨8,9,false,(742257/1000000)⟩, ⟨9,7,true,(222969/1000000)⟩, ⟨10,7,false,(441607/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((52231/250000),(508611/1000000)), ((148363/1000000),(77633/200000)), ((28661/50000),(423271/500000)), ((444061/1000000),(830051/1000000)), ((546597/1000000),(423271/500000)), ((623903/1000000),(832177/1000000)), ((181387/1000000),(37793/100000)), ((222969/1000000),(441607/1000000)), ((405427/1000000),(6871/8000)), ((20599/50000),(742257/1000000)), ((399989/500000),1), ((226151/1000000),(31657/55000)), ((299321/1000000),(31657/55000)), ((864769/1000000),1)]
def cutGroup6 : List Cut := [⟨11,6,true,(181387/1000000)⟩, ⟨12,6,false,(37793/100000)⟩, ⟨14,8,true,(405427/1000000)⟩, ⟨15,3,false,(832177/1000000)⟩, ⟨16,4,false,(211861/250000)⟩, ⟨18,2,false,(423271/500000)⟩, ⟨19,4,false,(423271/500000)⟩, ⟨20,3,false,(830051/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((222969/1000000),(508611/1000000)), ((153191/1000000),(37793/100000)), ((11623/20000),(423271/500000)), ((444061/1000000),(830051/1000000)), ((546597/1000000),(423271/500000)), ((623903/1000000),(830051/1000000)), ((181387/1000000),(37793/100000)), ((222969/1000000),(441607/1000000)), ((408179/1000000),(6871/8000)), ((17041/40000),(742257/1000000)), ((399989/500000),1), ((226151/1000000),(31657/55000)), ((299321/1000000),(31657/55000)), ((864769/1000000),1)]
def cutGroup7 : List Cut := [⟨21,5,false,(830051/1000000)⟩, ⟨22,1,true,(149727/1000000)⟩, ⟨23,9,true,(17041/40000)⟩, ⟨24,1,false,(37793/100000)⟩, ⟨25,0,true,(222969/1000000)⟩, ⟨27,2,true,(11623/20000)⟩, ⟨28,8,true,(408179/1000000)⟩, ⟨0,1,true,(153191/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((222969/1000000),(20019/40000)), ((153191/1000000),(37793/100000)), ((11623/20000),(168469/200000)), ((231097/500000),(830051/1000000)), ((22329/40000),(423271/500000)), ((630859/1000000),(830051/1000000)), ((181387/1000000),(37793/100000)), ((222969/1000000),(441607/1000000)), ((408179/1000000),(6871/8000)), ((17041/40000),(742257/1000000)), ((101797/125000),1), ((120079/500000),(31657/55000)), ((306289/1000000),(31657/55000)), ((864769/1000000),1)]
def cutGroup8 : List Cut := [⟨1,11,true,(120079/500000)⟩, ⟨2,0,false,(20019/40000)⟩, ⟨4,5,true,(630859/1000000)⟩, ⟨5,12,true,(306289/1000000)⟩, ⟨6,2,false,(168469/200000)⟩, ⟨6,3,true,(231097/500000)⟩, ⟨6,10,true,(101797/125000)⟩, ⟨7,4,true,(22329/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((222969/1000000),(20019/40000)), ((153191/1000000),(37793/100000)), ((11623/20000),(168469/200000)), ((231097/500000),(830051/1000000)), ((22329/40000),(423271/500000)), ((630859/1000000),(827859/1000000)), ((1479/8000),(371079/1000000)), ((29167/125000),(435861/1000000)), ((408179/1000000),(168469/200000)), ((17041/40000),(368353/500000)), ((101797/125000),1), ((120079/500000),(31657/55000)), ((306289/1000000),(31657/55000)), ((874277/1000000),1)]
def cutGroup9 : List Cut := [⟨7,5,false,(827859/1000000)⟩, ⟨7,13,true,(874277/1000000)⟩, ⟨29,8,false,(168469/200000)⟩, ⟨8,9,false,(368353/500000)⟩, ⟨9,7,true,(29167/125000)⟩, ⟨10,7,false,(435861/1000000)⟩, ⟨11,6,true,(1479/8000)⟩, ⟨12,6,false,(371079/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((222969/1000000),(20019/40000)), ((77069/500000),(37793/100000)), ((11623/20000),(841757/1000000)), ((231097/500000),(826321/1000000)), ((22329/40000),(841757/1000000)), ((630859/1000000),(826321/1000000)), ((1479/8000),(371079/1000000)), ((29167/125000),(435861/1000000)), ((83749/200000),(168469/200000)), ((17041/40000),(368353/500000)), ((101797/125000),1), ((120079/500000),(31657/55000)), ((306289/1000000),(31657/55000)), ((874277/1000000),1)]
def cutGroup10 : List Cut := [⟨14,8,true,(83749/200000)⟩, ⟨15,3,false,(827859/1000000)⟩, ⟨16,4,false,(168469/200000)⟩, ⟨18,2,false,(841757/1000000)⟩, ⟨19,4,false,(841757/1000000)⟩, ⟨20,3,false,(826321/1000000)⟩, ⟨21,5,false,(826321/1000000)⟩, ⟨22,1,true,(77069/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨23,9,true,(54549/125000)⟩, ⟨24,1,false,(371079/1000000)⟩, ⟨25,0,true,(29167/125000)⟩, ⟨27,2,true,(586897/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  exact coordinate_bounds p hbox hs hstate42


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRpppmm
