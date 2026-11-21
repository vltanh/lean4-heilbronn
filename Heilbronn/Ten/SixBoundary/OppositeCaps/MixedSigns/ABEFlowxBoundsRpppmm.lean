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

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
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

def seeds : List Endpoint := [⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨189, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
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

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [44, 40, 42, 41, 2], ⟨234, true, (107811/1000000)⟩⟩, ⟨.polynomial 1, [42, 32, 40, 36, 2], ⟨246, true, (157213/1000000)⟩⟩, ⟨.polynomial 2, [64, 24, 53, 43, 9], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 3, [44, 27, 43, 29, 9], ⟨148, true, (22037/200000)⟩⟩, ⟨.polynomial 4, [45, 21, 38, 30, 7], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 5, [40, 55, 36, 58, 39, 57, 17], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 6, [47, 51, 2, 65, 46, 54, 8], ⟨46, true, (9941/100000)⟩⟩, ⟨.polynomial 7, [60, 43, 29, 68, 58, 45, 13], ⟨17, true, (112813/1000000)⟩⟩]
def state0 : List Endpoint := [⟨17, true, (112813/1000000)⟩, ⟨46, true, (9941/100000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨148, true, (22037/200000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨246, true, (157213/1000000)⟩, ⟨234, true, (107811/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [66, 3, 38, 61, 65, 30, 13], ⟨79, true, (96751/1000000)⟩⟩, ⟨.polynomial 9, [50, 24, 4, 45, 43, 34, 13], ⟨157, true, (57877/500000)⟩⟩, ⟨.polynomial 10, [69, 3, 8], ⟨24, true, (349623/1000000)⟩⟩, ⟨.polynomial 11, [62, 3, 33], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 12, [63, 3, 31], ⟨49, true, (282751/1000000)⟩⟩, ⟨.polynomial 13, [48, 44, 7], ⟨129, true, (298813/1000000)⟩⟩, ⟨.polynomial 14, [2, 22], ⟨15, true, (97267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [27, 13, 8, 74, 69, 57, 44], ⟨368, true, (135379/1000000)⟩⟩]
def state1 : List Endpoint := [⟨368, true, (135379/1000000)⟩, ⟨15, true, (97267/1000000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨49, true, (282751/1000000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨24, true, (349623/1000000)⟩, ⟨157, true, (57877/500000)⟩, ⟨79, true, (96751/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [26, 48, 61, 75, 67, 13, 36], ⟨467, true, (9739/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [27, 49, 62, 76, 64, 3, 30], ⟨169, true, (63127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [27, 2, 63, 73, 3, 46, 36], ⟨156, true, (162341/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [26, 41, 11, 70, 31, 30], ⟨27, false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [27, 42, 12, 71, 9, 61], ⟨247, true, (25779/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [27, 46, 57, 0, 78, 8, 70], ⟨79, true, (35911/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [28, 47, 58, 1, 8, 17, 39], ⟨179, true, (62051/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [29, 48, 59, 2, 54, 44, 39], ⟨679, true, (118069/1000000)⟩⟩]
def state2 : List Endpoint := [⟨679, true, (118069/1000000)⟩, ⟨179, true, (62051/500000)⟩, ⟨79, true, (35911/250000)⟩, ⟨247, true, (25779/200000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨156, true, (162341/1000000)⟩, ⟨169, true, (63127/500000)⟩, ⟨467, true, (9739/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [25, 6, 55, 59, 29, 19], ⟨146, false, (143549/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [26, 7, 56, 60, 29, 25], ⟨469, false, (343127/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [27, 8, 57, 61, 62, 16, 41], ⟨567, true, (24169/250000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [1, 3, 46, 10, 15, 75, 74], ⟨17, true, (128409/1000000)⟩⟩, ⟨.polynomial 15, [69, 29], ⟨249, true, (24029/62500)⟩⟩, ⟨.polynomial 16, [84, 74, 13], ⟨38, true, (321379/1000000)⟩⟩, ⟨.polynomial 17, [81, 2, 52], ⟨14, true, (314409/1000000)⟩⟩, ⟨.polynomial 18, [82, 9, 50], ⟨49, true, (82411/250000)⟩⟩]
def state3 : List Endpoint := [⟨49, true, (82411/250000)⟩, ⟨14, true, (314409/1000000)⟩, ⟨38, true, (321379/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨17, true, (128409/1000000)⟩, ⟨567, true, (24169/250000)⟩, ⟨469, false, (343127/500000)⟩, ⟨146, false, (143549/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨49, true, (82411/250000)⟩, ⟨14, true, (314409/1000000)⟩, ⟨38, true, (321379/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨567, true, (24169/250000)⟩, ⟨469, false, (343127/500000)⟩, ⟨146, false, (143549/250000)⟩, ⟨679, true, (118069/1000000)⟩, ⟨179, true, (62051/500000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨156, true, (162341/1000000)⟩, ⟨169, true, (63127/500000)⟩, ⟨467, true, (9739/100000)⟩, ⟨46, true, (9941/100000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 12, 13, 14, 15, 25, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 46, 47, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 67, 68, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 87, 88, 91, 92, 95] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 19, [46, 44, 10], ⟨125, true, (348341/1000000)⟩⟩, ⟨.polynomial 20, [45, 42, 12], ⟨129, true, (156127/500000)⟩⟩, ⟨.polynomial 21, [38, 14, 6], ⟨456, true, (143533/500000)⟩⟩, ⟨.polynomial 22, [36, 15, 30], ⟨146, true, (28339/100000)⟩⟩, ⟨.polynomial 23, [16, 35, 11], ⟨469, true, (308459/1000000)⟩⟩, ⟨.polynomial 1, [53, 46, 8, 49, 21], ⟨246, true, (174253/1000000)⟩⟩, ⟨.polynomial 24, [54, 18, 0, 39, 12], ⟨247, true, (145933/1000000)⟩⟩, ⟨.polynomial 4, [55, 36, 5, 44, 25], ⟨149, true, (30711/250000)⟩⟩]
def state4 : List Endpoint := [⟨149, true, (30711/250000)⟩, ⟨247, true, (145933/1000000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨469, true, (308459/1000000)⟩, ⟨146, true, (28339/100000)⟩, ⟨456, true, (143533/500000)⟩, ⟨129, true, (156127/500000)⟩, ⟨125, true, (348341/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [11, 37, 6, 42, 23], ⟨259, true, (28143/250000)⟩⟩, ⟨.polynomial 5, [53, 9, 50, 10, 7, 22, 35], ⟨169, true, (65897/500000)⟩⟩, ⟨.polynomial 26, [6, 55, 22, 9, 43, 56, 31], ⟨167, true, (99897/1000000)⟩⟩, ⟨.polynomial 27, [24, 9, 6, 72, 11, 55, 31], ⟨69, true, (1289/12500)⟩⟩, ⟨.polynomial 9, [60, 40, 4, 57, 10, 48, 31], ⟨157, true, (59901/500000)⟩⟩, ⟨.polynomial 28, [73, 1, 54], ⟨29, true, (1807/6250)⟩⟩, ⟨.polynomial 29, [58, 57, 3], ⟨127, true, (285897/1000000)⟩⟩, ⟨.polynomial 13, [59, 56, 5], ⟨129, true, (158897/500000)⟩⟩]
def state5 : List Endpoint := [⟨129, true, (158897/500000)⟩, ⟨127, true, (285897/1000000)⟩, ⟨29, true, (1807/6250)⟩, ⟨157, true, (59901/500000)⟩, ⟨69, true, (1289/12500)⟩, ⟨167, true, (99897/1000000)⟩, ⟨169, true, (65897/500000)⟩, ⟨259, true, (28143/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [49, 28, 5], ⟨146, true, (290287/1000000)⟩⟩, ⟨.polynomial 14, [18, 39], ⟨15, true, (12793/125000)⟩⟩, ⟨.polynomial 31, [15, 24], ⟨145, true, (125939/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [45, 13, 32, 79, 21, 68, 59], ⟨368, true, (75337/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 5,9, false⟩, [29, 63, 73, 80, 76, 11, 48], ⟨569, true, (6011/62500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [30, 64, 74, 81, 75, 5, 29], ⟨169, true, (67263/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 64, 74, 82, 79, 15, 54], ⟨467, true, (6347/62500)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [46, 3, 75, 81, 5, 62, 53], ⟨156, true, (165777/1000000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (165777/1000000)⟩, ⟨467, true, (6347/62500)⟩, ⟨169, true, (67263/500000)⟩, ⟨569, true, (6011/62500)⟩, ⟨368, true, (75337/500000)⟩, ⟨145, true, (125939/1000000)⟩, ⟨15, true, (12793/125000)⟩, ⟨146, true, (290287/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [45, 60, 69, 17, 10, 24, 80], ⟨79, true, (151329/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [46, 61, 70, 18, 9, 17, 54], ⟨179, true, (3183/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [47, 62, 71, 19, 67, 21, 5], ⟨679, true, (122711/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [47, 10, 71, 21, 18, 61, 56], ⟨569, true, (49741/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [48, 61, 13, 21, 19, 62, 57], ⟨579, true, (23769/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [45, 7, 70, 73, 49, 21], ⟨146, false, (286703/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [46, 8, 71, 74, 75, 17, 1], ⟨567, true, (19533/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 20, 8, 64, 79, 25], ⟨247, true, (151171/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (151171/1000000)⟩, ⟨567, true, (19533/200000)⟩, ⟨146, false, (286703/500000)⟩, ⟨579, true, (23769/250000)⟩, ⟨569, true, (49741/500000)⟩, ⟨679, true, (122711/1000000)⟩, ⟨179, true, (3183/25000)⟩, ⟨79, true, (151329/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [37, 5, 63, 9, 33, 87, 86], ⟨17, true, (13259/100000)⟩⟩, ⟨.polynomial 16, [91, 85, 13], ⟨38, true, (168337/500000)⟩⟩, ⟨.polynomial 17, [91, 1, 67], ⟨14, true, (31859/100000)⟩⟩, ⟨.polynomial 18, [92, 10, 66], ⟨49, true, (337329/1000000)⟩⟩, ⟨.polynomial 19, [82, 80, 12], ⟨125, true, (351777/1000000)⟩⟩, ⟨.polynomial 20, [81, 78, 15], ⟨129, true, (160263/500000)⟩⟩, ⟨.polynomial 21, [74, 15, 7], ⟨456, true, (292217/1000000)⟩⟩, ⟨.polynomial 22, [72, 16, 28], ⟨146, true, (294449/1000000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (294449/1000000)⟩, ⟨456, true, (292217/1000000)⟩, ⟨129, true, (160263/500000)⟩, ⟨125, true, (351777/1000000)⟩, ⟨49, true, (337329/1000000)⟩, ⟨14, true, (31859/100000)⟩, ⟨38, true, (168337/500000)⟩, ⟨17, true, (13259/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨146, true, (294449/1000000)⟩, ⟨456, true, (292217/1000000)⟩, ⟨129, true, (160263/500000)⟩, ⟨125, true, (351777/1000000)⟩, ⟨49, true, (337329/1000000)⟩, ⟨14, true, (31859/100000)⟩, ⟨38, true, (168337/500000)⟩, ⟨247, true, (151171/1000000)⟩, ⟨146, false, (286703/500000)⟩, ⟨579, true, (23769/250000)⟩, ⟨569, true, (49741/500000)⟩, ⟨679, true, (122711/1000000)⟩, ⟨179, true, (3183/25000)⟩, ⟨467, true, (6347/62500)⟩, ⟨145, true, (125939/1000000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨469, false, (343127/500000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨46, true, (9941/100000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 17, 21, 34, 43, 45, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 102] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 23, [13, 35, 11], ⟨469, true, (317263/1000000)⟩⟩, ⟨.polynomial 3, [52, 40, 51, 15, 28], ⟨148, true, (110513/1000000)⟩⟩, ⟨.polynomial 4, [53, 35, 4, 16, 26], ⟨149, true, (124991/1000000)⟩⟩, ⟨.polynomial 25, [19, 36, 5, 41, 24], ⟨259, true, (113909/1000000)⟩⟩, ⟨.polynomial 5, [51, 8, 48, 9, 6, 23, 36], ⟨169, true, (26917/200000)⟩⟩, ⟨.polynomial 6, [56, 60, 3, 67, 55, 63, 28], ⟨46, true, (49723/500000)⟩⟩, ⟨.polynomial 26, [6, 54, 19, 9, 43, 55, 33], ⟨167, true, (51997/500000)⟩⟩, ⟨.polynomial 9, [58, 16, 4, 55, 9, 47, 32], ⟨157, true, (122551/1000000)⟩⟩]
def state9 : List Endpoint := [⟨157, true, (122551/1000000)⟩, ⟨167, true, (51997/500000)⟩, ⟨46, true, (49723/500000)⟩, ⟨169, true, (26917/200000)⟩, ⟨259, true, (113909/1000000)⟩, ⟨149, true, (124991/1000000)⟩, ⟨148, true, (110513/1000000)⟩, ⟨469, true, (317263/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 29, [55, 54, 1], ⟨127, true, (144997/500000)⟩⟩, ⟨.polynomial 13, [56, 53, 4], ⟨129, true, (64117/200000)⟩⟩, ⟨.polynomial 30, [47, 23, 3], ⟨146, true, (149273/500000)⟩⟩, ⟨.polynomial 14, [16, 39], ⟨15, true, (20741/200000)⟩⟩, ⟨.polynomial 31, [13, 20], ⟨145, true, (5137/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [45, 28, 7, 75, 19, 65, 56], ⟨368, true, (154537/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [32, 60, 70, 76, 71, 4, 26], ⟨169, true, (135501/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 60, 70, 77, 74, 22, 51], ⟨467, true, (102399/1000000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (102399/1000000)⟩, ⟨169, true, (135501/1000000)⟩, ⟨368, true, (154537/1000000)⟩, ⟨145, true, (5137/40000)⟩, ⟨15, true, (20741/200000)⟩, ⟨146, true, (149273/500000)⟩, ⟨129, true, (64117/200000)⟩, ⟨127, true, (144997/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [45, 2, 71, 76, 4, 58, 50], ⟨156, true, (166699/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [44, 57, 65, 24, 7, 14, 50], ⟨179, true, (63993/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [45, 58, 66, 25, 62, 17, 28], ⟨679, true, (62323/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 8, 66, 34, 15, 57, 52], ⟨569, true, (100121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [46, 57, 11, 27, 52, 51], ⟨27, false, (572533/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [47, 58, 12, 28, 17, 59, 54], ⟨579, true, (47609/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [44, 7, 66, 69, 48, 19], ⟨146, false, (573059/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [45, 8, 67, 70, 71, 15, 1], ⟨567, true, (98133/1000000)⟩⟩]
def state11 : List Endpoint := [⟨567, true, (98133/1000000)⟩, ⟨146, false, (573059/1000000)⟩, ⟨579, true, (47609/500000)⟩, ⟨27, false, (572533/1000000)⟩, ⟨569, true, (100121/1000000)⟩, ⟨679, true, (62323/500000)⟩, ⟨179, true, (63993/500000)⟩, ⟨156, true, (166699/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 17, 8, 61, 75, 39], ⟨247, true, (4759/31250)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [42, 6, 60, 9, 30, 83, 82], ⟨17, true, (66987/500000)⟩⟩, ⟨.polynomial 16, [86, 81, 12], ⟨38, true, (340537/1000000)⟩⟩, ⟨.polynomial 17, [86, 1, 64], ⟨14, true, (159987/500000)⟩⟩, ⟨.polynomial 19, [77, 75, 11], ⟨125, true, (352699/1000000)⟩⟩, ⟨.polynomial 20, [76, 73, 14], ⟨129, true, (321501/1000000)⟩⟩, ⟨.polynomial 21, [70, 14, 6], ⟨456, true, (73383/250000)⟩⟩, ⟨.polynomial 22, [68, 15, 24], ⟨146, true, (299393/1000000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (299393/1000000)⟩, ⟨456, true, (73383/250000)⟩, ⟨129, true, (321501/1000000)⟩, ⟨125, true, (352699/1000000)⟩, ⟨14, true, (159987/500000)⟩, ⟨38, true, (340537/1000000)⟩, ⟨17, true, (66987/500000)⟩, ⟨247, true, (4759/31250)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨146, true, (299393/1000000)⟩, ⟨456, true, (73383/250000)⟩, ⟨129, true, (321501/1000000)⟩, ⟨125, true, (352699/1000000)⟩, ⟨14, true, (159987/500000)⟩, ⟨38, true, (340537/1000000)⟩, ⟨247, true, (4759/31250)⟩, ⟨146, false, (573059/1000000)⟩, ⟨579, true, (47609/500000)⟩, ⟨27, false, (572533/1000000)⟩, ⟨569, true, (100121/1000000)⟩, ⟨679, true, (62323/500000)⟩, ⟨179, true, (63993/500000)⟩, ⟨467, true, (102399/1000000)⟩, ⟨145, true, (5137/40000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨469, false, (343127/500000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 16, 19, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 23, [13, 33, 11], ⟨469, true, (64009/200000)⟩⟩, ⟨.polynomial 3, [50, 38, 49, 15, 26], ⟨148, true, (1732/15625)⟩⟩, ⟨.polynomial 4, [51, 33, 4, 16, 24], ⟨149, true, (126089/1000000)⟩⟩, ⟨.polynomial 25, [19, 34, 5, 39, 22], ⟨259, true, (57033/500000)⟩⟩, ⟨.polynomial 6, [53, 57, 2, 64, 52, 60, 25], ⟨46, true, (24871/250000)⟩⟩, ⟨.polynomial 26, [5, 51, 18, 8, 40, 52, 30], ⟨167, true, (105229/1000000)⟩⟩, ⟨.polynomial 9, [55, 14, 3, 52, 8, 44, 29], ⟨157, true, (30721/250000)⟩⟩, ⟨.polynomial 29, [52, 51, 1], ⟨127, true, (291229/1000000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (291229/1000000)⟩, ⟨157, true, (30721/250000)⟩, ⟨167, true, (105229/1000000)⟩, ⟨46, true, (24871/250000)⟩, ⟨259, true, (57033/500000)⟩, ⟨149, true, (126089/1000000)⟩, ⟨148, true, (1732/15625)⟩, ⟨469, true, (64009/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 30, [43, 21, 2], ⟨146, true, (75157/250000)⟩⟩, ⟨.polynomial 14, [13, 35], ⟨15, true, (20831/200000)⟩⟩, ⟨.polynomial 31, [11, 17], ⟨145, true, (64551/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [41, 26, 6, 71, 16, 61, 52], ⟨368, true, (155513/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [21, 56, 66, 72, 67, 14, 24], ⟨169, true, (135799/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [41, 56, 66, 73, 70, 19, 47], ⟨467, true, (102579/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [41, 2, 67, 72, 4, 54, 46], ⟨156, true, (167003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [40, 53, 61, 21, 17, 12, 46], ⟨179, true, (128257/1000000)⟩⟩]
def state14 : List Endpoint := [⟨179, true, (128257/1000000)⟩, ⟨156, true, (167003/1000000)⟩, ⟨467, true, (102579/1000000)⟩, ⟨169, true, (135799/1000000)⟩, ⟨368, true, (155513/1000000)⟩, ⟨145, true, (64551/500000)⟩, ⟨15, true, (20831/200000)⟩, ⟨146, true, (75157/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [41, 54, 62, 22, 58, 15, 26], ⟨679, true, (125173/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 8, 62, 32, 13, 53, 48], ⟨569, true, (4009/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [42, 53, 10, 24, 48, 47], ⟨27, false, (286103/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [43, 54, 11, 25, 15, 55, 50], ⟨579, true, (19047/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [40, 7, 62, 65, 44, 17], ⟨146, false, (572881/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [41, 8, 63, 66, 67, 14, 1], ⟨567, true, (98189/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 16, 8, 57, 71, 37], ⟨247, true, (76277/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [40, 6, 56, 9, 27, 79, 78], ⟨17, true, (84/625)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (84/625)⟩, ⟨247, true, (76277/500000)⟩, ⟨567, true, (98189/1000000)⟩, ⟨146, false, (572881/1000000)⟩, ⟨579, true, (19047/200000)⟩, ⟨27, false, (286103/500000)⟩, ⟨569, true, (4009/40000)⟩, ⟨679, true, (125173/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 16, [82, 77, 12], ⟨38, true, (341513/1000000)⟩⟩, ⟨.polynomial 17, [82, 1, 60], ⟨14, true, (801/2500)⟩⟩, ⟨.polynomial 19, [73, 71, 11], ⟨125, true, (353003/1000000)⟩⟩, ⟨.polynomial 20, [72, 69, 14], ⟨129, true, (321799/1000000)⟩⟩, ⟨.polynomial 21, [66, 14, 6], ⟨456, true, (36721/125000)⟩⟩, ⟨.polynomial 22, [64, 15, 23], ⟨146, true, (37601/125000)⟩⟩, ⟨.polynomial 23, [16, 63, 13], ⟨469, true, (20047/62500)⟩⟩, ⟨.polynomial 3, [80, 68, 79, 20, 56], ⟨148, true, (110939/1000000)⟩⟩]
def state16 : List Endpoint := [⟨148, true, (110939/1000000)⟩, ⟨469, true, (20047/62500)⟩, ⟨146, true, (37601/125000)⟩, ⟨456, true, (36721/125000)⟩, ⟨129, true, (321799/1000000)⟩, ⟨125, true, (353003/1000000)⟩, ⟨14, true, (801/2500)⟩, ⟨38, true, (341513/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 4, [81, 63, 4, 21, 54], ⟨149, true, (63197/500000)⟩⟩, ⟨.polynomial 25, [49, 64, 5, 69, 52], ⟨259, true, (57057/500000)⟩⟩, ⟨.polynomial 6, [83, 87, 2, 94, 82, 90, 55], ⟨46, true, (49747/500000)⟩⟩, ⟨.polynomial 26, [5, 81, 21, 8, 70, 82, 60], ⟨167, true, (105557/1000000)⟩⟩, ⟨.polynomial 9, [85, 16, 3, 82, 8, 74, 59], ⟨157, true, (122961/1000000)⟩⟩, ⟨.polynomial 29, [82, 81, 1], ⟨127, true, (291557/1000000)⟩⟩, ⟨.polynomial 30, [73, 24, 2], ⟨146, true, (18821/62500)⟩⟩, ⟨.polynomial 14, [13, 65], ⟨15, true, (52147/500000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (52147/500000)⟩, ⟨146, true, (18821/62500)⟩, ⟨127, true, (291557/1000000)⟩, ⟨157, true, (122961/1000000)⟩, ⟨167, true, (105557/1000000)⟩, ⟨46, true, (49747/500000)⟩, ⟨259, true, (57057/500000)⟩, ⟨149, true, (63197/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨15, true, (52147/500000)⟩, ⟨146, true, (18821/62500)⟩, ⟨127, true, (291557/1000000)⟩, ⟨157, true, (122961/1000000)⟩, ⟨167, true, (105557/1000000)⟩, ⟨46, true, (49747/500000)⟩, ⟨259, true, (57057/500000)⟩, ⟨149, true, (63197/500000)⟩, ⟨469, true, (20047/62500)⟩, ⟨456, true, (36721/125000)⟩, ⟨129, true, (321799/1000000)⟩, ⟨14, true, (801/2500)⟩, ⟨38, true, (341513/1000000)⟩, ⟨247, true, (76277/500000)⟩, ⟨146, false, (572881/1000000)⟩, ⟨27, false, (286103/500000)⟩, ⟨569, true, (4009/40000)⟩, ⟨179, true, (128257/1000000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨469, false, (343127/500000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 15, 17, 19, 21, 22, 24, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 31, [9, 14], ⟨145, true, (129257/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [34, 19, 6, 64, 13, 54, 45], ⟨368, true, (155759/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [17, 49, 59, 65, 60, 12, 19], ⟨169, true, (33979/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [34, 49, 59, 66, 63, 16, 40], ⟨467, true, (51311/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [34, 2, 60, 65, 4, 47, 39], ⟨156, true, (167097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [33, 46, 54, 18, 15, 12, 39], ⟨179, true, (128339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [34, 47, 55, 19, 51, 14, 22], ⟨679, true, (62647/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [34, 8, 55, 25, 13, 46, 41], ⟨569, true, (50127/500000)⟩⟩]
def state18 : List Endpoint := [⟨569, true, (50127/500000)⟩, ⟨679, true, (62647/500000)⟩, ⟨179, true, (128339/1000000)⟩, ⟨156, true, (167097/1000000)⟩, ⟨467, true, (51311/500000)⟩, ⟨169, true, (33979/250000)⟩, ⟨368, true, (155759/1000000)⟩, ⟨145, true, (129257/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [35, 46, 10, 21, 41, 40], ⟨27, false, (17879/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [36, 47, 11, 22, 15, 48, 43], ⟨579, true, (2381/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [33, 7, 55, 58, 37, 17], ⟨146, false, (17901/31250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [34, 8, 56, 59, 60, 14, 1], ⟨567, true, (49101/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 16, 8, 50, 64, 30], ⟨247, true, (152619/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [33, 6, 49, 9, 24, 72, 71], ⟨17, true, (134517/1000000)⟩⟩, ⟨.polynomial 16, [75, 70, 12], ⟨38, true, (341759/1000000)⟩⟩, ⟨.polynomial 17, [75, 1, 53], ⟨14, true, (320517/1000000)⟩⟩]
def state19 : List Endpoint := [⟨14, true, (320517/1000000)⟩, ⟨38, true, (341759/1000000)⟩, ⟨17, true, (134517/1000000)⟩, ⟨247, true, (152619/1000000)⟩, ⟨567, true, (49101/500000)⟩, ⟨146, false, (17901/31250)⟩, ⟨579, true, (2381/25000)⟩, ⟨27, false, (17879/31250)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 19, [66, 64, 11], ⟨125, true, (353097/1000000)⟩⟩, ⟨.polynomial 20, [65, 62, 14], ⟨129, true, (80479/250000)⟩⟩, ⟨.polynomial 21, [59, 14, 6], ⟨456, true, (4591/15625)⟩⟩, ⟨.polynomial 22, [57, 15, 23], ⟨146, true, (301179/1000000)⟩⟩, ⟨.polynomial 23, [16, 56, 13], ⟨469, true, (80229/250000)⟩⟩, ⟨.polynomial 3, [73, 61, 72, 20, 49], ⟨148, true, (1387/12500)⟩⟩, ⟨.polynomial 4, [74, 56, 4, 21, 47], ⟨149, true, (15809/125000)⟩⟩, ⟨.polynomial 25, [42, 57, 5, 62, 45], ⟨259, true, (114133/1000000)⟩⟩]
def state20 : List Endpoint := [⟨259, true, (114133/1000000)⟩, ⟨149, true, (15809/125000)⟩, ⟨148, true, (1387/12500)⟩, ⟨469, true, (80229/250000)⟩, ⟨146, true, (301179/1000000)⟩, ⟨456, true, (4591/15625)⟩, ⟨129, true, (80479/250000)⟩, ⟨125, true, (353097/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 6, [76, 80, 2, 87, 75, 83, 48], ⟨46, true, (12437/125000)⟩⟩, ⟨.polynomial 26, [5, 74, 21, 8, 63, 75, 53], ⟨167, true, (105643/1000000)⟩⟩, ⟨.polynomial 9, [78, 16, 3, 75, 8, 67, 52], ⟨157, true, (61493/500000)⟩⟩, ⟨.polynomial 29, [75, 74, 1], ⟨127, true, (291643/1000000)⟩⟩, ⟨.polynomial 30, [66, 24, 2], ⟨146, true, (60253/200000)⟩⟩, ⟨.polynomial 14, [13, 58], ⟨15, true, (26083/250000)⟩⟩, ⟨.polynomial 31, [11, 19], ⟨145, true, (8081/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [64, 49, 6, 94, 16, 84, 75], ⟨368, true, (155821/1000000)⟩⟩]
def state21 : List Endpoint := [⟨368, true, (155821/1000000)⟩, ⟨145, true, (8081/62500)⟩, ⟨15, true, (26083/250000)⟩, ⟨146, true, (60253/200000)⟩, ⟨127, true, (291643/1000000)⟩, ⟨157, true, (61493/500000)⟩, ⟨167, true, (105643/1000000)⟩, ⟨46, true, (12437/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨368, true, (155821/1000000)⟩, ⟨145, true, (8081/62500)⟩, ⟨15, true, (26083/250000)⟩, ⟨146, true, (60253/200000)⟩, ⟨127, true, (291643/1000000)⟩, ⟨157, true, (61493/500000)⟩, ⟨167, true, (105643/1000000)⟩, ⟨46, true, (12437/125000)⟩, ⟨259, true, (114133/1000000)⟩, ⟨149, true, (15809/125000)⟩, ⟨469, true, (80229/250000)⟩, ⟨129, true, (80479/250000)⟩, ⟨14, true, (320517/1000000)⟩, ⟨247, true, (152619/1000000)⟩, ⟨27, false, (17879/31250)⟩, ⟨569, true, (50127/500000)⟩, ⟨179, true, (128339/1000000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨249, true, (24029/62500)⟩, ⟨469, false, (343127/500000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨149, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 16, 19, 23, 24, 26, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [14, 46, 56, 62, 57, 11, 16], ⟨169, true, (67977/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [31, 46, 56, 63, 60, 14, 37], ⟨467, true, (12829/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [31, 2, 57, 62, 4, 44, 36], ⟨156, true, (167123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [30, 43, 51, 16, 14, 12, 36], ⟨179, true, (25673/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [31, 44, 52, 17, 48, 14, 19], ⟨679, true, (125323/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [31, 8, 52, 22, 13, 43, 38], ⟨569, true, (100263/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [32, 43, 10, 19, 38, 37], ⟨27, false, (572109/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [33, 44, 11, 20, 15, 45, 40], ⟨579, true, (47621/500000)⟩⟩]
def state22 : List Endpoint := [⟨579, true, (47621/500000)⟩, ⟨27, false, (572109/1000000)⟩, ⟨569, true, (100263/1000000)⟩, ⟨679, true, (125323/1000000)⟩, ⟨179, true, (25673/200000)⟩, ⟨156, true, (167123/1000000)⟩, ⟨467, true, (12829/125000)⟩, ⟨169, true, (67977/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [30, 7, 52, 55, 34, 17], ⟨146, false, (28641/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [31, 8, 53, 56, 57, 14, 1], ⟨567, true, (98207/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 16, 8, 47, 61, 27], ⟨247, true, (76317/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [30, 6, 46, 9, 23, 69, 68], ⟨17, true, (33637/250000)⟩⟩, ⟨.polynomial 16, [72, 67, 12], ⟨38, true, (341821/1000000)⟩⟩, ⟨.polynomial 17, [72, 1, 50], ⟨14, true, (80137/250000)⟩⟩, ⟨.polynomial 19, [63, 61, 11], ⟨125, true, (353123/1000000)⟩⟩, ⟨.polynomial 20, [62, 59, 14], ⟨129, true, (160977/500000)⟩⟩]
def state23 : List Endpoint := [⟨129, true, (160977/500000)⟩, ⟨125, true, (353123/1000000)⟩, ⟨14, true, (80137/250000)⟩, ⟨38, true, (341821/1000000)⟩, ⟨17, true, (33637/250000)⟩, ⟨247, true, (76317/500000)⟩, ⟨567, true, (98207/1000000)⟩, ⟨146, false, (28641/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 21, [56, 14, 6], ⟨456, true, (293839/1000000)⟩⟩, ⟨.polynomial 22, [54, 15, 23], ⟨146, true, (12051/40000)⟩⟩, ⟨.polynomial 23, [16, 53, 13], ⟨469, true, (64191/200000)⟩⟩, ⟨.polynomial 4, [70, 52, 3, 20, 43], ⟨149, true, (126493/1000000)⟩⟩, ⟨.polynomial 25, [38, 53, 4, 58, 41], ⟨259, true, (114139/1000000)⟩⟩, ⟨.polynomial 26, [3, 69, 19, 6, 58, 70, 48], ⟨167, true, (21133/200000)⟩⟩, ⟨.polynomial 9, [73, 14, 2, 70, 6, 62, 47], ⟨157, true, (61497/500000)⟩⟩, ⟨.polynomial 29, [70, 69, 1], ⟨127, true, (58333/200000)⟩⟩]
def state24 : List Endpoint := [⟨127, true, (58333/200000)⟩, ⟨157, true, (61497/500000)⟩, ⟨167, true, (21133/200000)⟩, ⟨259, true, (114139/1000000)⟩, ⟨149, true, (126493/1000000)⟩, ⟨469, true, (64191/200000)⟩, ⟨146, true, (12051/40000)⟩, ⟨456, true, (293839/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 30, [61, 22, 2], ⟨146, true, (301297/1000000)⟩⟩, ⟨.polynomial 14, [11, 53], ⟨15, true, (52171/500000)⟩⟩, ⟨.polynomial 31, [9, 17], ⟨145, true, (64653/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [59, 44, 34, 89, 14, 79, 70], ⟨368, true, (155837/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [21, 74, 84, 90, 85, 12, 24], ⟨169, true, (67983/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [59, 74, 84, 91, 88, 18, 65], ⟨467, true, (20527/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [59, 2, 85, 90, 4, 72, 64], ⟨156, true, (16713/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [58, 71, 79, 20, 15, 11, 64], ⟨179, true, (128373/1000000)⟩⟩]
def state25 : List Endpoint := [⟨179, true, (128373/1000000)⟩, ⟨156, true, (16713/100000)⟩, ⟨467, true, (20527/200000)⟩, ⟨169, true, (67983/500000)⟩, ⟨368, true, (155837/1000000)⟩, ⟨145, true, (64653/500000)⟩, ⟨15, true, (52171/500000)⟩, ⟨146, true, (301297/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨179, true, (128373/1000000)⟩, ⟨156, true, (16713/100000)⟩, ⟨467, true, (20527/200000)⟩, ⟨169, true, (67983/500000)⟩, ⟨368, true, (155837/1000000)⟩, ⟨145, true, (64653/500000)⟩, ⟨146, true, (301297/1000000)⟩, ⟨127, true, (58333/200000)⟩, ⟨157, true, (61497/500000)⟩, ⟨167, true, (21133/200000)⟩, ⟨259, true, (114139/1000000)⟩, ⟨149, true, (126493/1000000)⟩, ⟨469, true, (64191/200000)⟩, ⟨14, true, (80137/250000)⟩, ⟨247, true, (76317/500000)⟩, ⟨579, true, (47621/500000)⟩, ⟨569, true, (100263/1000000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 18, 21, 24, 26, 49, 51, 52, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [24, 37, 45, 14, 41, 12, 16], ⟨679, true, (125331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [24, 7, 45, 18, 11, 36, 31], ⟨569, true, (50133/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [25, 36, 9, 16, 31, 30], ⟨27, false, (114421/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [23, 6, 44, 47, 26, 14], ⟨146, false, (35801/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [24, 7, 45, 48, 49, 12, 19], ⟨567, true, (3069/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 14, 7, 39, 53, 22], ⟨247, true, (152639/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [24, 5, 38, 8, 19, 61, 60], ⟨17, true, (134557/1000000)⟩⟩, ⟨.polynomial 16, [64, 59, 11], ⟨38, true, (341837/1000000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (341837/1000000)⟩, ⟨17, true, (134557/1000000)⟩, ⟨247, true, (152639/1000000)⟩, ⟨567, true, (3069/31250)⟩, ⟨146, false, (35801/62500)⟩, ⟨27, false, (114421/200000)⟩, ⟨569, true, (50133/500000)⟩, ⟨679, true, (125331/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 17, [64, 1, 42], ⟨14, true, (320557/1000000)⟩⟩, ⟨.polynomial 19, [55, 53, 10], ⟨125, true, (35313/100000)⟩⟩, ⟨.polynomial 20, [54, 51, 13], ⟨129, true, (160983/500000)⟩⟩, ⟨.polynomial 22, [45, 13, 20], ⟨146, true, (3013/10000)⟩⟩, ⟨.polynomial 23, [14, 44, 11], ⟨469, true, (160483/500000)⟩⟩, ⟨.polynomial 3, [61, 49, 60, 18, 37], ⟨148, true, (110967/1000000)⟩⟩, ⟨.polynomial 4, [62, 44, 3, 19, 36], ⟨149, true, (63249/500000)⟩⟩, ⟨.polynomial 6, [63, 67, 1, 74, 62, 70, 36], ⟨46, true, (99497/1000000)⟩⟩]
def state27 : List Endpoint := [⟨46, true, (99497/1000000)⟩, ⟨149, true, (63249/500000)⟩, ⟨148, true, (110967/1000000)⟩, ⟨469, true, (160483/500000)⟩, ⟨146, true, (3013/10000)⟩, ⟨129, true, (160983/500000)⟩, ⟨125, true, (35313/100000)⟩, ⟨14, true, (320557/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 26, [4, 61, 18, 6, 50, 62, 40], ⟨167, true, (105671/1000000)⟩⟩, ⟨.polynomial 29, [61, 60, 0], ⟨127, true, (291671/1000000)⟩⟩, ⟨.polynomial 14, [9, 43], ⟨15, true, (20869/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 36, 3, 78, 11, 68, 59], ⟨368, true, (155841/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [17, 63, 73, 79, 74, 9, 20], ⟨169, true, (13597/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [48, 63, 73, 80, 77, 15, 54], ⟨467, true, (25659/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [48, 2, 74, 79, 3, 61, 53], ⟨156, true, (41783/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [47, 60, 68, 17, 12, 8, 53], ⟨179, true, (1027/8000)⟩⟩]
def state28 : List Endpoint := [⟨179, true, (1027/8000)⟩, ⟨156, true, (41783/250000)⟩, ⟨467, true, (25659/250000)⟩, ⟨169, true, (13597/100000)⟩, ⟨368, true, (155841/1000000)⟩, ⟨15, true, (20869/200000)⟩, ⟨127, true, (291671/1000000)⟩, ⟨167, true, (105671/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨179, true, (1027/8000)⟩, ⟨156, true, (41783/250000)⟩, ⟨467, true, (25659/250000)⟩, ⟨169, true, (13597/100000)⟩, ⟨368, true, (155841/1000000)⟩, ⟨127, true, (291671/1000000)⟩, ⟨167, true, (105671/1000000)⟩, ⟨46, true, (99497/1000000)⟩, ⟨149, true, (63249/500000)⟩, ⟨469, true, (160483/500000)⟩, ⟨14, true, (320557/1000000)⟩, ⟨247, true, (152639/1000000)⟩, ⟨567, true, (3069/31250)⟩, ⟨569, true, (50133/500000)⟩, ⟨246, true, (174253/1000000)⟩, ⟨469, false, (343127/500000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 15, 18, 19, 22, 41, 42, 43, 44, 46, 47, 48, 52, 53, 54, 56, 58, 61, 62, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [20, 26, 32, 11, 29, 9, 13], ⟨679, true, (125333/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [20, 26, 6, 12, 23, 22], ⟨27, false, (572103/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [19, 5, 31, 33, 21, 10], ⟨146, false, (114563/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [0, 9, 5, 28, 19, 40, 39], ⟨237, true, (129059/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [19, 3, 28, 6, 14, 45, 44], ⟨17, true, (134559/1000000)⟩⟩, ⟨.polynomial 16, [48, 43, 9], ⟨38, true, (341841/1000000)⟩⟩, ⟨.polynomial 17, [48, 1, 31], ⟨14, true, (320559/1000000)⟩⟩, ⟨.polynomial 19, [40, 38, 8], ⟨125, true, (88283/250000)⟩⟩]
def state29 : List Endpoint := [⟨125, true, (88283/250000)⟩, ⟨14, true, (320559/1000000)⟩, ⟨38, true, (341841/1000000)⟩, ⟨17, true, (134559/1000000)⟩, ⟨237, true, (129059/1000000)⟩, ⟨146, false, (114563/200000)⟩, ⟨27, false, (572103/1000000)⟩, ⟨679, true, (125333/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 20, [39, 37, 11], ⟨129, true, (32197/100000)⟩⟩, ⟨.polynomial 21, [35, 11, 21], ⟨456, true, (73461/250000)⟩⟩, ⟨.polynomial 22, [35, 12, 16], ⟨146, true, (301307/1000000)⟩⟩, ⟨.polynomial 26, [0, 43, 13, 3, 36, 44, 31], ⟨167, true, (105673/1000000)⟩⟩, ⟨.polynomial 29, [43, 42, 0], ⟨127, true, (291673/1000000)⟩⟩, ⟨.polynomial 31, [3, 10], ⟨145, true, (12931/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [36, 28, 21, 59, 8, 49, 42], ⟨368, true, (77921/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [13, 45, 54, 60, 55, 6, 15], ⟨169, true, (135971/1000000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (135971/1000000)⟩, ⟨368, true, (77921/500000)⟩, ⟨145, true, (12931/100000)⟩, ⟨127, true, (291673/1000000)⟩, ⟨167, true, (105673/1000000)⟩, ⟨146, true, (301307/1000000)⟩, ⟨456, true, (73461/250000)⟩, ⟨129, true, (32197/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨169, true, (135971/1000000)⟩, ⟨368, true, (77921/500000)⟩, ⟨145, true, (12931/100000)⟩, ⟨127, true, (291673/1000000)⟩, ⟨14, true, (320559/1000000)⟩, ⟨17, true, (134559/1000000)⟩, ⟨237, true, (129059/1000000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 9, 11, 12, 34, 39, 41, 43, 44, 45, 47, 48, 50, 52, 53, 54, 56, 58, 59, 60, 62] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 16, [21, 18, 1], ⟨38, true, (170921/500000)⟩⟩, ⟨.polynomial 20, [14, 13, 1], ⟨129, true, (321971/1000000)⟩⟩, ⟨.polynomial 4, [17, 10, 0, 4, 9], ⟨149, true, (126501/1000000)⟩⟩]
def state31 : List Endpoint := [⟨149, true, (126501/1000000)⟩, ⟨129, true, (321971/1000000)⟩, ⟨38, true, (170921/500000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[5]), (-1,[0]), ((-320559/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-126501/1000000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-129059/1000000),[])]
def factor9 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-134559/1000000),[])]
def factor10 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-291673/1000000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor18 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor19 : Polynomial := [(-1,[6]), (1,[1])]
def factor20 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor22 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-170921/500000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5]),(-1,[3])]
def factor28 : Polynomial := [(1,[2]),(-1,[4])]
def factor29 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]),(-1,[3])]
def factor36 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-321971/1000000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state31, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (320559/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((320559/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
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
  · have he := hb (⟨149, true, (126501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((126501/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨237, true, (129059/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((129059/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (134559/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((134559/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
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
  · have he := hb (⟨127, true, (291673/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((291673/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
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
  · have he := p.order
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (170921/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((170921/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have he := hb (⟨129, true, (321971/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((321971/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((6757/50000),(69353/125000)), ((189767/1000000),(552191/1000000)), ((542747/1000000),(86927/100000)), ((459127/1000000),(86927/100000)), ((90853/200000),(86927/100000)), ((546027/1000000),(874523/1000000)), ((189767/1000000),(29389/62500)), ((168383/1000000),(471651/1000000)), ((392823/1000000),(220/251)), ((371439/1000000),(156061/200000)), ((731107/1000000),1), ((159523/1000000),(31657/55000)), ((128099/1000000),(31657/55000)), ((716879/1000000),1)]

def box0 : Box := [((31/251),(17373/31250)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((231721/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(558181/1000000)⟩, ⟨0,5,true,(441819/1000000)⟩, ⟨1,0,false,(17373/31250)⟩, ⟨1,5,true,(13877/31250)⟩, ⟨2,1,false,(558181/1000000)⟩, ⟨2,2,true,(441819/1000000)⟩, ⟨3,5,true,(231721/500000)⟩, ⟨4,10,true,(39161/62500)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(17373/31250)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((231721/500000),(220/251)), ((31/251),(161721/250000)), ((31/251),(95129/200000)), ((1787/10000),(220/251)), ((34279/200000),(156699/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((20161/31250),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(567481/1000000)⟩, ⟨6,13,true,(20161/31250)⟩, ⟨7,6,false,(161721/250000)⟩, ⟨7,7,false,(161721/250000)⟩, ⟨8,9,true,(34279/200000)⟩, ⟨9,8,true,(1787/10000)⟩, ⟨10,9,false,(156699/200000)⟩, ⟨11,7,false,(95129/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(17373/31250)), ((162587/1000000),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((231721/500000),(220/251)), ((162587/1000000),(236729/500000)), ((31/251),(95129/200000)), ((365643/1000000),(220/251)), ((163281/500000),(156699/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((20161/31250),1)]
def cutGroup2 : List Cut := [⟨12,6,true,(162587/1000000)⟩, ⟨13,6,false,(236729/500000)⟩, ⟨14,8,true,(121941/500000)⟩, ⟨15,9,true,(289893/1000000)⟩, ⟨16,8,true,(151869/500000)⟩, ⟨17,8,true,(365643/1000000)⟩, ⟨18,9,true,(163281/500000)⟩, ⟨19,1,true,(162587/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((130269/1000000),(17373/31250)), ((162587/1000000),(558181/1000000)), ((267589/500000),(435471/500000)), ((17769/40000),(220/251)), ((23343/55000),(220/251)), ((267589/500000),(220/251)), ((162587/1000000),(236729/500000)), ((31/251),(95129/200000)), ((365643/1000000),(220/251)), ((163281/500000),(156699/200000)), ((144791/200000),1), ((155893/1000000),(31657/55000)), ((124627/1000000),(31657/55000)), ((20161/31250),1)]
def cutGroup3 : List Cut := [⟨20,3,true,(17769/40000)⟩, ⟨21,2,true,(267589/500000)⟩, ⟨21,5,true,(267589/500000)⟩, ⟨22,0,true,(130269/1000000)⟩, ⟨23,11,true,(155893/1000000)⟩, ⟨24,12,true,(124627/1000000)⟩, ⟨4,2,false,(435471/500000)⟩, ⟨4,10,true,(144791/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((130269/1000000),(17373/31250)), ((162587/1000000),(558181/1000000)), ((267589/500000),(435471/500000)), ((17769/40000),(220/251)), ((23343/55000),(220/251)), ((267589/500000),(219077/250000)), ((22637/125000),(473399/1000000)), ((166233/1000000),(236119/500000)), ((365643/1000000),(220/251)), ((163281/500000),(48967/62500)), ((144791/200000),1), ((155893/1000000),(31657/55000)), ((124627/1000000),(31657/55000)), ((353687/500000),1)]
def cutGroup4 : List Cut := [⟨6,5,false,(219077/250000)⟩, ⟨6,13,true,(353687/500000)⟩, ⟨25,7,true,(13129/100000)⟩, ⟨10,9,false,(48967/62500)⟩, ⟨26,7,true,(166233/1000000)⟩, ⟨11,7,false,(236119/500000)⟩, ⟨12,6,true,(22637/125000)⟩, ⟨13,6,false,(473399/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((13129/100000),(17373/31250)), ((162587/1000000),(558181/1000000)), ((267589/500000),(217727/250000)), ((17769/40000),(875383/1000000)), ((23343/55000),(217727/250000)), ((267589/500000),(875383/1000000)), ((22637/125000),(473399/1000000)), ((166233/1000000),(236119/500000)), ((365643/1000000),(220/251)), ((21129/62500),(48967/62500)), ((144791/200000),1), ((155893/1000000),(31657/55000)), ((124627/1000000),(31657/55000)), ((353687/500000),1)]
def cutGroup5 : List Cut := [⟨15,9,true,(21129/62500)⟩, ⟨27,3,false,(219077/250000)⟩, ⟨28,4,false,(435471/500000)⟩, ⟨29,0,true,(13129/100000)⟩, ⟨30,2,false,(217727/250000)⟩, ⟨31,4,false,(217727/250000)⟩, ⟨32,3,false,(875383/1000000)⟩, ⟨33,5,false,(875383/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((13129/100000),(17373/31250)), ((22637/125000),(558181/1000000)), ((540079/1000000),(217727/250000)), ((90853/200000),(217727/250000)), ((17769/40000),(217727/250000)), ((267589/500000),(875383/1000000)), ((22637/125000),(473399/1000000)), ((166233/1000000),(236119/500000)), ((48019/125000),(220/251)), ((369289/1000000),(48967/62500)), ((144791/200000),1), ((155893/1000000),(31657/55000)), ((15623/125000),(31657/55000)), ((353687/500000),1)]
def cutGroup6 : List Cut := [⟨34,12,true,(15623/125000)⟩, ⟨17,8,true,(48019/125000)⟩, ⟨18,9,true,(369289/1000000)⟩, ⟨19,1,true,(22637/125000)⟩, ⟨35,3,false,(217727/250000)⟩, ⟨35,4,true,(17769/40000)⟩, ⟨20,3,true,(90853/200000)⟩, ⟨21,2,true,(540079/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((134819/1000000),(69353/125000)), ((22637/125000),(552191/1000000)), ((540079/1000000),(217727/250000)), ((90853/200000),(217727/250000)), ((17769/40000),(217727/250000)), ((271427/500000),(875383/1000000)), ((22637/125000),(473399/1000000)), ((166233/1000000),(236119/500000)), ((48019/125000),(220/251)), ((369289/1000000),(48967/62500)), ((144791/200000),1), ((159523/1000000),(31657/55000)), ((128099/1000000),(31657/55000)), ((353687/500000),1)]
def cutGroup7 : List Cut := [⟨21,5,true,(271427/500000)⟩, ⟨22,0,true,(134819/1000000)⟩, ⟨23,11,true,(159523/1000000)⟩, ⟨0,0,false,(138757/250000)⟩, ⟨1,0,false,(69353/125000)⟩, ⟨24,12,true,(125579/1000000)⟩, ⟨2,1,false,(552191/1000000)⟩, ⟨36,12,true,(128099/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((134819/1000000),(69353/125000)), ((22637/125000),(552191/1000000)), ((540079/1000000),(86927/100000)), ((90853/200000),(217727/250000)), ((17769/40000),(217727/250000)), ((271427/500000),(2187/2500)), ((189767/1000000),(473399/1000000)), ((168383/1000000),(471651/1000000)), ((48019/125000),(220/251)), ((369289/1000000),(156061/200000)), ((731107/1000000),1), ((159523/1000000),(31657/55000)), ((128099/1000000),(31657/55000)), ((716879/1000000),1)]
def cutGroup8 : List Cut := [⟨4,2,false,(86927/100000)⟩, ⟨4,10,true,(731107/1000000)⟩, ⟨6,5,false,(2187/2500)⟩, ⟨6,13,true,(716879/1000000)⟩, ⟨10,9,false,(156061/200000)⟩, ⟨26,7,true,(168383/1000000)⟩, ⟨11,7,false,(471651/1000000)⟩, ⟨12,6,true,(189767/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((6757/50000),(69353/125000)), ((189767/1000000),(552191/1000000)), ((540079/1000000),(86927/100000)), ((90853/200000),(86927/100000)), ((17769/40000),(86927/100000)), ((271427/500000),(874523/1000000)), ((189767/1000000),(29389/62500)), ((168383/1000000),(471651/1000000)), ((392823/1000000),(220/251)), ((371439/1000000),(156061/200000)), ((731107/1000000),1), ((159523/1000000),(31657/55000)), ((128099/1000000),(31657/55000)), ((716879/1000000),1)]
def cutGroup9 : List Cut := [⟨13,6,false,(29389/62500)⟩, ⟨28,4,false,(86927/100000)⟩, ⟨29,0,true,(6757/50000)⟩, ⟨33,5,false,(874523/1000000)⟩, ⟨17,8,true,(392823/1000000)⟩, ⟨18,9,true,(371439/1000000)⟩, ⟨19,1,true,(189767/1000000)⟩, ⟨35,3,false,(86927/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨35,4,true,(90853/200000)⟩, ⟨20,3,true,(459127/1000000)⟩, ⟨21,2,true,(542747/1000000)⟩, ⟨21,5,true,(546027/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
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

def facts : List SFact := [Bracket.fact (9,2,7) true, Bracket.fact (0,8,7) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (5,6,2) true, Bracket.fact (4,6,0) false, Bracket.fact (7,2,8) true, Bracket.fact (3,6,9) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-29268274601/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((916242232457/11000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-13146858277/200000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((38650423219/550000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-15395188109/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-20945959/625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (4,1,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-498129675267/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,6,9) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-599100460319/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (5,6,8) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((10702743919/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (6,8,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (5,6,2) true) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (1,6,8) true) :: tb9
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨0, .hull 4, .central false, .hull 3, false, false⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht9 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (25199553/50000000)⟩, ⟨145, false, (529512563/1000000000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (26708387407/50000000000)⟩, ⟨129, false, (6299114893377/11000000000000)⟩, ⟨128, false, (8995732116249/11000000000000)⟩, ⟨125, false, (829483878317/1000000000000)⟩, ⟨249, false, (21595978559/25000000000)⟩, ⟨124, false, (873526153949/1000000000000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨123, false, (594241002069/1000000000000)⟩, ⟨14, false, (739383/1000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (39384685217/68750000000)⟩, ⟨13, false, (64272346041/100000000000)⟩, ⟨34, false, (41408123721/50000000000)⟩, ⟨28, false, (389321817761/687500000000)⟩, ⟨12, false, (408280638153/1000000000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1251445959487/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25572650809/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (232683727957/500000000000)⟩, ⟨349, true, (62853385519/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (470487437/1000000000)⟩, ⟨345, true, (13073/100000)⟩, ⟨279, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (167095024723/500000000000)⟩, ⟨249, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (137193287401/550000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (30853441427/62500000000)⟩, ⟨34, true, (310982972289/1000000000000)⟩, ⟨29, true, (279/1000)⟩, ⟨28, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (25199553/50000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((25199553/50000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (529512563/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((529512563/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,5) true (26708387407/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((26708387407/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (6299114893377/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((6299114893377/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (8995732116249/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((8995732116249/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (829483878317/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((829483878317/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (21595978559/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((21595978559/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (873526153949/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((873526153949/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (344397413377/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((344397413377/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (594241002069/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((594241002069/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (739383/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((739383/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (39384685217/68750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((39384685217/68750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (64272346041/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((64272346041/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (41408123721/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((41408123721/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (389321817761/687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((389321817761/687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (408280638153/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((408280638153/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (1251445959487/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-1251445959487/5500000000000))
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
    floor_seed hs (4,5,1) true (25572650809/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-25572650809/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (232683727957/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-232683727957/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (62853385519/275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-62853385519/275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (470487437/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-470487437/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (13073/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-13073/100000))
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
    floor_seed hs (2,5,1) true (167095024723/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-167095024723/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (137193287401/550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-137193287401/550000000000))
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
    floor_seed hs (0,3,5) true (30853441427/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-30853441427/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (310982972289/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-310982972289/1000000000000))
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨2,0,4,1,8⟩
def clause : Clause := [[(1,[24, 128]), (-1,[12, 248]), (-1,[28, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,5,8,9⟩
def clause : Clause := [[(1,[125, 189]), (-1,[128, 159]), (-1,[129, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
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
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 2 6 0 3 4 8
def clause : Clause := [[(1,[34, 268]), (-1,[348, 26]), (-1,[48, 236]), (-1,[38, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 5 7 0 2 4 9
def clause : Clause := [[(-1,[24, 579]), (1,[249, 57]), (-1,[49, 257]), (-1,[29, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (4,5,9,1,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,6) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [67, 53, 65, 58, 13], ⟨56, true, (24127/200000)⟩⟩, ⟨.polynomial 1, [74, 48, 71, 49, 19], ⟨128, true, (9161/31250)⟩⟩, ⟨.polynomial 2, [54, 49, 52, 50, 7], ⟨234, true, (2213/20000)⟩⟩, ⟨.polynomial 3, [51, 41, 49, 45, 7], ⟨246, true, (79009/500000)⟩⟩, ⟨.polynomial 4, [79, 29, 64, 52, 15], ⟨247, true, (7649/62500)⟩⟩, ⟨.polynomial 5, [73, 33, 68, 39, 8], ⟨48, true, (102717/1000000)⟩⟩, ⟨.polynomial 6, [54, 34, 53, 36, 15], ⟨148, true, (55483/500000)⟩⟩, ⟨.polynomial 7, [56, 26, 52, 34, 8], ⟨259, true, (6731/62500)⟩⟩]
def state0 : List Endpoint := [⟨259, true, (6731/62500)⟩, ⟨148, true, (55483/500000)⟩, ⟨48, true, (102717/1000000)⟩, ⟨247, true, (7649/62500)⟩, ⟨246, true, (79009/500000)⟩, ⟨234, true, (2213/20000)⟩, ⟨128, true, (9161/31250)⟩, ⟨56, true, (24127/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [44, 27, 40, 35, 9], ⟨359, true, (52347/500000)⟩⟩, ⟨.polynomial 9, [75, 28, 64, 41, 11], ⟨15, true, (100327/1000000)⟩⟩, ⟨.polynomial 10, [58, 29, 51, 40, 16], ⟨149, true, (120817/1000000)⟩⟩, ⟨.polynomial 11, [9, 30, 52, 31, 17], ⟨189, true, (547/5000)⟩⟩, ⟨.polynomial 12, [54, 71, 50, 74, 53, 73, 30], ⟨169, true, (112813/1000000)⟩⟩, ⟨.polynomial 13, [61, 66, 6, 85, 60, 69, 18], ⟨46, true, (102117/1000000)⟩⟩, ⟨.polynomial 14, [76, 57, 39, 88, 74, 59, 23], ⟨17, true, (60231/500000)⟩⟩, ⟨.polynomial 15, [41, 58, 39, 60, 40, 59, 24], ⟨167, true, (23837/250000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (23837/250000)⟩, ⟨17, true, (60231/500000)⟩, ⟨46, true, (102117/1000000)⟩, ⟨169, true, (112813/1000000)⟩, ⟨189, true, (547/5000)⟩, ⟨149, true, (120817/1000000)⟩, ⟨15, true, (100327/1000000)⟩, ⟨359, true, (52347/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [90, 41, 59, 78, 87, 46, 24], ⟨57, true, (50123/500000)⟩⟩, ⟨.polynomial 17, [88, 6, 54, 79, 86, 42, 25], ⟨79, true, (19599/200000)⟩⟩, ⟨.polynomial 18, [90, 4, 14], ⟨24, true, (70627/200000)⟩⟩, ⟨.polynomial 19, [91, 18, 63], ⟨25, true, (61327/200000)⟩⟩, ⟨.polynomial 20, [80, 3, 49], ⟨45, true, (143123/500000)⟩⟩, ⟨.polynomial 21, [81, 6, 46], ⟨14, true, (153231/500000)⟩⟩, ⟨.polynomial 22, [82, 4, 43], ⟨49, true, (56799/200000)⟩⟩, ⟨.polynomial 23, [65, 63, 7], ⟨127, true, (70337/250000)⟩⟩]
def state2 : List Endpoint := [⟨127, true, (70337/250000)⟩, ⟨49, true, (56799/200000)⟩, ⟨14, true, (153231/500000)⟩, ⟨45, true, (143123/500000)⟩, ⟨25, true, (61327/200000)⟩, ⟨24, true, (70627/200000)⟩, ⟨79, true, (19599/200000)⟩, ⟨57, true, (50123/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [66, 62, 11], ⟨129, true, (298813/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [43, 21, 11, 97, 89, 75, 59], ⟨368, true, (33899/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [42, 65, 79, 98, 86, 21, 48], ⟨467, true, (3913/40000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 1,9, true⟩, [43, 66, 80, 99, 82, 2, 15], ⟨169, true, (129493/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [42, 59, 84, 93, 22, 62, 21], ⟨468, true, (19401/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [42, 3, 82, 94, 19, 61, 49], ⟨156, true, (180239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [41, 55, 15, 90, 48, 47], ⟨27, false, (567777/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [42, 56, 16, 91, 12, 79], ⟨247, true, (131709/1000000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (131709/1000000)⟩, ⟨27, false, (567777/1000000)⟩, ⟨156, true, (180239/1000000)⟩, ⟨468, true, (19401/200000)⟩, ⟨169, true, (129493/1000000)⟩, ⟨467, true, (3913/40000)⟩, ⟨368, true, (33899/250000)⟩, ⟨129, true, (298813/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨247, true, (131709/1000000)⟩, ⟨27, false, (567777/1000000)⟩, ⟨156, true, (180239/1000000)⟩, ⟨468, true, (19401/200000)⟩, ⟨169, true, (129493/1000000)⟩, ⟨467, true, (3913/40000)⟩, ⟨368, true, (33899/250000)⟩, ⟨129, true, (298813/1000000)⟩, ⟨127, true, (70337/250000)⟩, ⟨49, true, (56799/200000)⟩, ⟨14, true, (153231/500000)⟩, ⟨45, true, (143123/500000)⟩, ⟨25, true, (61327/200000)⟩, ⟨167, true, (23837/250000)⟩, ⟨46, true, (102117/1000000)⟩, ⟨149, true, (120817/1000000)⟩, ⟨359, true, (52347/500000)⟩, ⟨259, true, (6731/62500)⟩, ⟨148, true, (55483/500000)⟩, ⟨234, true, (2213/20000)⟩, ⟨149, false, (25199553/50000000)⟩, ⟨345, false, (26708387407/50000000000)⟩, ⟨129, false, (6299114893377/11000000000000)⟩, ⟨128, false, (8995732116249/11000000000000)⟩, ⟨125, false, (829483878317/1000000000000)⟩, ⟨249, false, (21595978559/25000000000)⟩, ⟨124, false, (873526153949/1000000000000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨123, false, (594241002069/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (39384685217/68750000000)⟩, ⟨13, false, (64272346041/100000000000)⟩, ⟨34, false, (41408123721/50000000000)⟩, ⟨28, false, (389321817761/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1251445959487/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25572650809/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (232683727957/500000000000)⟩, ⟨349, true, (62853385519/275000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (470487437/1000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 18, 21, 23, 24, 25, 29, 32, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 72, 74, 75, 76, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 92, 97, 98, 101, 103, 104, 105, 108] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [28, 45, 53, 59, 17, 16, 35], ⟨569, true, (9713/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [28, 44, 55, 1, 70, 10, 66], ⟨79, true, (143901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [29, 45, 56, 2, 9, 17, 37], ⟨179, true, (1946/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [30, 46, 57, 3, 53, 42, 2], ⟨679, true, (118903/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [30, 44, 12, 4, 21, 45, 39], ⟨579, true, (23641/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [27, 9, 55, 58, 24, 54, 52], ⟨346, true, (188237/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [28, 10, 56, 59, 32, 21], ⟨146, false, (285089/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,9, true⟩, [29, 11, 57, 60, 32, 27], ⟨469, false, (166277/250000)⟩⟩]
def state4 : List Endpoint := [⟨469, false, (166277/250000)⟩, ⟨146, false, (285089/500000)⟩, ⟨346, true, (188237/1000000)⟩, ⟨579, true, (23641/250000)⟩, ⟨679, true, (118903/1000000)⟩, ⟨179, true, (1946/15625)⟩, ⟨79, true, (143901/1000000)⟩, ⟨569, true, (9713/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [0, 4, 45, 13, 18, 72, 71], ⟨17, true, (131161/1000000)⟩⟩, ⟨.polynomial 25, [66, 31], ⟨249, true, (386043/1000000)⟩⟩, ⟨.polynomial 26, [77, 24, 4], ⟨34, true, (191677/500000)⟩⟩, ⟨.polynomial 27, [78, 72, 17], ⟨38, true, (80399/250000)⟩⟩, ⟨.polynomial 28, [78, 3, 52], ⟨14, true, (317161/1000000)⟩⟩, ⟨.polynomial 29, [79, 11, 50], ⟨49, true, (329901/1000000)⟩⟩, ⟨.polynomial 30, [69, 67, 16], ⟨125, true, (366239/1000000)⟩⟩, ⟨.polynomial 31, [68, 65, 19], ⟨129, true, (315493/1000000)⟩⟩]
def state5 : List Endpoint := [⟨129, true, (315493/1000000)⟩, ⟨125, true, (366239/1000000)⟩, ⟨49, true, (329901/1000000)⟩, ⟨14, true, (317161/1000000)⟩, ⟨38, true, (80399/250000)⟩, ⟨34, true, (191677/500000)⟩, ⟨249, true, (386043/1000000)⟩, ⟨17, true, (131161/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 32, [56, 21, 29], ⟨146, true, (286173/1000000)⟩⟩, ⟨.polynomial 33, [22, 54, 13], ⟨469, true, (9679/31250)⟩⟩, ⟨.polynomial 3, [75, 68, 8, 71, 40], ⟨246, true, (175403/1000000)⟩⟩, ⟨.polynomial 5, [8, 61, 30, 67, 40], ⟨48, true, (116579/1000000)⟩⟩, ⟨.polynomial 34, [77, 25, 1, 60, 13], ⟨247, true, (73839/500000)⟩⟩, ⟨.polynomial 10, [78, 56, 5, 65, 45], ⟨149, true, (63221/500000)⟩⟩, ⟨.polynomial 35, [12, 57, 6, 63, 42], ⟨259, true, (32363/250000)⟩⟩, ⟨.polynomial 12, [76, 9, 73, 10, 7, 37, 57], ⟨169, true, (8369/62500)⟩⟩]
def state6 : List Endpoint := [⟨169, true, (8369/62500)⟩, ⟨259, true, (32363/250000)⟩, ⟨149, true, (63221/500000)⟩, ⟨247, true, (73839/500000)⟩, ⟨48, true, (116579/1000000)⟩, ⟨246, true, (175403/1000000)⟩, ⟨469, true, (9679/31250)⟩, ⟨146, true, (286173/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 14, [11, 78, 64, 36, 90, 9, 51], ⟨17, true, (16709/125000)⟩⟩, ⟨.polynomial 15, [8, 79, 30, 10, 65, 80, 52], ⟨167, true, (103209/1000000)⟩⟩, ⟨.polynomial 36, [29, 98, 87, 83, 6, 79, 49], ⟨46, true, (10321/100000)⟩⟩, ⟨.polynomial 37, [0, 11, 9, 99, 13, 80, 53], ⟨69, true, (52687/500000)⟩⟩, ⟨.polynomial 16, [40, 68, 82, 15, 98, 72, 54], ⟨57, true, (107251/1000000)⟩⟩, ⟨.polynomial 38, [86, 24, 7, 83, 13, 72, 54], ⟨157, true, (2471/20000)⟩⟩, ⟨.polynomial 18, [101, 3, 11], ⟨24, true, (371613/1000000)⟩⟩, ⟨.polynomial 39, [102, 3, 81], ⟨29, true, (145687/500000)⟩⟩]
def state7 : List Endpoint := [⟨29, true, (145687/500000)⟩, ⟨24, true, (371613/1000000)⟩, ⟨157, true, (2471/20000)⟩, ⟨57, true, (107251/1000000)⟩, ⟨69, true, (52687/500000)⟩, ⟨46, true, (10321/100000)⟩, ⟨167, true, (103209/1000000)⟩, ⟨17, true, (16709/125000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨29, true, (145687/500000)⟩, ⟨24, true, (371613/1000000)⟩, ⟨157, true, (2471/20000)⟩, ⟨57, true, (107251/1000000)⟩, ⟨46, true, (10321/100000)⟩, ⟨167, true, (103209/1000000)⟩, ⟨17, true, (16709/125000)⟩, ⟨169, true, (8369/62500)⟩, ⟨259, true, (32363/250000)⟩, ⟨149, true, (63221/500000)⟩, ⟨247, true, (73839/500000)⟩, ⟨48, true, (116579/1000000)⟩, ⟨246, true, (175403/1000000)⟩, ⟨469, true, (9679/31250)⟩, ⟨49, true, (329901/1000000)⟩, ⟨38, true, (80399/250000)⟩, ⟨249, true, (386043/1000000)⟩, ⟨469, false, (166277/250000)⟩, ⟨346, true, (188237/1000000)⟩, ⟨179, true, (1946/15625)⟩, ⟨27, false, (567777/1000000)⟩, ⟨467, true, (3913/40000)⟩, ⟨359, true, (52347/500000)⟩, ⟨148, true, (55483/500000)⟩, ⟨149, false, (25199553/50000000)⟩, ⟨345, false, (26708387407/50000000000)⟩, ⟨129, false, (6299114893377/11000000000000)⟩, ⟨128, false, (8995732116249/11000000000000)⟩, ⟨125, false, (829483878317/1000000000000)⟩, ⟨249, false, (21595978559/25000000000)⟩, ⟨124, false, (873526153949/1000000000000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨123, false, (594241002069/1000000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (39384685217/68750000000)⟩, ⟨13, false, (64272346041/100000000000)⟩, ⟨34, false, (41408123721/50000000000)⟩, ⟨28, false, (389321817761/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1251445959487/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (25572650809/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (232683727957/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20, 22, 24, 26, 29, 33, 37, 48, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 103, 104, 105] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [68, 4, 18], ⟨34, true, (384447/1000000)⟩⟩, ⟨.polynomial 20, [68, 4, 47], ⟨45, true, (293251/1000000)⟩⟩, ⟨.polynomial 21, [69, 8, 45], ⟨14, true, (39959/125000)⟩⟩, ⟨.polynomial 23, [57, 56, 8], ⟨127, true, (289209/1000000)⟩⟩, ⟨.polynomial 24, [58, 55, 11], ⟨129, true, (9997/31250)⟩⟩, ⟨.polynomial 41, [48, 26, 10], ⟨146, true, (147017/500000)⟩⟩, ⟨.polynomial 42, [3, 39], ⟨15, true, (104057/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [45, 19, 11, 77, 22, 66, 57], ⟨368, true, (15111/100000)⟩⟩]
def state8 : List Endpoint := [⟨368, true, (15111/100000)⟩, ⟨15, true, (104057/1000000)⟩, ⟨146, true, (147017/500000)⟩, ⟨129, true, (9997/31250)⟩, ⟨127, true, (289209/1000000)⟩, ⟨14, true, (39959/125000)⟩, ⟨45, true, (293251/1000000)⟩, ⟨34, true, (384447/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [28, 61, 71, 78, 72, 3, 27], ⟨169, true, (33833/250000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 61, 71, 79, 76, 19, 51], ⟨467, true, (101979/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [45, 58, 75, 78, 21, 60, 33], ⟨468, true, (99011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [45, 3, 73, 79, 4, 60, 51], ⟨156, true, (91379/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [44, 60, 66, 72, 20, 34, 51], ⟨569, true, (50267/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [44, 59, 68, 23, 13, 27, 79], ⟨79, true, (15177/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [45, 60, 69, 24, 65, 27, 1], ⟨679, true, (123877/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [45, 9, 69, 27, 23, 59, 54], ⟨569, true, (105269/1000000)⟩⟩]
def state9 : List Endpoint := [⟨569, true, (105269/1000000)⟩, ⟨679, true, (123877/1000000)⟩, ⟨79, true, (15177/100000)⟩, ⟨569, true, (50267/500000)⟩, ⟨156, true, (91379/500000)⟩, ⟨468, true, (99011/1000000)⟩, ⟨467, true, (101979/1000000)⟩, ⟨169, true, (33833/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [46, 59, 12, 26, 24, 60, 55], ⟨579, true, (1211/12500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [43, 8, 68, 71, 47, 26], ⟨146, false, (35579/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [44, 9, 69, 72, 73, 20, 1], ⟨567, true, (98591/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 24, 9, 62, 77, 31], ⟨247, true, (152979/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [37, 5, 61, 10, 17, 85, 84], ⟨17, true, (135217/1000000)⟩⟩, ⟨.polynomial 27, [89, 83, 13], ⟨38, true, (33711/100000)⟩⟩, ⟨.polynomial 28, [89, 1, 65], ⟨14, true, (321217/1000000)⟩⟩, ⟨.polynomial 29, [90, 9, 64], ⟨49, true, (33777/100000)⟩⟩]
def state10 : List Endpoint := [⟨49, true, (33777/100000)⟩, ⟨14, true, (321217/1000000)⟩, ⟨38, true, (33711/100000)⟩, ⟨17, true, (135217/1000000)⟩, ⟨247, true, (152979/1000000)⟩, ⟨567, true, (98591/1000000)⟩, ⟨146, false, (35579/62500)⟩, ⟨579, true, (1211/12500)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 30, [80, 78, 12], ⟨125, true, (184379/500000)⟩⟩, ⟨.polynomial 31, [79, 76, 16], ⟨129, true, (80333/250000)⟩⟩, ⟨.polynomial 43, [72, 16, 7], ⟨456, true, (29357/100000)⟩⟩, ⟨.polynomial 32, [70, 17, 32], ⟨146, true, (74547/250000)⟩⟩, ⟨.polynomial 33, [18, 69, 13], ⟨469, true, (39857/125000)⟩⟩, ⟨.polynomial 5, [28, 74, 27, 79, 54], ⟨48, true, (29497/250000)⟩⟩, ⟨.polynomial 10, [88, 69, 4, 77, 58], ⟨149, true, (63671/500000)⟩⟩, ⟨.polynomial 35, [47, 70, 5, 75, 55], ⟨259, true, (130529/1000000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (130529/1000000)⟩, ⟨149, true, (63671/500000)⟩, ⟨48, true, (29497/250000)⟩, ⟨469, true, (39857/125000)⟩, ⟨146, true, (74547/250000)⟩, ⟨456, true, (29357/100000)⟩, ⟨129, true, (80333/250000)⟩, ⟨125, true, (184379/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨259, true, (130529/1000000)⟩, ⟨149, true, (63671/500000)⟩, ⟨48, true, (29497/250000)⟩, ⟨469, true, (39857/125000)⟩, ⟨146, true, (74547/250000)⟩, ⟨456, true, (29357/100000)⟩, ⟨129, true, (80333/250000)⟩, ⟨125, true, (184379/500000)⟩, ⟨49, true, (33777/100000)⟩, ⟨14, true, (321217/1000000)⟩, ⟨38, true, (33711/100000)⟩, ⟨247, true, (152979/1000000)⟩, ⟨146, false, (35579/62500)⟩, ⟨579, true, (1211/12500)⟩, ⟨569, true, (105269/1000000)⟩, ⟨468, true, (99011/1000000)⟩, ⟨467, true, (101979/1000000)⟩, ⟨29, true, (145687/500000)⟩, ⟨24, true, (371613/1000000)⟩, ⟨46, true, (10321/100000)⟩, ⟨246, true, (175403/1000000)⟩, ⟨249, true, (386043/1000000)⟩, ⟨469, false, (166277/250000)⟩, ⟨346, true, (188237/1000000)⟩, ⟨148, true, (55483/500000)⟩, ⟨149, false, (25199553/50000000)⟩, ⟨345, false, (26708387407/50000000000)⟩, ⟨129, false, (6299114893377/11000000000000)⟩, ⟨128, false, (8995732116249/11000000000000)⟩, ⟨125, false, (829483878317/1000000000000)⟩, ⟨249, false, (21595978559/25000000000)⟩, ⟨124, false, (873526153949/1000000000000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (39384685217/68750000000)⟩, ⟨13, false, (64272346041/100000000000)⟩, ⟨34, false, (41408123721/50000000000)⟩, ⟨28, false, (389321817761/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1251445959487/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (232683727957/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 21, 22, 32, 33, 36, 44, 48, 49, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 12, [52, 8, 50, 9, 6, 19, 38], ⟨169, true, (34221/250000)⟩⟩, ⟨.polynomial 15, [5, 54, 17, 8, 44, 55, 33], ⟨167, true, (107413/1000000)⟩⟩, ⟨.polynomial 36, [17, 70, 62, 58, 4, 54, 30], ⟨46, true, (103599/1000000)⟩⟩, ⟨.polynomial 37, [0, 9, 6, 71, 11, 55, 34], ⟨69, true, (108017/1000000)⟩⟩, ⟨.polynomial 44, [53, 71, 6, 62, 14, 24, 40], ⟨268, true, (23773/250000)⟩⟩, ⟨.polynomial 45, [23, 18, 13, 58, 22, 51, 35], ⟨57, true, (109409/1000000)⟩⟩, ⟨.polynomial 38, [62, 19, 7, 59, 12, 52, 36], ⟨157, true, (15767/125000)⟩⟩, ⟨.polynomial 18, [74, 4, 27], ⟨24, true, (186001/500000)⟩⟩]
def state12 : List Endpoint := [⟨24, true, (186001/500000)⟩, ⟨157, true, (15767/125000)⟩, ⟨57, true, (109409/1000000)⟩, ⟨268, true, (23773/250000)⟩, ⟨69, true, (108017/1000000)⟩, ⟨46, true, (103599/1000000)⟩, ⟨167, true, (107413/1000000)⟩, ⟨169, true, (34221/250000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 39, [75, 4, 58], ⟨29, true, (294017/1000000)⟩⟩, ⟨.polynomial 40, [74, 6, 32], ⟨34, true, (96209/250000)⟩⟩, ⟨.polynomial 20, [74, 4, 56], ⟨45, true, (295409/1000000)⟩⟩, ⟨.polynomial 23, [63, 62, 9], ⟨127, true, (293413/1000000)⟩⟩, ⟨.polynomial 24, [64, 62, 11], ⟨129, true, (80721/250000)⟩⟩, ⟨.polynomial 41, [56, 29, 11], ⟨146, true, (37799/125000)⟩⟩, ⟨.polynomial 42, [23, 47], ⟨15, true, (1307/12500)⟩⟩, ⟨.polynomial 46, [20, 27], ⟨145, true, (4069/31250)⟩⟩]
def state13 : List Endpoint := [⟨145, true, (4069/31250)⟩, ⟨15, true, (1307/12500)⟩, ⟨146, true, (37799/125000)⟩, ⟨129, true, (80721/250000)⟩, ⟨127, true, (293413/1000000)⟩, ⟨45, true, (295409/1000000)⟩, ⟨34, true, (96209/250000)⟩, ⟨29, true, (294017/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [54, 36, 13, 83, 26, 73, 65], ⟨368, true, (77527/500000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [54, 12, 77, 84, 81, 28, 59], ⟨467, true, (2057/20000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 65, 80, 83, 20, 67, 42], ⟨468, true, (19843/200000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [53, 2, 79, 84, 4, 67, 59], ⟨156, true, (183097/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [52, 66, 73, 31, 11, 28, 83], ⟨79, true, (153189/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [53, 67, 74, 32, 71, 24, 35], ⟨679, true, (126219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [53, 8, 74, 42, 22, 66, 61], ⟨569, true, (105991/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [54, 66, 11, 34, 23, 67, 62], ⟨579, true, (19399/200000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (19399/200000)⟩, ⟨569, true, (105991/1000000)⟩, ⟨679, true, (126219/1000000)⟩, ⟨79, true, (153189/1000000)⟩, ⟨156, true, (183097/1000000)⟩, ⟨468, true, (19843/200000)⟩, ⟨467, true, (2057/20000)⟩, ⟨368, true, (77527/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [51, 23, 74, 76, 55, 25], ⟨146, false, (284559/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [52, 24, 75, 77, 78, 18, 1], ⟨567, true, (9903/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 24, 8, 69, 82, 46], ⟨247, true, (154081/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [49, 5, 68, 9, 36, 89, 88], ⟨17, true, (136309/1000000)⟩⟩, ⟨.polynomial 27, [93, 88, 11], ⟨38, true, (170527/500000)⟩⟩, ⟨.polynomial 28, [93, 1, 72], ⟨14, true, (322309/1000000)⟩⟩, ⟨.polynomial 29, [94, 9, 71], ⟨49, true, (339189/1000000)⟩⟩, ⟨.polynomial 30, [85, 83, 11], ⟨125, true, (369097/1000000)⟩⟩]
def state15 : List Endpoint := [⟨125, true, (369097/1000000)⟩, ⟨49, true, (339189/1000000)⟩, ⟨14, true, (322309/1000000)⟩, ⟨38, true, (170527/500000)⟩, ⟨17, true, (136309/1000000)⟩, ⟨247, true, (154081/1000000)⟩, ⟨567, true, (9903/100000)⟩, ⟨146, false, (284559/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨125, true, (369097/1000000)⟩, ⟨49, true, (339189/1000000)⟩, ⟨14, true, (322309/1000000)⟩, ⟨38, true, (170527/500000)⟩, ⟨247, true, (154081/1000000)⟩, ⟨567, true, (9903/100000)⟩, ⟨146, false, (284559/500000)⟩, ⟨579, true, (19399/200000)⟩, ⟨569, true, (105991/1000000)⟩, ⟨679, true, (126219/1000000)⟩, ⟨468, true, (19843/200000)⟩, ⟨467, true, (2057/20000)⟩, ⟨145, true, (4069/31250)⟩, ⟨129, true, (80721/250000)⟩, ⟨45, true, (295409/1000000)⟩, ⟨34, true, (96209/250000)⟩, ⟨29, true, (294017/1000000)⟩, ⟨24, true, (186001/500000)⟩, ⟨46, true, (103599/1000000)⟩, ⟨167, true, (107413/1000000)⟩, ⟨246, true, (175403/1000000)⟩, ⟨249, true, (386043/1000000)⟩, ⟨469, false, (166277/250000)⟩, ⟨346, true, (188237/1000000)⟩, ⟨149, false, (25199553/50000000)⟩, ⟨345, false, (26708387407/50000000000)⟩, ⟨129, false, (6299114893377/11000000000000)⟩, ⟨128, false, (8995732116249/11000000000000)⟩, ⟨125, false, (829483878317/1000000000000)⟩, ⟨249, false, (21595978559/25000000000)⟩, ⟨124, false, (873526153949/1000000000000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (39384685217/68750000000)⟩, ⟨13, false, (64272346041/100000000000)⟩, ⟨34, false, (41408123721/50000000000)⟩, ⟨28, false, (389321817761/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1251445959487/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (232683727957/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 13, 14, 16, 19, 21, 22, 23, 24, 29, 30, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [45, 11, 5], ⟨456, true, (1843/6250)⟩⟩, ⟨.polynomial 32, [43, 12, 20], ⟨146, true, (303263/1000000)⟩⟩, ⟨.polynomial 33, [13, 42, 11], ⟨469, true, (322069/1000000)⟩⟩, ⟨.polynomial 5, [18, 47, 17, 51, 28], ⟨48, true, (3701/31250)⟩⟩, ⟨.polynomial 6, [59, 48, 58, 16, 35], ⟨148, true, (111283/1000000)⟩⟩, ⟨.polynomial 10, [60, 43, 18, 17, 33], ⟨149, true, (64247/500000)⟩⟩, ⟨.polynomial 35, [27, 44, 19, 49, 30], ⟨259, true, (2044/15625)⟩⟩, ⟨.polynomial 12, [58, 8, 56, 9, 20, 25, 44], ⟨169, true, (137637/1000000)⟩⟩]
def state16 : List Endpoint := [⟨169, true, (137637/1000000)⟩, ⟨259, true, (2044/15625)⟩, ⟨149, true, (64247/500000)⟩, ⟨148, true, (111283/1000000)⟩, ⟨48, true, (3701/31250)⟩, ⟨469, true, (322069/1000000)⟩, ⟨146, true, (303263/1000000)⟩, ⟨456, true, (1843/6250)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 15, [6, 60, 19, 8, 50, 61, 39], ⟨167, true, (21723/200000)⟩⟩, ⟨.polynomial 36, [19, 76, 68, 64, 5, 60, 36], ⟨46, true, (103673/1000000)⟩⟩, ⟨.polynomial 37, [0, 23, 7, 77, 11, 61, 40], ⟨69, true, (108721/1000000)⟩⟩, ⟨.polynomial 44, [59, 77, 7, 68, 14, 31, 46], ⟨268, true, (95977/1000000)⟩⟩, ⟨.polynomial 45, [29, 19, 13, 64, 28, 57, 41], ⟨57, true, (5497/50000)⟩⟩, ⟨.polynomial 38, [68, 20, 7, 65, 26, 58, 42], ⟨157, true, (126519/1000000)⟩⟩, ⟨.polynomial 18, [80, 4, 34], ⟨24, true, (93019/250000)⟩⟩, ⟨.polynomial 39, [81, 4, 64], ⟨29, true, (294721/1000000)⟩⟩]
def state17 : List Endpoint := [⟨29, true, (294721/1000000)⟩, ⟨24, true, (93019/250000)⟩, ⟨157, true, (126519/1000000)⟩, ⟨57, true, (5497/50000)⟩, ⟨268, true, (95977/1000000)⟩, ⟨69, true, (108721/1000000)⟩, ⟨46, true, (103673/1000000)⟩, ⟨167, true, (21723/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 40, [80, 6, 39], ⟨34, true, (38491/100000)⟩⟩, ⟨.polynomial 20, [80, 4, 62], ⟨45, true, (14797/50000)⟩⟩, ⟨.polynomial 23, [69, 68, 9], ⟨127, true, (58923/200000)⟩⟩, ⟨.polynomial 24, [70, 68, 11], ⟨129, true, (323637/1000000)⟩⟩, ⟨.polynomial 41, [62, 31, 11], ⟨146, true, (60893/200000)⟩⟩, ⟨.polynomial 42, [23, 53], ⟨15, true, (20983/200000)⟩⟩, ⟨.polynomial 46, [21, 28], ⟨145, true, (130831/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [60, 43, 13, 89, 26, 79, 71], ⟨368, true, (156057/1000000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (156057/1000000)⟩, ⟨145, true, (130831/1000000)⟩, ⟨15, true, (20983/200000)⟩, ⟨146, true, (60893/200000)⟩, ⟨129, true, (323637/1000000)⟩, ⟨127, true, (58923/200000)⟩, ⟨45, true, (14797/50000)⟩, ⟨34, true, (38491/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [60, 12, 83, 90, 87, 28, 65], ⟨467, true, (103031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [59, 71, 86, 89, 21, 73, 20], ⟨468, true, (3973/40000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [59, 2, 85, 90, 4, 73, 65], ⟨156, true, (183337/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [58, 72, 79, 31, 11, 28, 89], ⟨79, true, (38369/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [59, 73, 80, 32, 77, 25, 36], ⟨679, true, (63417/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [59, 8, 80, 49, 22, 72, 67], ⟨569, true, (5309/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 72, 11, 34, 23, 73, 68], ⟨579, true, (48513/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [57, 23, 80, 82, 61, 25], ⟨146, false, (568931/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, false, (568931/1000000)⟩, ⟨579, true, (48513/500000)⟩, ⟨569, true, (5309/50000)⟩, ⟨679, true, (63417/500000)⟩, ⟨79, true, (38369/250000)⟩, ⟨156, true, (183337/1000000)⟩, ⟨468, true, (3973/40000)⟩, ⟨467, true, (103031/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨146, false, (568931/1000000)⟩, ⟨579, true, (48513/500000)⟩, ⟨569, true, (5309/50000)⟩, ⟨679, true, (63417/500000)⟩, ⟨79, true, (38369/250000)⟩, ⟨156, true, (183337/1000000)⟩, ⟨468, true, (3973/40000)⟩, ⟨467, true, (103031/1000000)⟩, ⟨368, true, (156057/1000000)⟩, ⟨145, true, (130831/1000000)⟩, ⟨129, true, (323637/1000000)⟩, ⟨45, true, (14797/50000)⟩, ⟨34, true, (38491/100000)⟩, ⟨29, true, (294721/1000000)⟩, ⟨24, true, (93019/250000)⟩, ⟨157, true, (126519/1000000)⟩, ⟨46, true, (103673/1000000)⟩, ⟨167, true, (21723/200000)⟩, ⟨169, true, (137637/1000000)⟩, ⟨14, true, (322309/1000000)⟩, ⟨246, true, (175403/1000000)⟩, ⟨249, true, (386043/1000000)⟩, ⟨469, false, (166277/250000)⟩, ⟨346, true, (188237/1000000)⟩, ⟨149, false, (25199553/50000000)⟩, ⟨345, false, (26708387407/50000000000)⟩, ⟨129, false, (6299114893377/11000000000000)⟩, ⟨128, false, (8995732116249/11000000000000)⟩, ⟨125, false, (829483878317/1000000000000)⟩, ⟨249, false, (21595978559/25000000000)⟩, ⟨124, false, (873526153949/1000000000000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (39384685217/68750000000)⟩, ⟨13, false, (64272346041/100000000000)⟩, ⟨34, false, (41408123721/50000000000)⟩, ⟨28, false, (389321817761/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1251445959487/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (232683727957/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 14, 15, 16, 17, 18, 22, 23, 24, 34, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [26, 18, 49, 51, 52, 15, 1], ⟨567, true, (99097/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 18, 8, 43, 56, 21], ⟨247, true, (9647/62500)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [24, 5, 42, 9, 21, 63, 62], ⟨17, true, (17091/125000)⟩⟩, ⟨.polynomial 27, [67, 62, 11], ⟨38, true, (342057/1000000)⟩⟩, ⟨.polynomial 28, [67, 1, 46], ⟨14, true, (40341/125000)⟩⟩, ⟨.polynomial 29, [68, 9, 45], ⟨49, true, (84869/250000)⟩⟩, ⟨.polynomial 30, [59, 57, 11], ⟨125, true, (369337/1000000)⟩⟩, ⟨.polynomial 43, [52, 14, 6], ⟨456, true, (36891/125000)⟩⟩]
def state20 : List Endpoint := [⟨456, true, (36891/125000)⟩, ⟨125, true, (369337/1000000)⟩, ⟨49, true, (84869/250000)⟩, ⟨14, true, (40341/125000)⟩, ⟨38, true, (342057/1000000)⟩, ⟨17, true, (17091/125000)⟩, ⟨247, true, (9647/62500)⟩, ⟨567, true, (99097/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 32, [50, 15, 25], ⟨146, true, (152323/500000)⟩⟩, ⟨.polynomial 33, [16, 49, 12], ⟨469, true, (64573/200000)⟩⟩, ⟨.polynomial 5, [22, 54, 21, 58, 35], ⟨48, true, (118537/1000000)⟩⟩, ⟨.polynomial 6, [66, 55, 65, 20, 42], ⟨148, true, (111367/1000000)⟩⟩, ⟨.polynomial 10, [67, 50, 22, 21, 40], ⟨149, true, (25771/200000)⟩⟩, ⟨.polynomial 35, [34, 51, 23, 56, 37], ⟨259, true, (26191/200000)⟩⟩, ⟨.polynomial 12, [65, 8, 63, 9, 24, 30, 51], ⟨169, true, (3447/25000)⟩⟩, ⟨.polynomial 15, [6, 67, 22, 8, 57, 68, 46], ⟨167, true, (21787/200000)⟩⟩]
def state21 : List Endpoint := [⟨167, true, (21787/200000)⟩, ⟨169, true, (3447/25000)⟩, ⟨259, true, (26191/200000)⟩, ⟨149, true, (25771/200000)⟩, ⟨148, true, (111367/1000000)⟩, ⟨48, true, (118537/1000000)⟩, ⟨469, true, (64573/200000)⟩, ⟨146, true, (152323/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 36, [22, 83, 75, 71, 5, 67, 43], ⟨46, true, (103697/1000000)⟩⟩, ⟨.polynomial 37, [0, 27, 7, 84, 11, 68, 47], ⟨69, true, (21787/200000)⟩⟩, ⟨.polynomial 44, [66, 84, 7, 75, 14, 38, 53], ⟨268, true, (96201/1000000)⟩⟩, ⟨.polynomial 45, [33, 20, 13, 71, 32, 64, 48], ⟨57, true, (27517/250000)⟩⟩, ⟨.polynomial 38, [75, 21, 7, 72, 30, 65, 49], ⟨157, true, (15833/125000)⟩⟩, ⟨.polynomial 18, [87, 4, 41], ⟨24, true, (3721/10000)⟩⟩, ⟨.polynomial 39, [88, 4, 71], ⟨29, true, (58987/200000)⟩⟩, ⟨.polynomial 40, [87, 6, 46], ⟨34, true, (192467/500000)⟩⟩]
def state22 : List Endpoint := [⟨34, true, (192467/500000)⟩, ⟨29, true, (58987/200000)⟩, ⟨24, true, (3721/10000)⟩, ⟨157, true, (15833/125000)⟩, ⟨57, true, (27517/250000)⟩, ⟨268, true, (96201/1000000)⟩, ⟨69, true, (21787/200000)⟩, ⟨46, true, (103697/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 20, [87, 4, 69], ⟨45, true, (74017/250000)⟩⟩, ⟨.polynomial 23, [76, 75, 9], ⟨127, true, (58987/200000)⟩⟩, ⟨.polynomial 24, [77, 75, 11], ⟨129, true, (8097/25000)⟩⟩, ⟨.polynomial 41, [69, 34, 11], ⟨146, true, (152483/500000)⟩⟩, ⟨.polynomial 42, [23, 60], ⟨15, true, (26263/250000)⟩⟩, ⟨.polynomial 46, [21, 29], ⟨145, true, (26199/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [67, 50, 13, 96, 26, 86, 78], ⟨368, true, (19539/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [67, 12, 90, 97, 94, 29, 72], ⟨467, true, (4123/40000)⟩⟩]
def state23 : List Endpoint := [⟨467, true, (4123/40000)⟩, ⟨368, true, (19539/125000)⟩, ⟨145, true, (26199/200000)⟩, ⟨15, true, (26263/250000)⟩, ⟨146, true, (152483/500000)⟩, ⟨129, true, (8097/25000)⟩, ⟨127, true, (58987/200000)⟩, ⟨45, true, (74017/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [66, 78, 93, 96, 21, 80, 20], ⟨468, true, (12419/125000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [66, 2, 92, 97, 4, 80, 72], ⟨156, true, (18343/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [65, 79, 86, 32, 11, 28, 96], ⟨79, true, (153543/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [66, 80, 87, 33, 84, 25, 37], ⟨679, true, (126989/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [66, 8, 87, 56, 22, 79, 74], ⟨569, true, (17/160)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [67, 79, 11, 35, 23, 80, 75], ⟨579, true, (1213/12500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [64, 23, 87, 89, 68, 25], ⟨146, false, (71109/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [65, 24, 88, 90, 91, 18, 1], ⟨567, true, (99123/1000000)⟩⟩]
def state24 : List Endpoint := [⟨567, true, (99123/1000000)⟩, ⟨146, false, (71109/125000)⟩, ⟨579, true, (1213/12500)⟩, ⟨569, true, (17/160)⟩, ⟨679, true, (126989/1000000)⟩, ⟨79, true, (153543/1000000)⟩, ⟨156, true, (18343/100000)⟩, ⟨468, true, (12419/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨567, true, (99123/1000000)⟩, ⟨146, false, (71109/125000)⟩, ⟨579, true, (1213/12500)⟩, ⟨569, true, (17/160)⟩, ⟨679, true, (126989/1000000)⟩, ⟨79, true, (153543/1000000)⟩, ⟨156, true, (18343/100000)⟩, ⟨468, true, (12419/125000)⟩, ⟨467, true, (4123/40000)⟩, ⟨368, true, (19539/125000)⟩, ⟨145, true, (26199/200000)⟩, ⟨129, true, (8097/25000)⟩, ⟨45, true, (74017/250000)⟩, ⟨34, true, (192467/500000)⟩, ⟨29, true, (58987/200000)⟩, ⟨24, true, (3721/10000)⟩, ⟨46, true, (103697/1000000)⟩, ⟨167, true, (21787/200000)⟩, ⟨14, true, (40341/125000)⟩, ⟨246, true, (175403/1000000)⟩, ⟨249, true, (386043/1000000)⟩, ⟨469, false, (166277/250000)⟩, ⟨346, true, (188237/1000000)⟩, ⟨149, false, (25199553/50000000)⟩, ⟨345, false, (26708387407/50000000000)⟩, ⟨129, false, (6299114893377/11000000000000)⟩, ⟨128, false, (8995732116249/11000000000000)⟩, ⟨125, false, (829483878317/1000000000000)⟩, ⟨249, false, (21595978559/25000000000)⟩, ⟨124, false, (873526153949/1000000000000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (39384685217/68750000000)⟩, ⟨13, false, (64272346041/100000000000)⟩, ⟨34, false, (41408123721/50000000000)⟩, ⟨28, false, (389321817761/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1251445959487/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (232683727957/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 15, 16, 17, 18, 23, 24, 35, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 17, 8, 41, 54, 19], ⟨247, true, (77211/500000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [22, 5, 40, 9, 19, 61, 60], ⟨17, true, (136861/1000000)⟩⟩, ⟨.polynomial 27, [65, 60, 11], ⟨38, true, (42789/125000)⟩⟩, ⟨.polynomial 28, [65, 1, 44], ⟨14, true, (322861/1000000)⟩⟩, ⟨.polynomial 29, [66, 9, 43], ⟨49, true, (339543/1000000)⟩⟩, ⟨.polynomial 30, [57, 55, 11], ⟨125, true, (36943/100000)⟩⟩, ⟨.polynomial 43, [50, 14, 6], ⟨456, true, (147599/500000)⟩⟩, ⟨.polynomial 32, [48, 15, 24], ⟨146, true, (30501/100000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (30501/100000)⟩, ⟨456, true, (147599/500000)⟩, ⟨125, true, (36943/100000)⟩, ⟨49, true, (339543/1000000)⟩, ⟨14, true, (322861/1000000)⟩, ⟨38, true, (42789/125000)⟩, ⟨17, true, (136861/1000000)⟩, ⟨247, true, (77211/500000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 33, [16, 47, 12], ⟨469, true, (40383/125000)⟩⟩, ⟨.polynomial 5, [22, 52, 21, 56, 33], ⟨48, true, (29641/250000)⟩⟩, ⟨.polynomial 6, [64, 53, 63, 20, 40], ⟨148, true, (111389/1000000)⟩⟩, ⟨.polynomial 10, [65, 48, 22, 21, 38], ⟨149, true, (64479/500000)⟩⟩, ⟨.polynomial 35, [32, 49, 23, 54, 35], ⟨259, true, (131/1000)⟩⟩, ⟨.polynomial 12, [63, 8, 61, 9, 24, 29, 49], ⟨169, true, (27591/200000)⟩⟩, ⟨.polynomial 15, [6, 65, 22, 8, 55, 66, 44], ⟨167, true, (54511/500000)⟩⟩, ⟨.polynomial 36, [22, 81, 73, 69, 5, 65, 41], ⟨46, true, (103703/1000000)⟩⟩]
def state26 : List Endpoint := [⟨46, true, (103703/1000000)⟩, ⟨167, true, (54511/500000)⟩, ⟨169, true, (27591/200000)⟩, ⟨259, true, (131/1000)⟩, ⟨149, true, (64479/500000)⟩, ⟨148, true, (111389/1000000)⟩, ⟨48, true, (29641/250000)⟩, ⟨469, true, (40383/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [0, 27, 7, 82, 11, 66, 45], ⟨69, true, (54497/500000)⟩⟩, ⟨.polynomial 44, [64, 82, 7, 73, 14, 36, 51], ⟨268, true, (48129/500000)⟩⟩, ⟨.polynomial 45, [33, 20, 13, 69, 32, 62, 46], ⟨57, true, (110107/1000000)⟩⟩, ⟨.polynomial 38, [73, 21, 7, 70, 30, 63, 47], ⟨157, true, (126713/1000000)⟩⟩, ⟨.polynomial 18, [85, 4, 39], ⟨24, true, (186053/500000)⟩⟩, ⟨.polynomial 39, [86, 4, 69], ⟨29, true, (147497/500000)⟩⟩, ⟨.polynomial 40, [85, 6, 44], ⟨34, true, (19247/50000)⟩⟩, ⟨.polynomial 20, [85, 4, 67], ⟨45, true, (296107/1000000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (296107/1000000)⟩, ⟨34, true, (19247/50000)⟩, ⟨29, true, (147497/500000)⟩, ⟨24, true, (186053/500000)⟩, ⟨157, true, (126713/1000000)⟩, ⟨57, true, (110107/1000000)⟩, ⟨268, true, (48129/500000)⟩, ⟨69, true, (54497/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 23, [74, 73, 9], ⟨127, true, (147511/500000)⟩⟩, ⟨.polynomial 24, [75, 73, 11], ⟨129, true, (64791/200000)⟩⟩, ⟨.polynomial 41, [67, 34, 11], ⟨146, true, (305097/1000000)⟩⟩, ⟨.polynomial 42, [23, 58], ⟨15, true, (21019/200000)⟩⟩, ⟨.polynomial 46, [21, 29], ⟨145, true, (131043/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [65, 48, 13, 94, 26, 84, 76], ⟨368, true, (19547/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [65, 12, 88, 95, 92, 29, 70], ⟨467, true, (103087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 76, 91, 94, 21, 78, 20], ⟨468, true, (99359/1000000)⟩⟩]
def state28 : List Endpoint := [⟨468, true, (99359/1000000)⟩, ⟨467, true, (103087/1000000)⟩, ⟨368, true, (19547/125000)⟩, ⟨145, true, (131043/1000000)⟩, ⟨15, true, (21019/200000)⟩, ⟨146, true, (305097/1000000)⟩, ⟨129, true, (64791/200000)⟩, ⟨127, true, (147511/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨468, true, (99359/1000000)⟩, ⟨467, true, (103087/1000000)⟩, ⟨368, true, (19547/125000)⟩, ⟨145, true, (131043/1000000)⟩, ⟨15, true, (21019/200000)⟩, ⟨146, true, (305097/1000000)⟩, ⟨129, true, (64791/200000)⟩, ⟨127, true, (147511/500000)⟩, ⟨45, true, (296107/1000000)⟩, ⟨34, true, (19247/50000)⟩, ⟨29, true, (147497/500000)⟩, ⟨24, true, (186053/500000)⟩, ⟨157, true, (126713/1000000)⟩, ⟨46, true, (103703/1000000)⟩, ⟨167, true, (54511/500000)⟩, ⟨169, true, (27591/200000)⟩, ⟨259, true, (131/1000)⟩, ⟨149, true, (64479/500000)⟩, ⟨469, true, (40383/125000)⟩, ⟨49, true, (339543/1000000)⟩, ⟨14, true, (322861/1000000)⟩, ⟨247, true, (77211/500000)⟩, ⟨569, true, (17/160)⟩, ⟨246, true, (175403/1000000)⟩, ⟨249, true, (386043/1000000)⟩, ⟨469, false, (166277/250000)⟩, ⟨346, true, (188237/1000000)⟩, ⟨149, false, (25199553/50000000)⟩, ⟨345, false, (26708387407/50000000000)⟩, ⟨129, false, (6299114893377/11000000000000)⟩, ⟨128, false, (8995732116249/11000000000000)⟩, ⟨125, false, (829483878317/1000000000000)⟩, ⟨249, false, (21595978559/25000000000)⟩, ⟨124, false, (873526153949/1000000000000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (39384685217/68750000000)⟩, ⟨34, false, (41408123721/50000000000)⟩, ⟨28, false, (389321817761/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1251445959487/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (232683727957/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20, 23, 27, 28, 31, 35, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [36, 2, 58, 63, 4, 48, 41], ⟨156, true, (183459/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [35, 48, 53, 22, 11, 20, 62], ⟨79, true, (3839/25000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [36, 49, 54, 23, 52, 20, 24], ⟨679, true, (127033/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [36, 8, 54, 26, 19, 48, 43], ⟨569, true, (3321/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [37, 48, 11, 25, 20, 49, 44], ⟨579, true, (19409/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [34, 20, 55, 56, 38, 22], ⟨146, false, (71107/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [35, 21, 56, 57, 58, 18, 1], ⟨567, true, (24783/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [1, 21, 8, 51, 61, 30], ⟨247, true, (154441/1000000)⟩⟩]
def state29 : List Endpoint := [⟨247, true, (154441/1000000)⟩, ⟨567, true, (24783/250000)⟩, ⟨146, false, (71107/125000)⟩, ⟨579, true, (19409/200000)⟩, ⟨569, true, (3321/31250)⟩, ⟨679, true, (127033/1000000)⟩, ⟨79, true, (3839/25000)⟩, ⟨156, true, (183459/1000000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [33, 5, 50, 9, 28, 68, 67], ⟨17, true, (68451/500000)⟩⟩, ⟨.polynomial 27, [72, 67, 11], ⟨38, true, (42797/125000)⟩⟩, ⟨.polynomial 28, [72, 1, 54], ⟨14, true, (161451/500000)⟩⟩, ⟨.polynomial 29, [73, 9, 53], ⟨49, true, (8489/25000)⟩⟩, ⟨.polynomial 30, [65, 63, 11], ⟨125, true, (369459/1000000)⟩⟩, ⟨.polynomial 43, [60, 14, 6], ⟨456, true, (295219/1000000)⟩⟩, ⟨.polynomial 32, [58, 15, 28], ⟨146, true, (305109/1000000)⟩⟩, ⟨.polynomial 33, [16, 57, 12], ⟨469, true, (4039/12500)⟩⟩]
def state30 : List Endpoint := [⟨469, true, (4039/12500)⟩, ⟨146, true, (305109/1000000)⟩, ⟨456, true, (295219/1000000)⟩, ⟨125, true, (369459/1000000)⟩, ⟨49, true, (8489/25000)⟩, ⟨14, true, (161451/500000)⟩, ⟨38, true, (42797/125000)⟩, ⟨17, true, (68451/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 5, [25, 62, 24, 65, 44], ⟨48, true, (29643/250000)⟩⟩, ⟨.polynomial 10, [71, 57, 23, 20, 48], ⟨149, true, (32247/250000)⟩⟩, ⟨.polynomial 35, [42, 58, 24, 63, 45], ⟨259, true, (131013/1000000)⟩⟩, ⟨.polynomial 12, [70, 7, 69, 8, 25, 32, 58], ⟨169, true, (17247/125000)⟩⟩, ⟨.polynomial 15, [5, 72, 21, 7, 64, 73, 54], ⟨167, true, (54523/500000)⟩⟩, ⟨.polynomial 36, [21, 87, 79, 75, 4, 72, 51], ⟨46, true, (20741/200000)⟩⟩, ⟨.polynomial 37, [0, 28, 6, 88, 10, 73, 55], ⟨69, true, (27253/250000)⟩⟩, ⟨.polynomial 44, [72, 88, 6, 79, 13, 46, 60], ⟨268, true, (96273/1000000)⟩⟩]
def state31 : List Endpoint := [⟨268, true, (96273/1000000)⟩, ⟨69, true, (27253/250000)⟩, ⟨46, true, (20741/200000)⟩, ⟨167, true, (54523/500000)⟩, ⟨169, true, (17247/125000)⟩, ⟨259, true, (131013/1000000)⟩, ⟨149, true, (32247/250000)⟩, ⟨48, true, (29643/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 45, [35, 19, 12, 76, 34, 71, 56], ⟨57, true, (55059/500000)⟩⟩, ⟨.polynomial 39, [90, 2, 75], ⟨29, true, (73753/250000)⟩⟩, ⟨.polynomial 40, [89, 4, 52], ⟨34, true, (192471/500000)⟩⟩, ⟨.polynomial 20, [89, 2, 74], ⟨45, true, (148059/500000)⟩⟩, ⟨.polynomial 24, [79, 78, 8], ⟨129, true, (40497/125000)⟩⟩, ⟨.polynomial 41, [73, 30, 8], ⟨146, true, (305133/1000000)⟩⟩, ⟨.polynomial 42, [19, 65], ⟨15, true, (26277/250000)⟩⟩, ⟨.polynomial 46, [17, 25], ⟨145, true, (131057/1000000)⟩⟩]
def state32 : List Endpoint := [⟨145, true, (131057/1000000)⟩, ⟨15, true, (26277/250000)⟩, ⟨146, true, (305133/1000000)⟩, ⟨129, true, (40497/125000)⟩, ⟨45, true, (148059/500000)⟩, ⟨34, true, (192471/500000)⟩, ⟨29, true, (73753/250000)⟩, ⟨57, true, (55059/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨145, true, (131057/1000000)⟩, ⟨15, true, (26277/250000)⟩, ⟨146, true, (305133/1000000)⟩, ⟨129, true, (40497/125000)⟩, ⟨45, true, (148059/500000)⟩, ⟨34, true, (192471/500000)⟩, ⟨29, true, (73753/250000)⟩, ⟨268, true, (96273/1000000)⟩, ⟨46, true, (20741/200000)⟩, ⟨167, true, (54523/500000)⟩, ⟨169, true, (17247/125000)⟩, ⟨259, true, (131013/1000000)⟩, ⟨149, true, (32247/250000)⟩, ⟨469, true, (4039/12500)⟩, ⟨49, true, (8489/25000)⟩, ⟨14, true, (161451/500000)⟩, ⟨38, true, (42797/125000)⟩, ⟨247, true, (154441/1000000)⟩, ⟨569, true, (3321/31250)⟩, ⟨246, true, (175403/1000000)⟩, ⟨249, true, (386043/1000000)⟩, ⟨469, false, (166277/250000)⟩, ⟨149, false, (25199553/50000000)⟩, ⟨345, false, (26708387407/50000000000)⟩, ⟨129, false, (6299114893377/11000000000000)⟩, ⟨125, false, (829483878317/1000000000000)⟩, ⟨124, false, (873526153949/1000000000000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨38, false, (39384685217/68750000000)⟩, ⟨34, false, (41408123721/50000000000)⟩, ⟨28, false, (389321817761/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (1251445959487/5500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (232683727957/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 20, 21, 22, 24, 28, 55, 56, 57, 59, 60, 61, 63, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [31, 19, 8, 57, 16, 47, 41], ⟨368, true, (156393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [31, 8, 51, 58, 55, 18, 36], ⟨467, true, (10309/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [30, 1, 52, 57, 3, 42, 35], ⟨156, true, (183467/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [30, 42, 47, 20, 9, 17, 56], ⟨79, true, (30713/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [31, 43, 48, 21, 46, 17, 22], ⟨679, true, (63523/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [31, 7, 48, 24, 16, 42, 37], ⟨569, true, (53139/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [30, 16, 48, 49, 32, 18], ⟨146, false, (568851/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 16, 5, 43, 53, 26], ⟨247, true, (77223/500000)⟩⟩]
def state33 : List Endpoint := [⟨247, true, (77223/500000)⟩, ⟨146, false, (568851/1000000)⟩, ⟨569, true, (53139/500000)⟩, ⟨679, true, (63523/500000)⟩, ⟨79, true, (30713/200000)⟩, ⟨156, true, (183467/1000000)⟩, ⟨467, true, (10309/100000)⟩, ⟨368, true, (156393/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [29, 3, 42, 6, 23, 60, 59], ⟨17, true, (68457/500000)⟩⟩, ⟨.polynomial 27, [64, 59, 8], ⟨38, true, (342393/1000000)⟩⟩, ⟨.polynomial 28, [64, 1, 46], ⟨14, true, (161457/500000)⟩⟩, ⟨.polynomial 29, [65, 7, 45], ⟨49, true, (67913/200000)⟩⟩, ⟨.polynomial 30, [57, 55, 9], ⟨125, true, (369467/1000000)⟩⟩, ⟨.polynomial 32, [49, 11, 22], ⟨146, true, (19071/62500)⟩⟩, ⟨.polynomial 33, [12, 48, 9], ⟨469, true, (5049/15625)⟩⟩, ⟨.polynomial 5, [20, 53, 19, 56, 38], ⟨48, true, (59287/500000)⟩⟩]
def state34 : List Endpoint := [⟨48, true, (59287/500000)⟩, ⟨469, true, (5049/15625)⟩, ⟨146, true, (19071/62500)⟩, ⟨125, true, (369467/1000000)⟩, ⟨49, true, (67913/200000)⟩, ⟨14, true, (161457/500000)⟩, ⟨38, true, (342393/1000000)⟩, ⟨17, true, (68457/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 10, [62, 48, 19, 16, 41], ⟨149, true, (128997/1000000)⟩⟩, ⟨.polynomial 35, [37, 49, 20, 54, 39], ⟨259, true, (131017/1000000)⟩⟩, ⟨.polynomial 12, [61, 6, 60, 7, 21, 26, 49], ⟨169, true, (137983/1000000)⟩⟩, ⟨.polynomial 15, [5, 63, 17, 6, 55, 64, 46], ⟨167, true, (27263/250000)⟩⟩, ⟨.polynomial 37, [28, 23, 5, 78, 8, 63, 46], ⟨69, true, (13627/125000)⟩⟩, ⟨.polynomial 44, [62, 78, 5, 69, 11, 40, 50], ⟨268, true, (96277/1000000)⟩⟩, ⟨.polynomial 39, [79, 1, 64], ⟨29, true, (36877/125000)⟩⟩, ⟨.polynomial 24, [66, 65, 4], ⟨129, true, (323983/1000000)⟩⟩]
def state35 : List Endpoint := [⟨129, true, (323983/1000000)⟩, ⟨29, true, (36877/125000)⟩, ⟨268, true, (96277/1000000)⟩, ⟨69, true, (13627/125000)⟩, ⟨167, true, (27263/250000)⟩, ⟨169, true, (137983/1000000)⟩, ⟨259, true, (131017/1000000)⟩, ⟨149, true, (128997/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨129, true, (323983/1000000)⟩, ⟨29, true, (36877/125000)⟩, ⟨268, true, (96277/1000000)⟩, ⟨167, true, (27263/250000)⟩, ⟨169, true, (137983/1000000)⟩, ⟨259, true, (131017/1000000)⟩, ⟨149, true, (128997/1000000)⟩, ⟨469, true, (5049/15625)⟩, ⟨49, true, (67913/200000)⟩, ⟨14, true, (161457/500000)⟩, ⟨38, true, (342393/1000000)⟩, ⟨247, true, (77223/500000)⟩, ⟨569, true, (53139/500000)⟩, ⟨467, true, (10309/100000)⟩, ⟨46, true, (20741/200000)⟩, ⟨246, true, (175403/1000000)⟩, ⟨469, false, (166277/250000)⟩, ⟨129, false, (6299114893377/11000000000000)⟩, ⟨124, false, (873526153949/1000000000000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨28, false, (389321817761/687500000000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 4, 5, 6, 7, 9, 12, 13, 14, 16, 18, 22, 32, 43, 45, 48, 50, 51, 54, 55, 56, 58, 59, 60, 61, 63, 65, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [25, 13, 3], ⟨146, true, (152571/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [22, 16, 15, 43, 11, 34, 29], ⟨368, true, (156397/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [22, 4, 37, 44, 41, 13, 26], ⟨467, true, (103091/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [22, 30, 34, 14, 4, 11, 41], ⟨79, true, (76783/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [23, 31, 35, 15, 33, 11, 16], ⟨679, true, (127049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [23, 4, 35, 20, 10, 31, 27], ⟨569, true, (2657/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [23, 10, 35, 36, 24, 12], ⟨146, false, (568849/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [0, 10, 4, 32, 39, 22], ⟨247, true, (9653/62500)⟩⟩]
def state36 : List Endpoint := [⟨247, true, (9653/62500)⟩, ⟨146, false, (568849/1000000)⟩, ⟨569, true, (2657/25000)⟩, ⟨679, true, (127049/1000000)⟩, ⟨79, true, (76783/500000)⟩, ⟨467, true, (103091/1000000)⟩, ⟨368, true, (156397/1000000)⟩, ⟨146, true, (152571/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [24, 3, 31, 5, 17, 45, 44], ⟨17, true, (68459/500000)⟩⟩, ⟨.polynomial 27, [49, 44, 7], ⟨38, true, (342397/1000000)⟩⟩, ⟨.polynomial 28, [49, 1, 35], ⟨14, true, (161459/500000)⟩⟩, ⟨.polynomial 29, [50, 7, 34], ⟨49, true, (169783/500000)⟩⟩, ⟨.polynomial 33, [9, 35, 7], ⟨469, true, (16157/50000)⟩⟩, ⟨.polynomial 12, [43, 1, 42, 2, 13, 27, 34], ⟨169, true, (27597/200000)⟩⟩, ⟨.polynomial 24, [44, 43, 0], ⟨129, true, (64797/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [36, 30, 29, 57, 5, 48, 43], ⟨368, true, (78199/500000)⟩⟩]
def state37 : List Endpoint := [⟨368, true, (78199/500000)⟩, ⟨129, true, (64797/200000)⟩, ⟨169, true, (27597/200000)⟩, ⟨469, true, (16157/50000)⟩, ⟨49, true, (169783/500000)⟩, ⟨14, true, (161459/500000)⟩, ⟨38, true, (342397/1000000)⟩, ⟨17, true, (68459/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨368, true, (78199/500000)⟩, ⟨129, true, (64797/200000)⟩, ⟨469, true, (16157/50000)⟩, ⟨14, true, (161459/500000)⟩, ⟨247, true, (9653/62500)⟩, ⟨569, true, (2657/25000)⟩, ⟨467, true, (103091/1000000)⟩, ⟨469, false, (166277/250000)⟩, ⟨245, false, (344397413377/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 3, 5, 8, 10, 13, 32, 35, 38, 39, 41, 43, 44, 45, 46, 47, 50, 51, 52, 53, 55, 56, 57, 59] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [8, 12, 16, 4, 14, 2, 5], ⟨679, true, (2541/20000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 0,1, true⟩, [8, 0, 11, 7, 4, 21, 20], ⟨17, true, (136919/1000000)⟩⟩, ⟨.polynomial 27, [24, 20, 2], ⟨38, true, (171199/500000)⟩⟩, ⟨.polynomial 28, [24, 1, 14], ⟨14, true, (322919/1000000)⟩⟩]
def state38 : List Endpoint := [⟨14, true, (322919/1000000)⟩, ⟨38, true, (171199/500000)⟩, ⟨17, true, (136919/1000000)⟩, ⟨679, true, (2541/20000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-171199/500000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-322919/1000000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-64797/200000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor18 : Polynomial := [(-1,[6]), (1,[1])]
def factor19 : Polynomial := [(1,[4]),(-1,[3])]
def factor20 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (171199/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((171199/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨14, true, (322919/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((322919/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (64797/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((64797/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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

def terminalBox : Box := [((27747/200000),(549467/1000000)), ((6171/31250),(273727/500000)), ((273177/500000),(86671/100000)), ((92707/200000),(86671/100000)), ((231449/500000),(86671/100000)), ((27483/50000),(174391/200000)), ((6171/31250),(233819/500000)), ((6841/40000),(468697/1000000)), ((25033/62500),(220/251)), ((374081/1000000),(777141/1000000)), ((741809/1000000),1), ((169543/1000000),(31657/55000)), ((17551/125000),(31657/55000)), ((2917/4000),1)]

def box0 : Box := [((4277/31250),(137901/250000)), ((189767/1000000),(550239/1000000)), ((542747/1000000),(434121/500000)), ((459127/1000000),(86927/100000)), ((90853/200000),(86927/100000)), ((546027/1000000),(874523/1000000)), ((189767/1000000),(29389/62500)), ((168383/1000000),(471651/1000000)), ((392823/1000000),(220/251)), ((371439/1000000),(156061/200000)), ((367851/500000),1), ((163433/1000000),(31657/55000)), ((67937/500000),(31657/55000)), ((716879/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(4277/31250)⟩, ⟨1,11,true,(163433/1000000)⟩, ⟨2,0,false,(110713/200000)⟩, ⟨3,0,false,(137901/250000)⟩, ⟨4,1,false,(550239/1000000)⟩, ⟨5,12,true,(67937/500000)⟩, ⟨6,2,false,(434121/500000)⟩, ⟨6,10,true,(367851/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((4277/31250),(137901/250000)), ((189767/1000000),(550239/1000000)), ((542747/1000000),(434121/500000)), ((459127/1000000),(86927/100000)), ((90853/200000),(434121/500000)), ((546027/1000000),(873193/1000000)), ((48539/250000),(117287/250000)), ((169853/1000000),(469879/1000000)), ((392823/1000000),(220/251)), ((371439/1000000),(194663/250000)), ((367851/500000),1), ((163433/1000000),(31657/55000)), ((67937/500000),(31657/55000)), ((723973/1000000),1)]
def cutGroup1 : List Cut := [⟨7,5,false,(873193/1000000)⟩, ⟨7,13,true,(723973/1000000)⟩, ⟨8,9,false,(194663/250000)⟩, ⟨9,7,true,(169853/1000000)⟩, ⟨10,7,false,(469879/1000000)⟩, ⟨11,6,true,(48539/250000)⟩, ⟨12,6,false,(117287/250000)⟩, ⟨13,4,false,(434121/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((8567/62500),(137901/250000)), ((48539/250000),(550239/1000000)), ((542747/1000000),(434121/500000)), ((461627/1000000),(434121/500000)), ((459127/1000000),(434121/500000)), ((546027/1000000),(174603/200000)), ((48539/250000),(117287/250000)), ((169853/1000000),(469879/1000000)), ((99303/250000),(220/251)), ((372909/1000000),(194663/250000)), ((367851/500000),1), ((163433/1000000),(31657/55000)), ((67937/500000),(31657/55000)), ((723973/1000000),1)]
def cutGroup2 : List Cut := [⟨14,0,true,(8567/62500)⟩, ⟨15,5,false,(174603/200000)⟩, ⟨16,8,true,(99303/250000)⟩, ⟨17,9,true,(372909/1000000)⟩, ⟨18,1,true,(48539/250000)⟩, ⟨19,3,false,(434121/500000)⟩, ⟨19,4,true,(459127/1000000)⟩, ⟨20,3,true,(461627/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((34491/250000),(34381/62500)), ((48539/250000),(27433/50000)), ((272397/500000),(433633/500000)), ((461627/1000000),(434121/500000)), ((459127/1000000),(434121/500000)), ((136947/250000),(174603/200000)), ((48539/250000),(117287/250000)), ((169853/1000000),(469879/1000000)), ((99303/250000),(220/251)), ((372909/1000000),(194663/250000)), ((367851/500000),1), ((83797/500000),(31657/55000)), ((13851/100000),(31657/55000)), ((723973/1000000),1)]
def cutGroup3 : List Cut := [⟨21,2,true,(272397/500000)⟩, ⟨21,5,true,(136947/250000)⟩, ⟨0,0,true,(34491/250000)⟩, ⟨1,11,true,(83797/500000)⟩, ⟨3,0,false,(34381/62500)⟩, ⟨4,1,false,(27433/50000)⟩, ⟨5,12,true,(13851/100000)⟩, ⟨6,2,false,(433633/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((34491/250000),(34381/62500)), ((48539/250000),(27433/50000)), ((272397/500000),(433633/500000)), ((461627/1000000),(434121/500000)), ((459127/1000000),(434121/500000)), ((136947/250000),(218139/250000)), ((12273/62500),(7317/15625)), ((34113/200000),(469053/1000000)), ((99303/250000),(220/251)), ((372909/1000000),(777843/1000000)), ((739773/1000000),1), ((83797/500000),(31657/55000)), ((13851/100000),(31657/55000)), ((363521/500000),1)]
def cutGroup4 : List Cut := [⟨6,10,true,(739773/1000000)⟩, ⟨7,5,false,(218139/250000)⟩, ⟨7,13,true,(363521/500000)⟩, ⟨8,9,false,(777843/1000000)⟩, ⟨9,7,true,(34113/200000)⟩, ⟨10,7,false,(469053/1000000)⟩, ⟨11,6,true,(12273/62500)⟩, ⟨12,6,false,(7317/15625)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((34541/250000),(34381/62500)), ((12273/62500),(27433/50000)), ((272397/500000),(433633/500000)), ((461627/1000000),(433633/500000)), ((461627/1000000),(433633/500000)), ((136947/250000),(436193/500000)), ((12273/62500),(7317/15625)), ((34113/200000),(469053/1000000)), ((6241/15625),(220/251)), ((373621/1000000),(777843/1000000)), ((739773/1000000),1), ((83797/500000),(31657/55000)), ((13851/100000),(31657/55000)), ((363521/500000),1)]
def cutGroup5 : List Cut := [⟨13,4,false,(433633/500000)⟩, ⟨14,0,true,(34541/250000)⟩, ⟨15,5,false,(436193/500000)⟩, ⟨16,8,true,(6241/15625)⟩, ⟨17,9,true,(373621/1000000)⟩, ⟨18,1,true,(12273/62500)⟩, ⟨19,3,false,(433633/500000)⟩, ⟨19,4,true,(461627/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((6931/50000),(549467/1000000)), ((12273/62500),(273727/500000)), ((27289/50000),(433633/500000)), ((231449/500000),(433633/500000)), ((461627/1000000),(433633/500000)), ((274501/500000),(436193/500000)), ((12273/62500),(7317/15625)), ((34113/200000),(469053/1000000)), ((6241/15625),(220/251)), ((373621/1000000),(777843/1000000)), ((739773/1000000),1), ((169543/1000000),(31657/55000)), ((17551/125000),(31657/55000)), ((363521/500000),1)]
def cutGroup6 : List Cut := [⟨20,3,true,(231449/500000)⟩, ⟨21,2,true,(27289/50000)⟩, ⟨21,5,true,(274501/500000)⟩, ⟨0,0,true,(6931/50000)⟩, ⟨1,11,true,(169543/1000000)⟩, ⟨3,0,false,(549467/1000000)⟩, ⟨4,1,false,(273727/500000)⟩, ⟨5,12,true,(17551/125000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((6931/50000),(549467/1000000)), ((12273/62500),(273727/500000)), ((27289/50000),(86671/100000)), ((231449/500000),(433633/500000)), ((461627/1000000),(433633/500000)), ((274501/500000),(872053/1000000)), ((6171/31250),(7317/15625)), ((6841/40000),(468697/1000000)), ((6241/15625),(220/251)), ((373621/1000000),(777141/1000000)), ((741809/1000000),1), ((169543/1000000),(31657/55000)), ((17551/125000),(31657/55000)), ((2917/4000),1)]
def cutGroup7 : List Cut := [⟨6,2,false,(86671/100000)⟩, ⟨6,10,true,(741809/1000000)⟩, ⟨7,5,false,(872053/1000000)⟩, ⟨7,13,true,(2917/4000)⟩, ⟨8,9,false,(777141/1000000)⟩, ⟨9,7,true,(6841/40000)⟩, ⟨10,7,false,(468697/1000000)⟩, ⟨11,6,true,(6171/31250)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((27747/200000),(549467/1000000)), ((6171/31250),(273727/500000)), ((27289/50000),(86671/100000)), ((231449/500000),(86671/100000)), ((461627/1000000),(86671/100000)), ((274501/500000),(174391/200000)), ((6171/31250),(233819/500000)), ((6841/40000),(468697/1000000)), ((25033/62500),(220/251)), ((374081/1000000),(777141/1000000)), ((741809/1000000),1), ((169543/1000000),(31657/55000)), ((17551/125000),(31657/55000)), ((2917/4000),1)]
def cutGroup8 : List Cut := [⟨12,6,false,(233819/500000)⟩, ⟨13,4,false,(86671/100000)⟩, ⟨14,0,true,(27747/200000)⟩, ⟨15,5,false,(174391/200000)⟩, ⟨16,8,true,(25033/62500)⟩, ⟨17,9,true,(374081/1000000)⟩, ⟨18,1,true,(6171/31250)⟩, ⟨19,3,false,(86671/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨19,4,true,(231449/500000)⟩, ⟨20,3,true,(92707/200000)⟩, ⟨21,2,true,(273177/500000)⟩, ⟨21,5,true,(27483/50000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  exact coordinate_bounds p hbox hs hstate38


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAPR hBHP hBPS
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRpppmm
