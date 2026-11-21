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

/-! The scalar contradiction of the AB/EF route rpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rpmpmp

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (8,0,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (6,8,5) true, Bracket.fact (6,8,0) true, Bracket.fact (4,6,1) false, Bracket.fact (4,6,9) false, Bracket.fact (4,6,0) false, Bracket.fact (7,2,1) false, Bracket.fact (6,9,3) false, Bracket.fact (7,0,9) false, Bracket.fact (7,0,3) true, Bracket.fact (5,6,3) true, Bracket.fact (6,0,9) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) false hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (4,6,9) false) :: (Bracket.fact (4,6,0) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (5,6,3) true) :: (Bracket.fact (6,0,9) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 6, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨2, .central false, .hull 4, .hull 6, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central false, .hull 2, false, false⟩, ⟨6, .hull 6, .central false, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (6,8,5) true) :: (Bracket.fact (6,8,0) true) :: (Bracket.fact (4,6,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 5, .central false, .hull 3, false, false⟩, ⟨0, .hull 3, .central false, .hull 2, false, true⟩, ⟨5, .hull 6, .central false, .hull 5, false, true⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht19
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb19 = some (Bracket.fact (2,7,9) true))
  let tb20 := (Bracket.fact (2,7,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨28, false, (31657/55000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨249, true, (347/500)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨49, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,2,8) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (1,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,3) 6
def clause : Clause := [[(1,[23]), (-1,[26]), (-1,[236]), (-1,[36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,7⟩
def clause : Clause := [[(-1,[23, 47]), (1,[24, 37]), (-1,[27, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(-1,[234, 146]), (1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 3 2 4 1 9
def clause : Clause := [[(1,[124, 39]), (-1,[149, 23]), (-1,[129, 34]), (-1,[249, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(-1,[256, 39]), (1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 1 6 7
def clause : Clause := [[(-1,[126, 37]), (1,[167, 23]), (-1,[267, 13]), (-1,[127, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 3 2 6 7 9
def clause : Clause := [[(-1,[267, 39]), (1,[679, 23]), (-1,[279, 36]), (-1,[269, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 1 2 4 7 9
def clause : Clause := [[(-1,[247, 19]), (-1,[479, 12]), (-1,[279, 14]), (1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 6 2 3 4 1
def clause : Clause := [[(-1,[234, 16]), (-1,[134, 26]), (-1,[124, 36]), (1,[123, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 6 0 2 4 1
def clause : Clause := [[(1,[24, 136]), (-1,[124, 36]), (-1,[14, 236]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 8 0 2 4 9
def clause : Clause := [[(1,[24, 689]), (-1,[249, 68]), (-1,[49, 268]), (-1,[29, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.supportPent (8,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,4)]),(-1,[(0,2,3)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [((249/1000),[]), (-1,[(2,3,8)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def terms : SignedPoly := [((249/1000),[]), (-1,[(4,5,9)])]
def clause : Clause := [(terms.index facts).getD []]
end C33

namespace C34
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C34

namespace C35
def terms : SignedPoly := earSupportTerms (3,4,5,6,2) true (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C35

namespace C36
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (2,8,9) 6
def clause : Clause := [[(1,[289]), (-1,[268]), (-1,[689]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨2,0,3,6,7⟩
def clause : Clause := [[(-1,[23, 267]), (-1,[26, 237]), (1,[27, 236])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,0,2,3,1⟩
def clause : Clause := [[(-1,[24, 134]), (1,[34, 124]), (-1,[14, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨4,3,1,6,7⟩
def clause : Clause := [[(-1,[134, 467]), (-1,[346, 147]), (1,[347, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 6 2 3 1 7
def clause : Clause := [[(1,[123, 67]), (-1,[137, 26]), (-1,[127, 36]), (-1,[237, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [[(-1,[13, 249]), (-1,[139, 24]), (-1,[19, 234]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 2 4 0 3 6 9
def clause : Clause := [[(-1,[36, 249]), (1,[369, 24]), (-1,[69, 234]), (-1,[39, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 8 9 0 2 4 1
def clause : Clause := [[(-1,[24, 189]), (1,[124, 89]), (-1,[14, 289]), (-1,[12, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,2,3,6)
def clause : Clause := [[(1,[23]), (-1,[36]), (-1,[26]), (-1,[236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,3,4,8)
def clause : Clause := [[(-1,[234]), (1,[248]), (1,[238]), (-1,[348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (1,[136, 24]), (-1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 4 1 0 2 3 9
def clause : Clause := [[(-1,[23, 149]), (-1,[239, 14]), (1,[39, 124]), (-1,[29, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,5,9)
def clause : Clause := [[(-1,[245]), (-1,[259]), (1,[249]), (1,[459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨6,2,4,1,7⟩
def clause : Clause := [[(1,[246, 167]), (-1,[126, 467]), (-1,[267, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.supportPent (2,7,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,6,7,8,9⟩
def clause : Clause := [[(-1,[267, 289]), (1,[268, 279]), (-1,[269, 278])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 5 9 0 2 4 1
def clause : Clause := [[(-1,[24, 159]), (1,[124, 59]), (-1,[14, 259]), (1,[12, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 1) (by decide) hO
      change sarea (W 2) (W 3) (W 8) < 249/1000 at hcap
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C33.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 4) (by decide) hO
      change sarea (W 4) (W 5) (W 9) < 249/1000 at hcap
      norm_num [C33.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C34.terms (by
      have hO := p.occupied_ear 0 0 (by decide) (triangleTests_sound (a := 0) (b := 2) (c := 3) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 0) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C34.terms,SignedPoly.evaluate,Bracket.eval]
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
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,7,4,8,3) false (by decide +kernel) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [11, 58, 54], ⟨236, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [62, 54, 60, 57, 11], ⟨13, true, (9167/62500)⟩⟩, ⟨.polynomial 2, [63, 54, 59, 58, 12], ⟨37, true, (8699/62500)⟩⟩, ⟨.polynomial 3, [64, 46, 62, 50, 10], ⟨24, true, (153241/500000)⟩⟩, ⟨.polynomial 3, [65, 47, 63, 51, 14], ⟨123, true, (9161/31250)⟩⟩, ⟨.polynomial 4, [1, 39, 64, 46, 10], ⟨29, true, (21231/200000)⟩⟩, ⟨.polynomial 5, [1, 48, 51, 49, 8], ⟨234, true, (109379/1000000)⟩⟩, ⟨.polynomial 6, [51, 38, 48, 46, 10], ⟨246, true, (120173/1000000)⟩⟩]
def state0 : List Endpoint := [⟨246, true, (120173/1000000)⟩, ⟨234, true, (109379/1000000)⟩, ⟨29, true, (21231/200000)⟩, ⟨123, true, (9161/31250)⟩, ⟨24, true, (153241/500000)⟩, ⟨37, true, (8699/62500)⟩, ⟨13, true, (9167/62500)⟩, ⟨236, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [4, 26, 60, 51, 16], ⟨247, true, (123567/1000000)⟩⟩, ⟨.polynomial 8, [2, 28, 1, 38, 14], ⟨346, true, (93007/1000000)⟩⟩, ⟨.polynomial 9, [52, 30, 51, 31, 16], ⟨489, true, (106073/1000000)⟩⟩, ⟨.polynomial 10, [70, 28, 60, 54, 19], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 11, [53, 26, 0, 32, 15], ⟨149, true, (97719/1000000)⟩⟩, ⟨.polynomial 12, [0, 74, 1, 69, 54, 11, 18], ⟨39, true, (87549/500000)⟩⟩, ⟨.polynomial 13, [53, 0, 45, 69, 51, 68, 25], ⟨569, true, (188511/1000000)⟩⟩, ⟨.polynomial 14, [51, 12, 48, 13, 50, 69, 26], ⟨167, true, (60603/500000)⟩⟩]
def state1 : List Endpoint := [⟨167, true, (60603/500000)⟩, ⟨569, true, (188511/1000000)⟩, ⟨39, true, (87549/500000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨489, true, (106073/1000000)⟩, ⟨346, true, (93007/1000000)⟩, ⟨247, true, (123567/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [49, 2, 46, 70, 47, 13, 27], ⟨679, true, (63653/500000)⟩⟩, ⟨.polynomial 16, [8, 66, 32, 76, 47, 70, 21], ⟨17, true, (27947/250000)⟩⟩, ⟨.polynomial 17, [11, 68, 47, 76, 61, 72, 25], ⟨46, true, (17301/100000)⟩⟩, ⟨.polynomial 18, [12, 1, 48, 76, 14, 71, 24], ⟨37, true, (180153/1000000)⟩⟩, ⟨.polynomial 19, [73, 58, 38, 80, 72, 60, 26], ⟨17, true, (112813/1000000)⟩⟩, ⟨.polynomial 20, [64, 75, 74, 67, 80, 11, 31], ⟨136, true, (143679/1000000)⟩⟩, ⟨.polynomial 21, [63, 70, 73, 54, 16, 38, 32], ⟨689, true, (145451/1000000)⟩⟩, ⟨.polynomial 22, [81, 4, 15], ⟨24, true, (386183/1000000)⟩⟩]
def state2 : List Endpoint := [⟨24, true, (386183/1000000)⟩, ⟨689, true, (145451/1000000)⟩, ⟨136, true, (143679/1000000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨37, true, (180153/1000000)⟩, ⟨46, true, (17301/100000)⟩, ⟨17, true, (27947/250000)⟩, ⟨679, true, (63653/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [76, 3, 42], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 24, [71, 61, 3], ⟨123, true, (329679/1000000)⟩⟩, ⟨.polynomial 25, [17, 64, 48], ⟨245, true, (309567/1000000)⟩⟩, ⟨.polynomial 26, [66, 58, 12], ⟨259, true, (374511/1000000)⟩⟩, ⟨.polynomial 27, [64, 61, 12], ⟨127, true, (153603/500000)⟩⟩, ⟨.polynomial 28, [62, 60, 12], ⟨279, true, (156653/500000)⟩⟩, ⟨.polynomial 29, [62, 61, 7], ⟨289, true, (331451/1000000)⟩⟩, ⟨.polynomial 30, [0, 40], ⟨89, true, (144963/1000000)⟩⟩]
def state3 : List Endpoint := [⟨89, true, (144963/1000000)⟩, ⟨289, true, (331451/1000000)⟩, ⟨279, true, (156653/500000)⟩, ⟨127, true, (153603/500000)⟩, ⟨259, true, (374511/1000000)⟩, ⟨245, true, (309567/1000000)⟩, ⟨123, true, (329679/1000000)⟩, ⟨14, true, (298813/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨89, true, (144963/1000000)⟩, ⟨289, true, (331451/1000000)⟩, ⟨279, true, (156653/500000)⟩, ⟨127, true, (153603/500000)⟩, ⟨259, true, (374511/1000000)⟩, ⟨245, true, (309567/1000000)⟩, ⟨123, true, (329679/1000000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨24, true, (386183/1000000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨37, true, (180153/1000000)⟩, ⟨46, true, (17301/100000)⟩, ⟨149, true, (97719/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨489, true, (106073/1000000)⟩, ⟨247, true, (123567/1000000)⟩, ⟨246, true, (120173/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (279/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 19, 20, 21, 23, 24, 31, 32, 33, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 68, 70, 71, 73, 75, 77, 78, 81, 84, 86, 90, 91, 93] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [58], ⟨234, true, (279/1000)⟩⟩, ⟨.polynomial 32, [], ⟨238, false, (249/1000)⟩⟩, ⟨.polynomial 33, [], ⟨459, false, (249/1000)⟩⟩, ⟨.polynomial 34, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [31, 56, 59, 60, 11, 54, 46], ⟨146, true, (102641/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [32, 57, 60, 61, 59, 20, 46], ⟨467, true, (99559/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [33, 58, 61, 62, 15, 9, 45], ⟨167, true, (28643/200000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [34, 59, 62, 63, 7, 8, 44], ⟨689, true, (38829/250000)⟩⟩]
def state4 : List Endpoint := [⟨689, true, (38829/250000)⟩, ⟨167, true, (28643/200000)⟩, ⟨467, true, (99559/1000000)⟩, ⟨146, true, (102641/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [33, 40, 17, 62, 66, 7, 14], ⟨237, true, (285259/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [34, 41, 18, 63, 17, 59], ⟨247, true, (133411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [33, 45, 57, 0, 23, 22, 40], ⟨179, true, (47101/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [33, 6, 57, 27, 60, 23], ⟨469, true, (169239/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [34, 7, 58, 28, 16, 45, 42], ⟨569, true, (7027/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 0,2, true⟩, [35, 45, 16, 3, 39, 9], ⟨27, false, (17177/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 3,4, false⟩, [36, 46, 17, 4, 13, 56], ⟨347, true, (94203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [36, 3, 58, 31, 72, 22, 68], ⟨16, true, (114837/1000000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (114837/1000000)⟩, ⟨347, true, (94203/1000000)⟩, ⟨27, false, (17177/31250)⟩, ⟨569, true, (7027/31250)⟩, ⟨469, true, (169239/500000)⟩, ⟨179, true, (47101/500000)⟩, ⟨247, true, (133411/1000000)⟩, ⟨237, true, (285259/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [37, 47, 18, 6, 73, 23, 69], ⟨17, true, (20821/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [37, 4, 60, 65, 22, 66], ⟨246, true, (30987/250000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [38, 5, 61, 66, 40, 54, 30], ⟨146, false, (79083/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,6, false⟩, [38, 51, 58, 4, 74, 30, 3], ⟨67, true, (25959/250000)⟩⟩, ⟨.polynomial 35, [19, 37], ⟨346, true, (229677/1000000)⟩⟩, ⟨.polynomial 36, [77, 32, 3], ⟨24, true, (194979/500000)⟩⟩, ⟨.polynomial 37, [78, 2, 67], ⟨27, true, (72459/250000)⟩⟩, ⟨.polynomial 38, [77, 6, 55], ⟨14, true, (44071/125000)⟩⟩]
def state6 : List Endpoint := [⟨14, true, (44071/125000)⟩, ⟨27, true, (72459/250000)⟩, ⟨24, true, (194979/500000)⟩, ⟨346, true, (229677/1000000)⟩, ⟨67, true, (25959/250000)⟩, ⟨146, false, (79083/125000)⟩, ⟨246, true, (30987/250000)⟩, ⟨17, true, (20821/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 39, [14, 71, 59], ⟨245, true, (319411/1000000)⟩⟩, ⟨.polynomial 40, [73, 68, 12], ⟨259, true, (25679/62500)⟩⟩, ⟨.polynomial 41, [72, 71, 19], ⟨127, true, (65843/200000)⟩⟩, ⟨.polynomial 42, [71, 70, 19], ⟨289, true, (85329/250000)⟩⟩, ⟨.polynomial 43, [86, 73, 84, 19, 14], ⟨236, true, (95469/1000000)⟩⟩, ⟨.polynomial 6, [4, 72, 78, 77, 49], ⟨246, true, (31291/250000)⟩⟩, ⟨.polynomial 44, [8, 72, 6, 29, 52], ⟨34, true, (301053/1000000)⟩⟩, ⟨.polynomial 7, [9, 63, 85, 81, 56], ⟨247, true, (133877/1000000)⟩⟩]
def state7 : List Endpoint := [⟨247, true, (133877/1000000)⟩, ⟨34, true, (301053/1000000)⟩, ⟨246, true, (31291/250000)⟩, ⟨236, true, (95469/1000000)⟩, ⟨289, true, (85329/250000)⟩, ⟨127, true, (65843/200000)⟩, ⟨259, true, (25679/62500)⟩, ⟨245, true, (319411/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 45, [31, 46, 81, 72, 50], ⟨248, true, (28039/250000)⟩⟩, ⟨.polynomial 9, [0, 66, 82, 67, 56], ⟨489, true, (21731/200000)⟩⟩, ⟨.polynomial 46, [76, 28, 13, 66, 15], ⟨347, true, (2011/20000)⟩⟩, ⟨.polynomial 47, [92, 77, 11, 41, 57], ⟨13, true, (35529/200000)⟩⟩, ⟨.polynomial 10, [93, 48, 89, 86, 61], ⟨129, true, (97783/1000000)⟩⟩, ⟨.polynomial 11, [86, 67, 0, 70, 57], ⟨149, true, (97791/1000000)⟩⟩, ⟨.polynomial 12, [0, 96, 1, 7, 87, 2, 60], ⟨39, true, (205371/1000000)⟩⟩, ⟨.polynomial 14, [85, 49, 84, 3, 12, 94, 66], ⟨167, true, (73709/500000)⟩⟩]
def state8 : List Endpoint := [⟨167, true, (73709/500000)⟩, ⟨39, true, (205371/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨13, true, (35529/200000)⟩, ⟨347, true, (2011/20000)⟩, ⟨489, true, (21731/200000)⟩, ⟨248, true, (28039/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨167, true, (73709/500000)⟩, ⟨39, true, (205371/1000000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨13, true, (35529/200000)⟩, ⟨347, true, (2011/20000)⟩, ⟨489, true, (21731/200000)⟩, ⟨247, true, (133877/1000000)⟩, ⟨246, true, (31291/250000)⟩, ⟨236, true, (95469/1000000)⟩, ⟨289, true, (85329/250000)⟩, ⟨127, true, (65843/200000)⟩, ⟨259, true, (25679/62500)⟩, ⟨14, true, (44071/125000)⟩, ⟨27, true, (72459/250000)⟩, ⟨24, true, (194979/500000)⟩, ⟨346, true, (229677/1000000)⟩, ⟨17, true, (20821/125000)⟩, ⟨16, true, (114837/1000000)⟩, ⟨179, true, (47101/500000)⟩, ⟨237, true, (285259/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨279, true, (156653/500000)⟩, ⟨123, true, (329679/1000000)⟩, ⟨37, true, (180153/1000000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨139, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 23, 24, 29, 31, 36, 37, 38, 39, 42, 46, 50, 57, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 15, [52, 1, 25, 61, 50, 27, 35], ⟨679, true, (74977/500000)⟩⟩, ⟨.polynomial 17, [25, 19, 50, 63, 58, 62, 34], ⟨46, true, (206143/1000000)⟩⟩, ⟨.polynomial 48, [49, 64, 13, 63, 22, 20, 35], ⟨67, true, (109129/1000000)⟩⟩, ⟨.polynomial 49, [5, 65, 6, 1, 59, 21, 34], ⟨69, true, (1243/10000)⟩⟩, ⟨.polynomial 18, [28, 21, 53, 18, 30, 64, 35], ⟨37, true, (114173/500000)⟩⟩, ⟨.polynomial 50, [9, 61, 51, 20, 64, 29, 36], ⟨39, true, (211637/1000000)⟩⟩, ⟨.polynomial 51, [67, 62, 2, 30, 0, 14, 40], ⟨369, true, (182189/1000000)⟩⟩, ⟨.polynomial 20, [64, 68, 20, 16, 70, 23, 41], ⟨136, true, (173277/1000000)⟩⟩]
def state9 : List Endpoint := [⟨136, true, (173277/1000000)⟩, ⟨369, true, (182189/1000000)⟩, ⟨39, true, (211637/1000000)⟩, ⟨37, true, (114173/500000)⟩, ⟨69, true, (1243/10000)⟩, ⟨67, true, (109129/1000000)⟩, ⟨46, true, (206143/1000000)⟩, ⟨679, true, (74977/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [23, 27, 21, 33, 71, 47, 39], ⟨79, true, (35561/200000)⟩⟩, ⟨.polynomial 53, [24, 45, 22, 19, 72, 15, 40], ⟨89, true, (95099/500000)⟩⟩, ⟨.polynomial 54, [72, 71, 19], ⟨23, true, (281469/1000000)⟩⟩, ⟨.polynomial 55, [26, 32, 42], ⟨14, false, (735537/1000000)⟩⟩, ⟨.polynomial 22, [74, 10, 20], ⟨24, true, (424307/1000000)⟩⟩, ⟨.polynomial 56, [75, 10, 65], ⟨27, true, (295129/1000000)⟩⟩, ⟨.polynomial 57, [74, 5, 53], ⟨49, true, (72761/200000)⟩⟩, ⟨.polynomial 58, [39, 38, 63], ⟨248, true, (123/1000)⟩⟩]
def state10 : List Endpoint := [⟨248, true, (123/1000)⟩, ⟨49, true, (72761/200000)⟩, ⟨27, true, (295129/1000000)⟩, ⟨24, true, (424307/1000000)⟩, ⟨14, false, (735537/1000000)⟩, ⟨23, true, (281469/1000000)⟩, ⟨89, true, (95099/500000)⟩, ⟨79, true, (35561/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 24, [25, 69, 8], ⟨123, true, (180873/500000)⟩⟩, ⟨.polynomial 59, [26, 67, 10], ⟨239, true, (185329/500000)⟩⟩, ⟨.polynomial 25, [25, 72, 61], ⟨245, true, (319877/1000000)⟩⟩, ⟨.polynomial 27, [72, 71, 19], ⟨127, true, (166709/500000)⟩⟩, ⟨.polynomial 28, [72, 70, 19], ⟨279, true, (167977/500000)⟩⟩, ⟨.polynomial 31, [10], ⟨234, true, (281469/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [57, 31, 83, 84, 8, 17], ⟨67, true, (56163/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [58, 32, 84, 85, 36, 80, 72], ⟨146, true, (441249/1000000)⟩⟩]
def state11 : List Endpoint := [⟨146, true, (441249/1000000)⟩, ⟨67, true, (56163/500000)⟩, ⟨234, true, (281469/1000000)⟩, ⟨279, true, (167977/500000)⟩, ⟨127, true, (166709/500000)⟩, ⟨245, true, (319877/1000000)⟩, ⟨239, true, (185329/500000)⟩, ⟨123, true, (180873/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [59, 33, 85, 86, 84, 31, 29], ⟨467, true, (103391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [60, 34, 86, 87, 42, 5, 72], ⟨167, true, (160793/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [61, 35, 87, 88, 16, 36, 71], ⟨689, true, (167693/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [15, 67, 44, 87, 16, 5, 10], ⟨237, true, (291619/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 68, 45, 88, 15, 85], ⟨247, true, (35349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [61, 72, 83, 0, 32, 31, 67], ⟨179, true, (9429/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [61, 6, 83, 38, 86, 32], ⟨469, true, (363341/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 7, 84, 39, 43, 72, 69], ⟨569, true, (12651/50000)⟩⟩]
def state12 : List Endpoint := [⟨569, true, (12651/50000)⟩, ⟨469, true, (363341/1000000)⟩, ⟨179, true, (9429/100000)⟩, ⟨247, true, (35349/250000)⟩, ⟨237, true, (291619/1000000)⟩, ⟨689, true, (167693/1000000)⟩, ⟨167, true, (160793/1000000)⟩, ⟨467, true, (103391/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨569, true, (12651/50000)⟩, ⟨469, true, (363341/1000000)⟩, ⟨179, true, (9429/100000)⟩, ⟨247, true, (35349/250000)⟩, ⟨237, true, (291619/1000000)⟩, ⟨689, true, (167693/1000000)⟩, ⟨167, true, (160793/1000000)⟩, ⟨467, true, (103391/1000000)⟩, ⟨67, true, (56163/500000)⟩, ⟨234, true, (281469/1000000)⟩, ⟨279, true, (167977/500000)⟩, ⟨127, true, (166709/500000)⟩, ⟨245, true, (319877/1000000)⟩, ⟨239, true, (185329/500000)⟩, ⟨248, true, (123/1000)⟩, ⟨49, true, (72761/200000)⟩, ⟨14, false, (735537/1000000)⟩, ⟨136, true, (173277/1000000)⟩, ⟨369, true, (182189/1000000)⟩, ⟨37, true, (114173/500000)⟩, ⟨46, true, (206143/1000000)⟩, ⟨679, true, (74977/500000)⟩, ⟨149, true, (97791/1000000)⟩, ⟨129, true, (97783/1000000)⟩, ⟨246, true, (31291/250000)⟩, ⟨14, true, (44071/125000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 20, 24, 25, 27, 30, 31, 34, 35, 40, 45, 53, 54, 55, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 2,9, false⟩, [32, 41, 11, 3, 31, 23], ⟨279, false, (156581/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [32, 2, 51, 25, 64, 26, 60], ⟨16, true, (120541/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [33, 42, 12, 5, 65, 27, 61], ⟨17, true, (19249/100000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [33, 3, 53, 58, 15, 59], ⟨246, true, (125221/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [34, 4, 54, 59, 36, 49, 26], ⟨146, false, (126531/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [4, 26, 55, 57, 9, 18], ⟨236, true, (49169/500000)⟩⟩, ⟨.polynomial 35, [15, 35], ⟨346, true, (231709/1000000)⟩⟩, ⟨.polynomial 0, [69, 68, 1], ⟨23, true, (142169/500000)⟩⟩]
def state13 : List Endpoint := [⟨23, true, (142169/500000)⟩, ⟨346, true, (231709/1000000)⟩, ⟨236, true, (49169/500000)⟩, ⟨146, false, (126531/200000)⟩, ⟨246, true, (125221/1000000)⟩, ⟨17, true, (19249/100000)⟩, ⟨16, true, (120541/1000000)⟩, ⟨279, false, (156581/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 36, [70, 28, 4], ⟨24, true, (106091/250000)⟩⟩, ⟨.polynomial 37, [71, 17, 61], ⟨27, true, (149163/500000)⟩⟩, ⟨.polynomial 38, [70, 7, 51], ⟨14, true, (37849/100000)⟩⟩, ⟨.polynomial 60, [5, 64, 28], ⟨123, true, (72923/200000)⟩⟩, ⟨.polynomial 61, [6, 62, 30], ⟨239, true, (373527/1000000)⟩⟩, ⟨.polynomial 39, [16, 67, 57], ⟨245, true, (81849/250000)⟩⟩, ⟨.polynomial 40, [69, 64, 14], ⟨259, true, (21951/50000)⟩⟩, ⟨.polynomial 41, [68, 67, 21], ⟨127, true, (346793/1000000)⟩⟩]
def state14 : List Endpoint := [⟨127, true, (346793/1000000)⟩, ⟨259, true, (21951/50000)⟩, ⟨245, true, (81849/250000)⟩, ⟨239, true, (373527/1000000)⟩, ⟨123, true, (72923/200000)⟩, ⟨14, true, (37849/100000)⟩, ⟨27, true, (149163/500000)⟩, ⟨24, true, (106091/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 42, [67, 66, 21], ⟨289, true, (353693/1000000)⟩⟩, ⟨.polynomial 4, [8, 40, 80, 73, 49], ⟨29, true, (120979/1000000)⟩⟩, ⟨.polynomial 62, [22, 68, 5, 70, 17], ⟨236, true, (24691/250000)⟩⟩, ⟨.polynomial 6, [5, 69, 75, 74, 49], ⟨246, true, (2523/20000)⟩⟩, ⟨.polynomial 44, [11, 69, 9, 29, 52], ⟨34, true, (327031/1000000)⟩⟩, ⟨.polynomial 7, [12, 62, 81, 78, 37], ⟨247, true, (141403/1000000)⟩⟩, ⟨.polynomial 9, [36, 64, 78, 65, 55], ⟨489, true, (110117/1000000)⟩⟩, ⟨.polynomial 46, [72, 30, 16, 64, 18], ⟨347, true, (103421/1000000)⟩⟩]
def state15 : List Endpoint := [⟨347, true, (103421/1000000)⟩, ⟨489, true, (110117/1000000)⟩, ⟨247, true, (141403/1000000)⟩, ⟨34, true, (327031/1000000)⟩, ⟨246, true, (2523/20000)⟩, ⟨236, true, (24691/250000)⟩, ⟨29, true, (120979/1000000)⟩, ⟨289, true, (353693/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 47, [87, 73, 13, 12, 56], ⟨13, true, (202481/1000000)⟩⟩, ⟨.polynomial 10, [88, 47, 84, 82, 41], ⟨129, true, (6257/62500)⟩⟩, ⟨.polynomial 11, [82, 65, 0, 68, 56], ⟨149, true, (98079/1000000)⟩⟩, ⟨.polynomial 12, [0, 19, 1, 6, 83, 2, 59], ⟨39, true, (57373/250000)⟩⟩, ⟨.polynomial 15, [80, 0, 38, 89, 78, 47, 64], ⟨679, true, (170331/1000000)⟩⟩, ⟨.polynomial 63, [82, 89, 81, 18, 13, 49, 64], ⟨167, true, (33431/200000)⟩⟩, ⟨.polynomial 17, [39, 28, 79, 92, 87, 91, 64], ⟨46, true, (41801/200000)⟩⟩, ⟨.polynomial 48, [78, 93, 15, 92, 35, 29, 65], ⟨67, true, (115233/1000000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (115233/1000000)⟩, ⟨46, true, (41801/200000)⟩, ⟨167, true, (33431/200000)⟩, ⟨679, true, (170331/1000000)⟩, ⟨39, true, (57373/250000)⟩, ⟨149, true, (98079/1000000)⟩, ⟨129, true, (6257/62500)⟩, ⟨13, true, (202481/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, true, (115233/1000000)⟩, ⟨46, true, (41801/200000)⟩, ⟨167, true, (33431/200000)⟩, ⟨679, true, (170331/1000000)⟩, ⟨149, true, (98079/1000000)⟩, ⟨129, true, (6257/62500)⟩, ⟨13, true, (202481/1000000)⟩, ⟨347, true, (103421/1000000)⟩, ⟨489, true, (110117/1000000)⟩, ⟨247, true, (141403/1000000)⟩, ⟨246, true, (2523/20000)⟩, ⟨236, true, (24691/250000)⟩, ⟨29, true, (120979/1000000)⟩, ⟨289, true, (353693/1000000)⟩, ⟨259, true, (21951/50000)⟩, ⟨239, true, (373527/1000000)⟩, ⟨123, true, (72923/200000)⟩, ⟨14, true, (37849/100000)⟩, ⟨27, true, (149163/500000)⟩, ⟨24, true, (106091/250000)⟩, ⟨23, true, (142169/500000)⟩, ⟨17, true, (19249/100000)⟩, ⟨16, true, (120541/1000000)⟩, ⟨179, true, (9429/100000)⟩, ⟨234, true, (281469/1000000)⟩, ⟨279, true, (167977/500000)⟩, ⟨49, true, (72761/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24, 29, 30, 34, 41, 42, 47, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [4, 62, 5, 1, 56, 22, 33], ⟨69, true, (64861/500000)⟩⟩, ⟨.polynomial 18, [25, 22, 50, 19, 17, 61, 34], ⟨37, true, (244957/1000000)⟩⟩, ⟨.polynomial 64, [26, 61, 51, 14, 18, 28, 35], ⟨39, true, (119893/500000)⟩⟩, ⟨.polynomial 65, [9, 13, 25, 27, 64, 60, 38], ⟨136, true, (179729/1000000)⟩⟩, ⟨.polynomial 51, [65, 60, 3, 28, 1, 14, 39], ⟨369, true, (38059/200000)⟩⟩, ⟨.polynomial 66, [25, 9, 20, 22, 17, 54, 38], ⟨39, true, (50339/200000)⟩⟩, ⟨.polynomial 52, [25, 29, 23, 31, 69, 46, 39], ⟨79, true, (200591/1000000)⟩⟩, ⟨.polynomial 53, [26, 44, 24, 20, 70, 15, 40], ⟨89, true, (209443/1000000)⟩⟩]
def state17 : List Endpoint := [⟨89, true, (209443/1000000)⟩, ⟨79, true, (200591/1000000)⟩, ⟨39, true, (50339/200000)⟩, ⟨369, true, (38059/200000)⟩, ⟨136, true, (179729/1000000)⟩, ⟨39, true, (119893/500000)⟩, ⟨37, true, (244957/1000000)⟩, ⟨69, true, (64861/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 54, [70, 69, 19], ⟨23, true, (71191/250000)⟩⟩, ⟨.polynomial 55, [28, 36, 42], ⟨14, false, (701131/1000000)⟩⟩, ⟨.polynomial 22, [72, 11, 20], ⟨24, true, (85631/200000)⟩⟩, ⟨.polynomial 56, [73, 11, 63], ⟨27, true, (301233/1000000)⟩⟩, ⟨.polynomial 57, [72, 5, 52], ⟨49, true, (386591/1000000)⟩⟩, ⟨.polynomial 58, [37, 42, 61], ⟨248, true, (125469/1000000)⟩⟩, ⟨.polynomial 24, [25, 67, 10], ⟨123, true, (371493/1000000)⟩⟩, ⟨.polynomial 59, [26, 65, 10], ⟨239, true, (382059/1000000)⟩⟩]
def state18 : List Endpoint := [⟨239, true, (382059/1000000)⟩, ⟨123, true, (371493/1000000)⟩, ⟨248, true, (125469/1000000)⟩, ⟨49, true, (386591/1000000)⟩, ⟨27, true, (301233/1000000)⟩, ⟨24, true, (85631/200000)⟩, ⟨14, false, (701131/1000000)⟩, ⟨23, true, (71191/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 67, [48, 30, 44], ⟨245, false, (27459/40000)⟩⟩, ⟨.polynomial 27, [70, 69, 19], ⟨127, true, (70631/200000)⟩⟩, ⟨.polynomial 28, [70, 68, 21], ⟨279, true, (356331/1000000)⟩⟩, ⟨.polynomial 31, [10], ⟨234, true, (71191/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [56, 31, 81, 82, 8, 18], ⟨67, true, (117201/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [57, 32, 82, 83, 38, 78, 70], ⟨146, true, (456047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [58, 33, 83, 84, 82, 31, 29], ⟨467, true, (52811/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [59, 34, 84, 85, 44, 5, 70], ⟨167, true, (34299/200000)⟩⟩]
def state19 : List Endpoint := [⟨167, true, (34299/200000)⟩, ⟨467, true, (52811/500000)⟩, ⟨146, true, (456047/1000000)⟩, ⟨67, true, (117201/1000000)⟩, ⟨234, true, (71191/250000)⟩, ⟨279, true, (356331/1000000)⟩, ⟨127, true, (70631/200000)⟩, ⟨245, false, (27459/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [60, 35, 85, 86, 16, 37, 70], ⟨689, true, (87737/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [15, 66, 46, 85, 16, 5, 10], ⟨237, true, (296267/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 67, 47, 86, 15, 83], ⟨247, true, (29769/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [17, 68, 48, 87, 39, 59, 32], ⟨279, false, (614647/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [11, 72, 82, 1, 33, 32, 67], ⟨179, true, (94651/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [62, 7, 82, 39, 85, 33], ⟨469, true, (375209/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [63, 8, 83, 40, 44, 72, 69], ⟨569, true, (273037/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 1, 81, 41, 94, 48, 90], ⟨16, true, (123291/1000000)⟩⟩]
def state20 : List Endpoint := [⟨16, true, (123291/1000000)⟩, ⟨569, true, (273037/1000000)⟩, ⟨469, true, (375209/1000000)⟩, ⟨179, true, (94651/1000000)⟩, ⟨279, false, (614647/1000000)⟩, ⟨247, true, (29769/200000)⟩, ⟨237, true, (296267/1000000)⟩, ⟨689, true, (87737/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨16, true, (123291/1000000)⟩, ⟨569, true, (273037/1000000)⟩, ⟨179, true, (94651/1000000)⟩, ⟨279, false, (614647/1000000)⟩, ⟨247, true, (29769/200000)⟩, ⟨237, true, (296267/1000000)⟩, ⟨689, true, (87737/500000)⟩, ⟨167, true, (34299/200000)⟩, ⟨467, true, (52811/500000)⟩, ⟨67, true, (117201/1000000)⟩, ⟨234, true, (71191/250000)⟩, ⟨279, true, (356331/1000000)⟩, ⟨245, false, (27459/40000)⟩, ⟨239, true, (382059/1000000)⟩, ⟨248, true, (125469/1000000)⟩, ⟨49, true, (386591/1000000)⟩, ⟨14, false, (701131/1000000)⟩, ⟨39, true, (50339/200000)⟩, ⟨369, true, (38059/200000)⟩, ⟨136, true, (179729/1000000)⟩, ⟨37, true, (244957/1000000)⟩, ⟨46, true, (41801/200000)⟩, ⟨679, true, (170331/1000000)⟩, ⟨149, true, (98079/1000000)⟩, ⟨129, true, (6257/62500)⟩, ⟨14, true, (37849/100000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 22, 26, 27, 28, 30, 33, 35, 36, 37, 49, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [31, 39, 11, 4, 62, 25, 58], ⟨17, true, (209063/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [31, 2, 50, 55, 33, 45, 24], ⟨146, false, (632619/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [5, 24, 51, 53, 7, 15], ⟨236, true, (20527/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 25, 52, 54, 7, 58], ⟨246, true, (127527/1000000)⟩⟩, ⟨.polynomial 35, [14, 33], ⟨346, true, (117211/500000)⟩⟩, ⟨.polynomial 0, [66, 65, 2], ⟨23, true, (57727/200000)⟩⟩, ⟨.polynomial 36, [67, 27, 2], ⟨24, true, (107383/250000)⟩⟩, ⟨.polynomial 37, [68, 16, 58], ⟨27, true, (303201/1000000)⟩⟩]
def state21 : List Endpoint := [⟨27, true, (303201/1000000)⟩, ⟨24, true, (107383/250000)⟩, ⟨23, true, (57727/200000)⟩, ⟨346, true, (117211/500000)⟩, ⟨246, true, (127527/1000000)⟩, ⟨236, true, (20527/200000)⟩, ⟨146, false, (632619/1000000)⟩, ⟨17, true, (209063/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 38, [67, 7, 48], ⟨14, true, (395063/1000000)⟩⟩, ⟨.polynomial 60, [6, 61, 28], ⟨123, true, (93841/250000)⟩⟩, ⟨.polynomial 61, [7, 59, 28], ⟨239, true, (38593/100000)⟩⟩, ⟨.polynomial 40, [65, 60, 12], ⟨259, true, (459037/1000000)⟩⟩, ⟨.polynomial 41, [64, 63, 19], ⟨127, true, (71499/200000)⟩⟩, ⟨.polynomial 42, [63, 62, 19], ⟨289, true, (180737/500000)⟩⟩, ⟨.polynomial 4, [7, 38, 76, 69, 46], ⟨29, true, (122697/1000000)⟩⟩, ⟨.polynomial 62, [20, 64, 4, 66, 18], ⟨236, true, (5161/50000)⟩⟩]
def state22 : List Endpoint := [⟨236, true, (5161/50000)⟩, ⟨29, true, (122697/1000000)⟩, ⟨289, true, (180737/500000)⟩, ⟨127, true, (71499/200000)⟩, ⟨259, true, (459037/1000000)⟩, ⟨239, true, (38593/100000)⟩, ⟨123, true, (93841/250000)⟩, ⟨14, true, (395063/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 7, [9, 56, 75, 72, 32], ⟨247, true, (37257/250000)⟩⟩, ⟨.polynomial 9, [31, 58, 72, 59, 29], ⟨489, true, (111017/1000000)⟩⟩, ⟨.polynomial 46, [66, 26, 13, 58, 16], ⟨347, true, (52661/500000)⟩⟩, ⟨.polynomial 47, [81, 67, 10, 9, 51], ⟨13, true, (10711/50000)⟩⟩, ⟨.polynomial 10, [82, 43, 78, 76, 36], ⟨129, true, (105063/1000000)⟩⟩, ⟨.polynomial 11, [76, 59, 0, 62, 51], ⟨149, true, (9869/100000)⟩⟩, ⟨.polynomial 14, [74, 42, 73, 2, 9, 82, 57], ⟨167, true, (4381/25000)⟩⟩, ⟨.polynomial 15, [74, 40, 34, 83, 72, 43, 58], ⟨679, true, (22879/125000)⟩⟩]
def state23 : List Endpoint := [⟨679, true, (22879/125000)⟩, ⟨167, true, (4381/25000)⟩, ⟨149, true, (9869/100000)⟩, ⟨129, true, (105063/1000000)⟩, ⟨13, true, (10711/50000)⟩, ⟨347, true, (52661/500000)⟩, ⟨489, true, (111017/1000000)⟩, ⟨247, true, (37257/250000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 17, [34, 24, 72, 85, 80, 84, 57], ⟨46, true, (210793/1000000)⟩⟩, ⟨.polynomial 48, [71, 86, 12, 85, 30, 25, 58], ⟨67, true, (14853/125000)⟩⟩, ⟨.polynomial 49, [4, 87, 5, 1, 81, 26, 58], ⟨69, true, (133359/1000000)⟩⟩, ⟨.polynomial 18, [37, 26, 75, 19, 17, 86, 59], ⟨37, true, (254567/1000000)⟩⟩, ⟨.polynomial 64, [38, 86, 76, 13, 18, 43, 60], ⟨39, true, (255187/1000000)⟩⟩, ⟨.polynomial 51, [89, 84, 2, 39, 0, 25, 63], ⟨369, true, (9787/50000)⟩⟩, ⟨.polynomial 20, [86, 90, 21, 14, 92, 25, 64], ⟨136, true, (92117/500000)⟩⟩, ⟨.polynomial 66, [25, 9, 20, 22, 16, 79, 63], ⟨39, true, (132931/500000)⟩⟩]
def state24 : List Endpoint := [⟨39, true, (132931/500000)⟩, ⟨136, true, (92117/500000)⟩, ⟨369, true, (9787/50000)⟩, ⟨39, true, (255187/1000000)⟩, ⟨37, true, (254567/1000000)⟩, ⟨69, true, (133359/1000000)⟩, ⟨67, true, (14853/125000)⟩, ⟨46, true, (210793/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨39, true, (132931/500000)⟩, ⟨136, true, (92117/500000)⟩, ⟨369, true, (9787/50000)⟩, ⟨37, true, (254567/1000000)⟩, ⟨67, true, (14853/125000)⟩, ⟨46, true, (210793/1000000)⟩, ⟨679, true, (22879/125000)⟩, ⟨167, true, (4381/25000)⟩, ⟨149, true, (9869/100000)⟩, ⟨129, true, (105063/1000000)⟩, ⟨347, true, (52661/500000)⟩, ⟨489, true, (111017/1000000)⟩, ⟨247, true, (37257/250000)⟩, ⟨236, true, (5161/50000)⟩, ⟨29, true, (122697/1000000)⟩, ⟨289, true, (180737/500000)⟩, ⟨259, true, (459037/1000000)⟩, ⟨14, true, (395063/1000000)⟩, ⟨24, true, (107383/250000)⟩, ⟨246, true, (127527/1000000)⟩, ⟨17, true, (209063/1000000)⟩, ⟨179, true, (94651/1000000)⟩, ⟨234, true, (71191/250000)⟩, ⟨279, true, (356331/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 23, 25, 28, 31, 34, 42, 43, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 52, [18, 21, 17, 23, 60, 37, 30], ⟨79, true, (216861/1000000)⟩⟩, ⟨.polynomial 53, [19, 35, 18, 16, 61, 12, 31], ⟨89, true, (110141/500000)⟩⟩, ⟨.polynomial 54, [61, 60, 15], ⟨23, true, (14461/50000)⟩⟩, ⟨.polynomial 55, [21, 27, 33], ⟨14, false, (695963/1000000)⟩⟩, ⟨.polynomial 22, [63, 9, 23], ⟨24, true, (10783/25000)⟩⟩, ⟨.polynomial 56, [64, 9, 54], ⟨27, true, (38103/125000)⟩⟩, ⟨.polynomial 57, [63, 5, 43], ⟨49, true, (402861/1000000)⟩⟩, ⟨.polynomial 58, [29, 33, 52], ⟨248, true, (32191/250000)⟩⟩]
def state25 : List Endpoint := [⟨248, true, (32191/250000)⟩, ⟨49, true, (402861/1000000)⟩, ⟨27, true, (38103/125000)⟩, ⟨24, true, (10783/25000)⟩, ⟨14, false, (695963/1000000)⟩, ⟨23, true, (14461/50000)⟩, ⟨89, true, (110141/500000)⟩, ⟨79, true, (216861/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 24, [21, 58, 9], ⟨123, true, (190227/500000)⟩⟩, ⟨.polynomial 59, [22, 56, 11], ⟨239, true, (9799/25000)⟩⟩, ⟨.polynomial 67, [39, 26, 35], ⟨245, false, (333229/500000)⟩⟩, ⟨.polynomial 27, [61, 60, 18], ⟨127, true, (9031/25000)⟩⟩, ⟨.polynomial 28, [61, 59, 18], ⟨279, true, (46129/125000)⟩⟩, ⟨.polynomial 31, [10], ⟨234, true, (14461/50000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [47, 27, 72, 73, 8, 17], ⟨67, true, (120033/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [48, 28, 73, 74, 32, 69, 61], ⟨146, true, (465507/1000000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (465507/1000000)⟩, ⟨67, true, (120033/1000000)⟩, ⟨234, true, (14461/50000)⟩, ⟨279, true, (46129/125000)⟩, ⟨127, true, (9031/25000)⟩, ⟨245, false, (333229/500000)⟩, ⟨239, true, (9799/25000)⟩, ⟨123, true, (190227/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [49, 29, 74, 75, 73, 28, 26], ⟨467, true, (53833/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [50, 30, 75, 76, 37, 5, 61], ⟨167, true, (891/5000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [51, 31, 76, 77, 16, 33, 61], ⟨689, true, (90461/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [15, 57, 39, 76, 16, 5, 10], ⟨237, true, (301411/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 58, 40, 77, 15, 74], ⟨247, true, (75187/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [17, 59, 41, 78, 35, 50, 30], ⟨279, false, (152953/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [52, 6, 72, 41, 75, 30], ⟨469, true, (382943/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [53, 7, 73, 42, 39, 62, 59], ⟨569, true, (143701/500000)⟩⟩]
def state27 : List Endpoint := [⟨569, true, (143701/500000)⟩, ⟨469, true, (382943/1000000)⟩, ⟨279, false, (152953/250000)⟩, ⟨247, true, (75187/500000)⟩, ⟨237, true, (301411/1000000)⟩, ⟨689, true, (90461/500000)⟩, ⟨167, true, (891/5000)⟩, ⟨467, true, (53833/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 1, 71, 43, 84, 41, 80], ⟨16, true, (2501/20000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 62, 12, 4, 85, 42, 81], ⟨17, true, (110089/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [54, 2, 73, 78, 56, 68, 34], ⟨146, false, (19767/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [5, 33, 74, 76, 7, 17], ⟨236, true, (105397/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 34, 75, 77, 7, 81], ⟨246, true, (128351/1000000)⟩⟩, ⟨.polynomial 35, [15, 56], ⟨346, true, (23809/100000)⟩⟩, ⟨.polynomial 0, [89, 88, 2], ⟨23, true, (291397/1000000)⟩⟩, ⟨.polynomial 36, [90, 36, 2], ⟨24, true, (27009/62500)⟩⟩]
def state28 : List Endpoint := [⟨24, true, (27009/62500)⟩, ⟨23, true, (291397/1000000)⟩, ⟨346, true, (23809/100000)⟩, ⟨246, true, (128351/1000000)⟩, ⟨236, true, (105397/1000000)⟩, ⟨146, false, (19767/31250)⟩, ⟨17, true, (110089/500000)⟩, ⟨16, true, (2501/20000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 37, [91, 17, 81], ⟨27, true, (306033/1000000)⟩⟩, ⟨.polynomial 38, [90, 7, 71], ⟨14, true, (203089/500000)⟩⟩, ⟨.polynomial 60, [6, 84, 35], ⟨123, true, (382631/1000000)⟩⟩, ⟨.polynomial 61, [7, 82, 37], ⟨239, true, (394137/1000000)⟩⟩, ⟨.polynomial 40, [88, 83, 12], ⟨259, true, (236701/500000)⟩⟩, ⟨.polynomial 41, [87, 86, 19], ⟨127, true, (1821/5000)⟩⟩, ⟨.polynomial 42, [86, 85, 19], ⟨289, true, (183461/500000)⟩⟩, ⟨.polynomial 4, [7, 48, 99, 92, 69], ⟨29, true, (31359/250000)⟩⟩]
def state29 : List Endpoint := [⟨29, true, (31359/250000)⟩, ⟨289, true, (183461/500000)⟩, ⟨127, true, (1821/5000)⟩, ⟨259, true, (236701/500000)⟩, ⟨239, true, (394137/1000000)⟩, ⟨123, true, (382631/1000000)⟩, ⟨14, true, (203089/500000)⟩, ⟨27, true, (306033/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨29, true, (31359/250000)⟩, ⟨289, true, (183461/500000)⟩, ⟨127, true, (1821/5000)⟩, ⟨259, true, (236701/500000)⟩, ⟨239, true, (394137/1000000)⟩, ⟨123, true, (382631/1000000)⟩, ⟨14, true, (203089/500000)⟩, ⟨27, true, (306033/1000000)⟩, ⟨24, true, (27009/62500)⟩, ⟨23, true, (291397/1000000)⟩, ⟨346, true, (23809/100000)⟩, ⟨246, true, (128351/1000000)⟩, ⟨146, false, (19767/31250)⟩, ⟨17, true, (110089/500000)⟩, ⟨16, true, (2501/20000)⟩, ⟨279, false, (152953/250000)⟩, ⟨237, true, (301411/1000000)⟩, ⟨467, true, (53833/500000)⟩, ⟨234, true, (14461/50000)⟩, ⟨279, true, (46129/125000)⟩, ⟨245, false, (333229/500000)⟩, ⟨248, true, (32191/250000)⟩, ⟨49, true, (402861/1000000)⟩, ⟨14, false, (695963/1000000)⟩, ⟨39, true, (132931/500000)⟩, ⟨37, true, (254567/1000000)⟩, ⟨149, true, (9869/100000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 20, 23, 26, 27, 29, 32, 33, 36, 40, 43, 48, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [16, 50, 4, 52, 15], ⟨236, true, (1652/15625)⟩⟩, ⟨.polynomial 7, [9, 42, 61, 58, 24], ⟨247, true, (37621/250000)⟩⟩, ⟨.polynomial 9, [23, 44, 58, 45, 22], ⟨489, true, (114811/1000000)⟩⟩, ⟨.polynomial 46, [52, 20, 13, 44, 15], ⟨347, true, (21449/200000)⟩⟩, ⟨.polynomial 47, [67, 53, 10, 9, 37], ⟨13, true, (55587/250000)⟩⟩, ⟨.polynomial 10, [68, 31, 64, 62, 28], ⟨129, true, (4237/40000)⟩⟩, ⟨.polynomial 11, [62, 45, 0, 48, 37], ⟨149, true, (98797/1000000)⟩⟩, ⟨.polynomial 14, [60, 32, 59, 2, 9, 68, 43], ⟨167, true, (36097/200000)⟩⟩]
def state30 : List Endpoint := [⟨167, true, (36097/200000)⟩, ⟨149, true, (98797/1000000)⟩, ⟨129, true, (4237/40000)⟩, ⟨13, true, (55587/250000)⟩, ⟨347, true, (21449/200000)⟩, ⟨489, true, (114811/1000000)⟩, ⟨247, true, (37621/250000)⟩, ⟨236, true, (1652/15625)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 15, [60, 32, 27, 69, 58, 33, 44], ⟨679, true, (190859/1000000)⟩⟩, ⟨.polynomial 17, [27, 23, 58, 71, 66, 70, 43], ⟨46, true, (212397/1000000)⟩⟩, ⟨.polynomial 48, [57, 72, 12, 71, 26, 24, 44], ⟨67, true, (121533/1000000)⟩⟩, ⟨.polynomial 49, [4, 73, 5, 1, 67, 25, 44], ⟨69, true, (33791/250000)⟩⟩, ⟨.polynomial 18, [30, 25, 61, 19, 17, 72, 45], ⟨37, true, (261439/1000000)⟩⟩, ⟨.polynomial 64, [31, 72, 62, 13, 18, 35, 46], ⟨39, true, (133647/500000)⟩⟩, ⟨.polynomial 51, [75, 70, 2, 32, 0, 25, 49], ⟨369, true, (39983/200000)⟩⟩, ⟨.polynomial 20, [72, 76, 21, 14, 78, 25, 50], ⟨136, true, (187867/1000000)⟩⟩]
def state31 : List Endpoint := [⟨136, true, (187867/1000000)⟩, ⟨369, true, (39983/200000)⟩, ⟨39, true, (133647/500000)⟩, ⟨37, true, (261439/1000000)⟩, ⟨69, true, (33791/250000)⟩, ⟨67, true, (121533/1000000)⟩, ⟨46, true, (212397/1000000)⟩, ⟨679, true, (190859/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 66, [25, 9, 20, 22, 16, 65, 49], ⟨39, true, (34529/125000)⟩⟩, ⟨.polynomial 53, [25, 54, 23, 18, 80, 14, 50], ⟨89, true, (22807/100000)⟩⟩, ⟨.polynomial 54, [80, 79, 17], ⟨23, true, (18233/62500)⟩⟩, ⟨.polynomial 55, [27, 46, 52], ⟨14, false, (693351/1000000)⟩⟩, ⟨.polynomial 22, [82, 10, 31], ⟨24, true, (108437/250000)⟩⟩, ⟨.polynomial 56, [83, 10, 73], ⟨27, true, (307533/1000000)⟩⟩, ⟨.polynomial 58, [40, 51, 70], ⟨248, true, (6661/50000)⟩⟩, ⟨.polynomial 24, [22, 76, 7], ⟨123, true, (77319/200000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (77319/200000)⟩, ⟨248, true, (6661/50000)⟩, ⟨27, true, (307533/1000000)⟩, ⟨24, true, (108437/250000)⟩, ⟨14, false, (693351/1000000)⟩, ⟨23, true, (18233/62500)⟩, ⟨89, true, (22807/100000)⟩, ⟨39, true, (34529/125000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 59, [23, 74, 9], ⟨239, true, (398643/1000000)⟩⟩, ⟨.polynomial 67, [57, 28, 53], ⟨245, false, (652093/1000000)⟩⟩, ⟨.polynomial 27, [79, 78, 18], ⟨127, true, (73297/200000)⟩⟩, ⟨.polynomial 28, [79, 77, 18], ⟨279, true, (376859/1000000)⟩⟩, ⟨.polynomial 68, [45, 68, 19], ⟨469, true, (15661/40000)⟩⟩, ⟨.polynomial 31, [10], ⟨234, true, (18233/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [66, 29, 91, 92, 8, 17], ⟨67, true, (122089/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [67, 30, 92, 93, 37, 88, 80], ⟨146, true, (117963/250000)⟩⟩]
def state33 : List Endpoint := [⟨146, true, (117963/250000)⟩, ⟨67, true, (122089/1000000)⟩, ⟨234, true, (18233/62500)⟩, ⟨469, true, (15661/40000)⟩, ⟨279, true, (376859/1000000)⟩, ⟨127, true, (73297/200000)⟩, ⟨245, false, (652093/1000000)⟩, ⟨239, true, (398643/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [68, 31, 93, 94, 92, 30, 28], ⟨467, true, (108391/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [69, 32, 94, 95, 46, 6, 80], ⟨167, true, (45677/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [70, 33, 95, 96, 16, 35, 80], ⟨689, true, (184727/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [15, 76, 48, 95, 16, 5, 11], ⟨237, true, (76113/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 77, 49, 96, 15, 93], ⟨247, true, (75633/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [17, 78, 50, 97, 37, 69, 31], ⟨279, false, (610331/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [71, 6, 91, 49, 41, 80, 77], ⟨569, true, (59557/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [71, 10, 89, 50, 102, 45, 98], ⟨16, true, (126229/1000000)⟩⟩]
def state34 : List Endpoint := [⟨16, true, (126229/1000000)⟩, ⟨569, true, (59557/200000)⟩, ⟨279, false, (610331/1000000)⟩, ⟨247, true, (75633/500000)⟩, ⟨237, true, (76113/250000)⟩, ⟨689, true, (184727/1000000)⟩, ⟨167, true, (45677/250000)⟩, ⟨467, true, (108391/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨16, true, (126229/1000000)⟩, ⟨569, true, (59557/200000)⟩, ⟨279, false, (610331/1000000)⟩, ⟨247, true, (75633/500000)⟩, ⟨237, true, (76113/250000)⟩, ⟨689, true, (184727/1000000)⟩, ⟨167, true, (45677/250000)⟩, ⟨467, true, (108391/1000000)⟩, ⟨67, true, (122089/1000000)⟩, ⟨234, true, (18233/62500)⟩, ⟨279, true, (376859/1000000)⟩, ⟨245, false, (652093/1000000)⟩, ⟨239, true, (398643/1000000)⟩, ⟨248, true, (6661/50000)⟩, ⟨14, false, (693351/1000000)⟩, ⟨39, true, (34529/125000)⟩, ⟨136, true, (187867/1000000)⟩, ⟨369, true, (39983/200000)⟩, ⟨37, true, (261439/1000000)⟩, ⟨46, true, (212397/1000000)⟩, ⟨679, true, (190859/1000000)⟩, ⟨149, true, (98797/1000000)⟩, ⟨129, true, (4237/40000)⟩, ⟨14, true, (203089/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 15, 17, 20, 23, 24, 25, 27, 30, 31, 33, 34, 46, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [29, 37, 10, 3, 60, 23, 56], ⟨17, true, (113827/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [29, 2, 48, 53, 31, 43, 22], ⟨146, false, (63253/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [4, 22, 49, 51, 6, 14], ⟨236, true, (21427/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [5, 23, 50, 52, 6, 56], ⟨246, true, (64399/500000)⟩⟩, ⟨.polynomial 35, [13, 31], ⟨346, true, (48031/200000)⟩⟩, ⟨.polynomial 0, [64, 63, 2], ⟨23, true, (58627/200000)⟩⟩, ⟨.polynomial 36, [65, 25, 2], ⟨24, true, (86839/200000)⟩⟩, ⟨.polynomial 37, [66, 15, 56], ⟨27, true, (308089/1000000)⟩⟩]
def state35 : List Endpoint := [⟨27, true, (308089/1000000)⟩, ⟨24, true, (86839/200000)⟩, ⟨23, true, (58627/200000)⟩, ⟨346, true, (48031/200000)⟩, ⟨246, true, (64399/500000)⟩, ⟨236, true, (21427/200000)⟩, ⟨146, false, (63253/100000)⟩, ⟨17, true, (113827/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [65, 7, 46], ⟨14, true, (206827/500000)⟩⟩, ⟨.polynomial 60, [6, 59, 25], ⟨123, true, (194001/500000)⟩⟩, ⟨.polynomial 61, [7, 57, 27], ⟨239, true, (8001/20000)⟩⟩, ⟨.polynomial 40, [63, 58, 12], ⟨259, true, (96757/200000)⟩⟩, ⟨.polynomial 41, [62, 61, 18], ⟨127, true, (92177/250000)⟩⟩, ⟨.polynomial 42, [61, 60, 18], ⟨289, true, (370727/1000000)⟩⟩, ⟨.polynomial 4, [7, 36, 74, 67, 44], ⟨29, true, (126109/1000000)⟩⟩, ⟨.polynomial 62, [19, 62, 4, 64, 17], ⟨236, true, (107349/1000000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (107349/1000000)⟩, ⟨29, true, (126109/1000000)⟩, ⟨289, true, (370727/1000000)⟩, ⟨127, true, (92177/250000)⟩, ⟨259, true, (96757/200000)⟩, ⟨239, true, (8001/20000)⟩, ⟨123, true, (194001/500000)⟩, ⟨14, true, (206827/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 7, [9, 54, 73, 70, 30], ⟨247, true, (75663/500000)⟩⟩, ⟨.polynomial 9, [30, 56, 70, 57, 28], ⟨489, true, (14747/125000)⟩⟩, ⟨.polynomial 46, [64, 25, 13, 56, 16], ⟨347, true, (54019/500000)⟩⟩, ⟨.polynomial 47, [79, 65, 10, 9, 49], ⟨13, true, (114073/500000)⟩⟩, ⟨.polynomial 10, [80, 41, 76, 74, 34], ⟨129, true, (53169/500000)⟩⟩, ⟨.polynomial 11, [74, 57, 0, 60, 49], ⟨149, true, (3089/31250)⟩⟩, ⟨.polynomial 14, [72, 40, 71, 2, 9, 80, 55], ⟨167, true, (184171/1000000)⟩⟩, ⟨.polynomial 15, [72, 38, 33, 81, 70, 41, 56], ⟨679, true, (196239/1000000)⟩⟩]
def state37 : List Endpoint := [⟨679, true, (196239/1000000)⟩, ⟨167, true, (184171/1000000)⟩, ⟨149, true, (3089/31250)⟩, ⟨129, true, (53169/500000)⟩, ⟨13, true, (114073/500000)⟩, ⟨347, true, (54019/500000)⟩, ⟨489, true, (14747/125000)⟩, ⟨247, true, (75663/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 17, [33, 24, 70, 83, 78, 82, 55], ⟨46, true, (213393/1000000)⟩⟩, ⟨.polynomial 48, [69, 84, 12, 83, 29, 25, 56], ⟨67, true, (123289/1000000)⟩⟩, ⟨.polynomial 49, [4, 85, 5, 1, 79, 26, 56], ⟨69, true, (34081/250000)⟩⟩, ⟨.polynomial 18, [36, 26, 73, 19, 17, 84, 57], ⟨37, true, (266123/1000000)⟩⟩, ⟨.polynomial 51, [86, 81, 1, 37, 43, 24, 60], ⟨369, true, (101369/500000)⟩⟩, ⟨.polynomial 20, [83, 87, 20, 13, 89, 24, 61], ⟨136, true, (190263/1000000)⟩⟩, ⟨.polynomial 66, [24, 8, 19, 21, 15, 76, 60], ⟨39, true, (282923/1000000)⟩⟩, ⟨.polynomial 53, [24, 65, 22, 17, 91, 13, 61], ⟨89, true, (233549/1000000)⟩⟩]
def state38 : List Endpoint := [⟨89, true, (233549/1000000)⟩, ⟨39, true, (282923/1000000)⟩, ⟨136, true, (190263/1000000)⟩, ⟨369, true, (101369/500000)⟩, ⟨37, true, (266123/1000000)⟩, ⟨69, true, (34081/250000)⟩, ⟨67, true, (123289/1000000)⟩, ⟨46, true, (213393/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨89, true, (233549/1000000)⟩, ⟨39, true, (282923/1000000)⟩, ⟨136, true, (190263/1000000)⟩, ⟨369, true, (101369/500000)⟩, ⟨37, true, (266123/1000000)⟩, ⟨67, true, (123289/1000000)⟩, ⟨46, true, (213393/1000000)⟩, ⟨679, true, (196239/1000000)⟩, ⟨167, true, (184171/1000000)⟩, ⟨149, true, (3089/31250)⟩, ⟨129, true, (53169/500000)⟩, ⟨347, true, (54019/500000)⟩, ⟨247, true, (75663/500000)⟩, ⟨236, true, (107349/1000000)⟩, ⟨29, true, (126109/1000000)⟩, ⟨289, true, (370727/1000000)⟩, ⟨259, true, (96757/200000)⟩, ⟨14, true, (206827/500000)⟩, ⟨24, true, (86839/200000)⟩, ⟨246, true, (64399/500000)⟩, ⟨17, true, (113827/500000)⟩, ⟨467, true, (108391/1000000)⟩, ⟨234, true, (18233/62500)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 20, 23, 25, 28, 31, 39, 41, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [58, 57, 13], ⟨23, true, (293349/1000000)⟩⟩, ⟨.polynomial 55, [19, 24, 30], ⟨14, false, (6913/10000)⟩⟩, ⟨.polynomial 22, [60, 8, 21], ⟨24, true, (435191/1000000)⟩⟩, ⟨.polynomial 56, [61, 8, 51], ⟨27, true, (309289/1000000)⟩⟩, ⟨.polynomial 58, [26, 29, 48], ⟨248, true, (8483/62500)⟩⟩, ⟨.polynomial 24, [18, 54, 7], ⟨123, true, (97653/250000)⟩⟩, ⟨.polynomial 59, [19, 52, 9], ⟨239, true, (403087/1000000)⟩⟩, ⟨.polynomial 67, [35, 23, 31], ⟨245, false, (64171/100000)⟩⟩]
def state39 : List Endpoint := [⟨245, false, (64171/100000)⟩, ⟨239, true, (403087/1000000)⟩, ⟨123, true, (97653/250000)⟩, ⟨248, true, (8483/62500)⟩, ⟨27, true, (309289/1000000)⟩, ⟨24, true, (435191/1000000)⟩, ⟨14, false, (6913/10000)⟩, ⟨23, true, (293349/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 27, [57, 56, 16], ⟨127, true, (370171/1000000)⟩⟩, ⟨.polynomial 28, [57, 55, 16], ⟨279, true, (382239/1000000)⟩⟩, ⟨.polynomial 68, [31, 46, 17], ⟨469, true, (39763/100000)⟩⟩, ⟨.polynomial 31, [10], ⟨234, true, (293349/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 0,7, true⟩, [44, 25, 69, 70, 8, 16], ⟨67, true, (123471/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [45, 26, 70, 71, 30, 66, 58], ⟨146, true, (11903/25000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [46, 27, 71, 72, 70, 26, 25], ⟨467, true, (54371/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [47, 28, 72, 73, 35, 6, 58], ⟨167, true, (185827/1000000)⟩⟩]
def state40 : List Endpoint := [⟨167, true, (185827/1000000)⟩, ⟨467, true, (54371/500000)⟩, ⟨146, true, (11903/25000)⟩, ⟨67, true, (123471/1000000)⟩, ⟨234, true, (293349/1000000)⟩, ⟨469, true, (39763/100000)⟩, ⟨279, true, (382239/1000000)⟩, ⟨127, true, (370171/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [48, 29, 73, 74, 16, 31, 58], ⟨689, true, (93703/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [15, 54, 37, 73, 16, 5, 11], ⟨237, true, (306433/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 55, 38, 74, 15, 71], ⟨247, true, (151909/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [17, 56, 39, 75, 33, 47, 29], ⟨279, false, (152349/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [49, 6, 69, 39, 36, 58, 55], ⟨569, true, (152639/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [49, 10, 67, 40, 80, 38, 76], ⟨16, true, (63511/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [50, 58, 12, 3, 81, 39, 77], ⟨17, true, (232837/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [50, 2, 69, 74, 52, 64, 32], ⟨146, false, (158131/250000)⟩⟩]
def state41 : List Endpoint := [⟨146, false, (158131/250000)⟩, ⟨17, true, (232837/1000000)⟩, ⟨16, true, (63511/500000)⟩, ⟨569, true, (152639/500000)⟩, ⟨279, false, (152349/250000)⟩, ⟨247, true, (151909/1000000)⟩, ⟨237, true, (306433/1000000)⟩, ⟨689, true, (93703/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [4, 31, 70, 72, 6, 17], ⟨236, true, (108279/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [5, 32, 71, 73, 6, 77], ⟨246, true, (64547/500000)⟩⟩, ⟨.polynomial 35, [14, 52], ⟨346, true, (241489/1000000)⟩⟩, ⟨.polynomial 0, [85, 84, 2], ⟨23, true, (294279/1000000)⟩⟩, ⟨.polynomial 36, [86, 34, 2], ⟨24, true, (435487/1000000)⟩⟩, ⟨.polynomial 37, [87, 16, 77], ⟨27, true, (309471/1000000)⟩⟩, ⟨.polynomial 38, [86, 7, 67], ⟨14, true, (418837/1000000)⟩⟩, ⟨.polynomial 60, [6, 80, 33], ⟨123, true, (195771/500000)⟩⟩]
def state42 : List Endpoint := [⟨123, true, (195771/500000)⟩, ⟨14, true, (418837/1000000)⟩, ⟨27, true, (309471/1000000)⟩, ⟨24, true, (435487/1000000)⟩, ⟨23, true, (294279/1000000)⟩, ⟨346, true, (241489/1000000)⟩, ⟨246, true, (64547/500000)⟩, ⟨236, true, (108279/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 61, [7, 78, 35], ⟨239, true, (404017/1000000)⟩⟩, ⟨.polynomial 69, [7, 82, 19], ⟨124, true, (349107/500000)⟩⟩, ⟨.polynomial 40, [85, 80, 13], ⟨259, true, (245639/500000)⟩⟩, ⟨.polynomial 41, [84, 83, 19], ⟨127, true, (371827/1000000)⟩⟩, ⟨.polynomial 42, [83, 82, 19], ⟨289, true, (186703/500000)⟩⟩, ⟨.polynomial 4, [8, 47, 96, 89, 66], ⟨29, true, (12647/100000)⟩⟩, ⟨.polynomial 62, [20, 84, 5, 86, 18], ⟨236, true, (108421/1000000)⟩⟩, ⟨.polynomial 7, [10, 76, 95, 5, 37], ⟨247, true, (30503/200000)⟩⟩]
def state43 : List Endpoint := [⟨247, true, (30503/200000)⟩, ⟨236, true, (108421/1000000)⟩, ⟨29, true, (12647/100000)⟩, ⟨289, true, (186703/500000)⟩, ⟨127, true, (371827/1000000)⟩, ⟨259, true, (245639/500000)⟩, ⟨124, true, (349107/500000)⟩, ⟨239, true, (404017/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨247, true, (30503/200000)⟩, ⟨236, true, (108421/1000000)⟩, ⟨29, true, (12647/100000)⟩, ⟨289, true, (186703/500000)⟩, ⟨127, true, (371827/1000000)⟩, ⟨259, true, (245639/500000)⟩, ⟨124, true, (349107/500000)⟩, ⟨239, true, (404017/1000000)⟩, ⟨123, true, (195771/500000)⟩, ⟨14, true, (418837/1000000)⟩, ⟨27, true, (309471/1000000)⟩, ⟨24, true, (435487/1000000)⟩, ⟨23, true, (294279/1000000)⟩, ⟨346, true, (241489/1000000)⟩, ⟨246, true, (64547/500000)⟩, ⟨146, false, (158131/250000)⟩, ⟨17, true, (232837/1000000)⟩, ⟨16, true, (63511/500000)⟩, ⟨237, true, (306433/1000000)⟩, ⟨467, true, (54371/500000)⟩, ⟨234, true, (293349/1000000)⟩, ⟨279, true, (382239/1000000)⟩, ⟨245, false, (64171/100000)⟩, ⟨248, true, (8483/62500)⟩, ⟨14, false, (6913/10000)⟩, ⟨39, true, (282923/1000000)⟩, ⟨37, true, (266123/1000000)⟩, ⟨149, true, (3089/31250)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 22, 25, 28, 30, 32, 35, 38, 41, 44, 49, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 9, [23, 43, 57, 44, 22], ⟨489, true, (15031/125000)⟩⟩, ⟨.polynomial 46, [51, 20, 14, 43, 16], ⟨347, true, (108471/1000000)⟩⟩, ⟨.polynomial 47, [65, 52, 11, 10, 36], ⟨13, true, (58033/250000)⟩⟩, ⟨.polynomial 10, [66, 30, 62, 9, 27], ⟨129, true, (26807/250000)⟩⟩, ⟨.polynomial 11, [61, 44, 0, 47, 36], ⟨149, true, (49479/500000)⟩⟩, ⟨.polynomial 14, [59, 31, 58, 2, 9, 66, 42], ⟨167, true, (186701/1000000)⟩⟩, ⟨.polynomial 15, [59, 31, 27, 67, 57, 32, 43], ⟨679, true, (99917/500000)⟩⟩, ⟨.polynomial 17, [27, 24, 57, 69, 13, 68, 42], ⟨46, true, (214649/1000000)⟩⟩]
def state44 : List Endpoint := [⟨46, true, (214649/1000000)⟩, ⟨679, true, (99917/500000)⟩, ⟨167, true, (186701/1000000)⟩, ⟨149, true, (49479/500000)⟩, ⟨129, true, (26807/250000)⟩, ⟨13, true, (58033/250000)⟩, ⟨347, true, (108471/1000000)⟩, ⟨489, true, (15031/125000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 48, [56, 70, 12, 69, 26, 25, 43], ⟨67, true, (4979/40000)⟩⟩, ⟨.polynomial 49, [4, 71, 5, 1, 66, 26, 43], ⟨69, true, (68667/500000)⟩⟩, ⟨.polynomial 18, [30, 26, 60, 20, 18, 70, 44], ⟨37, true, (67331/250000)⟩⟩, ⟨.polynomial 51, [72, 68, 1, 31, 36, 25, 47], ⟨369, true, (102429/500000)⟩⟩, ⟨.polynomial 20, [18, 73, 21, 13, 75, 25, 48], ⟨136, true, (48117/250000)⟩⟩, ⟨.polynomial 66, [25, 8, 20, 22, 15, 63, 47], ⟨39, true, (11501/40000)⟩⟩, ⟨.polynomial 53, [25, 52, 23, 17, 77, 13, 48], ⟨89, true, (237399/1000000)⟩⟩, ⟨.polynomial 54, [77, 76, 16], ⟨23, true, (294421/1000000)⟩⟩]
def state45 : List Endpoint := [⟨23, true, (294421/1000000)⟩, ⟨89, true, (237399/1000000)⟩, ⟨39, true, (11501/40000)⟩, ⟨136, true, (48117/250000)⟩, ⟨369, true, (102429/500000)⟩, ⟨37, true, (67331/250000)⟩, ⟨69, true, (68667/500000)⟩, ⟨67, true, (4979/40000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 55, [27, 44, 50], ⟨14, false, (86251/125000)⟩⟩, ⟨.polynomial 22, [79, 9, 31], ⟨24, true, (436743/1000000)⟩⟩, ⟨.polynomial 56, [80, 9, 71], ⟨27, true, (12419/40000)⟩⟩, ⟨.polynomial 58, [39, 49, 68], ⟨248, true, (137349/1000000)⟩⟩, ⟨.polynomial 24, [21, 74, 7], ⟨123, true, (393889/1000000)⟩⟩, ⟨.polynomial 59, [22, 72, 9], ⟨239, true, (406279/1000000)⟩⟩, ⟨.polynomial 67, [55, 27, 51], ⟨245, false, (634217/1000000)⟩⟩, ⟨.polynomial 27, [77, 76, 17], ⟨127, true, (372701/1000000)⟩⟩]
def state46 : List Endpoint := [⟨127, true, (372701/1000000)⟩, ⟨245, false, (634217/1000000)⟩, ⟨239, true, (406279/1000000)⟩, ⟨123, true, (393889/1000000)⟩, ⟨248, true, (137349/1000000)⟩, ⟨27, true, (12419/40000)⟩, ⟨24, true, (436743/1000000)⟩, ⟨14, false, (86251/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 28, [77, 75, 17], ⟨279, true, (192917/500000)⟩⟩, ⟨.polynomial 68, [44, 66, 18], ⟨469, true, (50197/125000)⟩⟩, ⟨.polynomial 31, [10], ⟨234, true, (294421/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [64, 28, 88, 89, 36, 33, 77], ⟨146, true, (479983/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [65, 29, 89, 90, 88, 28, 26], ⟨467, true, (10909/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [66, 30, 90, 91, 45, 5, 77], ⟨167, true, (187999/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [67, 31, 91, 92, 15, 33, 77], ⟨689, true, (47323/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [14, 73, 47, 91, 15, 4, 10], ⟨237, true, (307827/1000000)⟩⟩]
def state47 : List Endpoint := [⟨237, true, (307827/1000000)⟩, ⟨689, true, (47323/250000)⟩, ⟨167, true, (187999/1000000)⟩, ⟨467, true, (10909/100000)⟩, ⟨146, true, (479983/1000000)⟩, ⟨234, true, (294421/1000000)⟩, ⟨469, true, (50197/125000)⟩, ⟨279, true, (192917/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨237, true, (307827/1000000)⟩, ⟨689, true, (47323/250000)⟩, ⟨167, true, (187999/1000000)⟩, ⟨467, true, (10909/100000)⟩, ⟨146, true, (479983/1000000)⟩, ⟨234, true, (294421/1000000)⟩, ⟨469, true, (50197/125000)⟩, ⟨279, true, (192917/500000)⟩, ⟨245, false, (634217/1000000)⟩, ⟨239, true, (406279/1000000)⟩, ⟨248, true, (137349/1000000)⟩, ⟨27, true, (12419/40000)⟩, ⟨24, true, (436743/1000000)⟩, ⟨14, false, (86251/125000)⟩, ⟨39, true, (11501/40000)⟩, ⟨136, true, (48117/250000)⟩, ⟨369, true, (102429/500000)⟩, ⟨37, true, (67331/250000)⟩, ⟨46, true, (214649/1000000)⟩, ⟨679, true, (99917/500000)⟩, ⟨149, true, (49479/500000)⟩, ⟨129, true, (26807/250000)⟩, ⟨29, true, (12647/100000)⟩, ⟨259, true, (245639/500000)⟩, ⟨124, true, (349107/500000)⟩, ⟨14, true, (418837/1000000)⟩, ⟨246, true, (64547/500000)⟩, ⟨17, true, (232837/1000000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 15, 18, 19, 20, 21, 24, 25, 27, 28, 34, 37, 38, 41, 46, 48, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [13, 42, 27, 60, 12, 24], ⟨247, true, (15297/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [14, 43, 28, 61, 64, 35], ⟨127, false, (62769/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [15, 44, 29, 62, 24, 35, 23], ⟨279, false, (608727/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [11, 48, 58, 2, 24, 23, 43], ⟨179, true, (2399/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [38, 8, 58, 30, 27, 47, 44], ⟨569, true, (311103/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [38, 11, 56, 31, 68, 30, 64], ⟨16, true, (31893/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 47, 13, 5, 69, 31, 65], ⟨17, true, (236433/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [39, 2, 58, 63, 41, 53, 27], ⟨146, false, (632511/1000000)⟩⟩]
def state48 : List Endpoint := [⟨146, false, (632511/1000000)⟩, ⟨17, true, (236433/1000000)⟩, ⟨16, true, (31893/250000)⟩, ⟨569, true, (311103/1000000)⟩, ⟨179, true, (2399/25000)⟩, ⟨279, false, (608727/1000000)⟩, ⟨127, false, (62769/100000)⟩, ⟨247, true, (15297/100000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [5, 27, 59, 61, 8, 17], ⟨236, true, (109099/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [6, 28, 60, 62, 8, 66], ⟨246, true, (64699/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [7, 29, 61, 63, 8, 6], ⟨167, false, (105309/250000)⟩⟩, ⟨.polynomial 35, [16, 42], ⟨346, true, (60593/250000)⟩⟩, ⟨.polynomial 0, [74, 73, 3], ⟨23, true, (295099/1000000)⟩⟩, ⟨.polynomial 36, [75, 31, 3], ⟨24, true, (437047/1000000)⟩⟩, ⟨.polynomial 38, [74, 7, 56], ⟨14, true, (422433/1000000)⟩⟩, ⟨.polynomial 60, [6, 69, 30], ⟨123, true, (394567/1000000)⟩⟩]
def state49 : List Endpoint := [⟨123, true, (394567/1000000)⟩, ⟨14, true, (422433/1000000)⟩, ⟨24, true, (437047/1000000)⟩, ⟨23, true, (295099/1000000)⟩, ⟨346, true, (60593/250000)⟩, ⟨167, false, (105309/250000)⟩, ⟨246, true, (64699/500000)⟩, ⟨236, true, (109099/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 61, [7, 67, 32], ⟨239, true, (406957/1000000)⟩⟩, ⟨.polynomial 69, [7, 71, 21], ⟨124, true, (702381/1000000)⟩⟩, ⟨.polynomial 40, [74, 69, 13], ⟨259, true, (497103/1000000)⟩⟩, ⟨.polynomial 41, [73, 72, 21], ⟨127, true, (373999/1000000)⟩⟩, ⟨.polynomial 42, [72, 71, 21], ⟨289, true, (93823/250000)⟩⟩, ⟨.polynomial 4, [7, 42, 84, 78, 55], ⟨29, true, (127103/1000000)⟩⟩, ⟨.polynomial 62, [22, 73, 5, 75, 19], ⟨236, true, (109203/1000000)⟩⟩, ⟨.polynomial 7, [9, 65, 83, 5, 36], ⟨247, true, (153573/1000000)⟩⟩]
def state50 : List Endpoint := [⟨247, true, (153573/1000000)⟩, ⟨236, true, (109203/1000000)⟩, ⟨29, true, (127103/1000000)⟩, ⟨289, true, (93823/250000)⟩, ⟨127, true, (373999/1000000)⟩, ⟨259, true, (497103/1000000)⟩, ⟨124, true, (702381/1000000)⟩, ⟨239, true, (406957/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 9, [34, 67, 81, 68, 32], ⟨489, true, (60953/500000)⟩⟩, ⟨.polynomial 46, [75, 28, 13, 67, 17], ⟨347, true, (27209/250000)⟩⟩, ⟨.polynomial 47, [89, 76, 11, 10, 60], ⟨13, true, (235197/1000000)⟩⟩, ⟨.polynomial 10, [90, 47, 86, 9, 40], ⟨129, true, (21601/200000)⟩⟩, ⟨.polynomial 70, [82, 31, 81, 32, 17], ⟨246, true, (65027/500000)⟩⟩, ⟨.polynomial 11, [86, 69, 1, 72, 61], ⟨149, true, (99053/1000000)⟩⟩, ⟨.polynomial 14, [84, 47, 83, 3, 10, 91, 67], ⟨167, true, (5891/31250)⟩⟩, ⟨.polynomial 15, [84, 45, 38, 92, 82, 48, 68], ⟨679, true, (5057/25000)⟩⟩]
def state51 : List Endpoint := [⟨679, true, (5057/25000)⟩, ⟨167, true, (5891/31250)⟩, ⟨149, true, (99053/1000000)⟩, ⟨246, true, (65027/500000)⟩, ⟨129, true, (21601/200000)⟩, ⟨13, true, (235197/1000000)⟩, ⟨347, true, (27209/250000)⟩, ⟨489, true, (60953/500000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨679, true, (5057/25000)⟩, ⟨167, true, (5891/31250)⟩, ⟨149, true, (99053/1000000)⟩, ⟨246, true, (65027/500000)⟩, ⟨129, true, (21601/200000)⟩, ⟨347, true, (27209/250000)⟩, ⟨489, true, (60953/500000)⟩, ⟨247, true, (153573/1000000)⟩, ⟨236, true, (109203/1000000)⟩, ⟨29, true, (127103/1000000)⟩, ⟨289, true, (93823/250000)⟩, ⟨127, true, (373999/1000000)⟩, ⟨259, true, (497103/1000000)⟩, ⟨124, true, (702381/1000000)⟩, ⟨239, true, (406957/1000000)⟩, ⟨123, true, (394567/1000000)⟩, ⟨14, true, (422433/1000000)⟩, ⟨24, true, (437047/1000000)⟩, ⟨23, true, (295099/1000000)⟩, ⟨346, true, (60593/250000)⟩, ⟨17, true, (236433/1000000)⟩, ⟨16, true, (31893/250000)⟩, ⟨237, true, (307827/1000000)⟩, ⟨467, true, (10909/100000)⟩, ⟨146, true, (479983/1000000)⟩, ⟨234, true, (294421/1000000)⟩, ⟨27, true, (12419/40000)⟩, ⟨39, true, (11501/40000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 25, 26, 32, 35, 36, 37, 43, 46, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 17, [25, 21, 50, 61, 13, 60, 35], ⟨46, true, (26961/125000)⟩⟩, ⟨.polynomial 48, [49, 62, 12, 61, 23, 22, 36], ⟨67, true, (62653/500000)⟩⟩, ⟨.polynomial 49, [4, 63, 6, 1, 58, 23, 36], ⟨69, true, (69049/500000)⟩⟩, ⟨.polynomial 18, [28, 23, 53, 29, 18, 62, 37], ⟨37, true, (271623/1000000)⟩⟩, ⟨.polynomial 51, [64, 60, 1, 29, 31, 7, 40], ⟨369, true, (206659/1000000)⟩⟩, ⟨.polynomial 20, [18, 65, 21, 13, 67, 24, 41], ⟨136, true, (12137/62500)⟩⟩, ⟨.polynomial 66, [24, 8, 20, 22, 15, 56, 40], ⟨39, true, (291031/1000000)⟩⟩, ⟨.polynomial 53, [24, 45, 23, 17, 69, 13, 41], ⟨89, true, (120091/500000)⟩⟩]
def state52 : List Endpoint := [⟨89, true, (120091/500000)⟩, ⟨39, true, (291031/1000000)⟩, ⟨136, true, (12137/62500)⟩, ⟨369, true, (206659/1000000)⟩, ⟨37, true, (271623/1000000)⟩, ⟨69, true, (69049/500000)⟩, ⟨67, true, (62653/500000)⟩, ⟨46, true, (26961/125000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 54, [69, 68, 16], ⟨23, true, (295203/1000000)⟩⟩, ⟨.polynomial 55, [26, 37, 43], ⟨14, false, (10757/15625)⟩⟩, ⟨.polynomial 22, [71, 9, 13], ⟨24, true, (219371/500000)⟩⟩, ⟨.polynomial 56, [72, 9, 63], ⟨27, true, (155653/500000)⟩⟩, ⟨.polynomial 58, [37, 42, 61], ⟨248, true, (138421/1000000)⟩⟩, ⟨.polynomial 24, [21, 66, 7], ⟨123, true, (79279/200000)⟩⟩, ⟨.polynomial 59, [22, 65, 9], ⟨239, true, (204431/500000)⟩⟩, ⟨.polynomial 67, [48, 27, 44], ⟨245, false, (78549/125000)⟩⟩]
def state53 : List Endpoint := [⟨245, false, (78549/125000)⟩, ⟨239, true, (204431/500000)⟩, ⟨123, true, (79279/200000)⟩, ⟨248, true, (138421/1000000)⟩, ⟨27, true, (155653/500000)⟩, ⟨24, true, (219371/500000)⟩, ⟨14, false, (10757/15625)⟩, ⟨23, true, (295203/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 71, [19, 69, 40], ⟨124, true, (703037/1000000)⟩⟩, ⟨.polynomial 27, [70, 69, 18], ⟨127, true, (23407/62500)⟩⟩, ⟨.polynomial 28, [70, 69, 18], ⟨279, true, (9707/25000)⟩⟩, ⟨.polynomial 68, [42, 60, 19], ⟨469, true, (40437/100000)⟩⟩, ⟨.polynomial 72, [42, 50], ⟨278, true, (232901/1000000)⟩⟩, ⟨.polynomial 31, [12], ⟨234, true, (295203/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [59, 30, 82, 83, 38, 5, 72], ⟨146, true, (48307/100000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [60, 31, 83, 84, 82, 30, 28], ⟨467, true, (21879/200000)⟩⟩]
def state54 : List Endpoint := [⟨467, true, (21879/200000)⟩, ⟨146, true, (48307/100000)⟩, ⟨234, true, (295203/1000000)⟩, ⟨278, true, (232901/1000000)⟩, ⟨469, true, (40437/100000)⟩, ⟨279, true, (9707/25000)⟩, ⟨127, true, (23407/62500)⟩, ⟨124, true, (703037/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [61, 32, 84, 85, 44, 6, 72], ⟨167, true, (94773/500000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [62, 33, 85, 86, 17, 35, 72], ⟨689, true, (95329/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [16, 68, 46, 85, 17, 4, 12], ⟨237, true, (38609/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [17, 69, 47, 86, 16, 10], ⟨247, true, (77119/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [18, 70, 48, 87, 90, 62], ⟨127, false, (627127/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [19, 71, 49, 88, 38, 62, 33], ⟨279, false, (60793/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [14, 75, 84, 2, 34, 32, 70], ⟨179, true, (24029/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 8, 84, 34, 43, 74, 71], ⟨569, true, (78929/250000)⟩⟩]
def state55 : List Endpoint := [⟨569, true, (78929/250000)⟩, ⟨179, true, (24029/250000)⟩, ⟨279, false, (60793/100000)⟩, ⟨127, false, (627127/1000000)⟩, ⟨247, true, (77119/500000)⟩, ⟨237, true, (38609/125000)⟩, ⟨689, true, (95329/500000)⟩, ⟨167, true, (94773/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 12, 83, 35, 94, 48, 90], ⟨16, true, (63977/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [66, 74, 14, 5, 95, 49, 91], ⟨17, true, (29867/125000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [66, 2, 85, 89, 68, 80, 36], ⟨146, false, (632499/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [5, 35, 86, 87, 8, 20], ⟨236, true, (109797/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [6, 36, 87, 88, 15, 46], ⟨268, true, (1163/12500)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [7, 37, 88, 89, 8, 6], ⟨167, false, (8411/20000)⟩⟩, ⟨.polynomial 35, [16, 69], ⟨346, true, (48603/200000)⟩⟩, ⟨.polynomial 0, [100, 99, 3], ⟨23, true, (295797/1000000)⟩⟩]
def state56 : List Endpoint := [⟨23, true, (295797/1000000)⟩, ⟨346, true, (48603/200000)⟩, ⟨167, false, (8411/20000)⟩, ⟨268, true, (1163/12500)⟩, ⟨236, true, (109797/1000000)⟩, ⟨146, false, (632499/1000000)⟩, ⟨17, true, (29867/125000)⟩, ⟨16, true, (63977/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨23, true, (295797/1000000)⟩, ⟨346, true, (48603/200000)⟩, ⟨167, false, (8411/20000)⟩, ⟨268, true, (1163/12500)⟩, ⟨236, true, (109797/1000000)⟩, ⟨146, false, (632499/1000000)⟩, ⟨17, true, (29867/125000)⟩, ⟨16, true, (63977/500000)⟩, ⟨569, true, (78929/250000)⟩, ⟨279, false, (60793/100000)⟩, ⟨237, true, (38609/125000)⟩, ⟨689, true, (95329/500000)⟩, ⟨167, true, (94773/500000)⟩, ⟨467, true, (21879/200000)⟩, ⟨146, true, (48307/100000)⟩, ⟨234, true, (295203/1000000)⟩, ⟨278, true, (232901/1000000)⟩, ⟨279, true, (9707/25000)⟩, ⟨245, false, (78549/125000)⟩, ⟨248, true, (138421/1000000)⟩, ⟨27, true, (155653/500000)⟩, ⟨24, true, (219371/500000)⟩, ⟨14, false, (10757/15625)⟩, ⟨39, true, (291031/1000000)⟩, ⟨136, true, (12137/62500)⟩, ⟨369, true, (206659/1000000)⟩, ⟨37, true, (271623/1000000)⟩, ⟨149, true, (99053/1000000)⟩, ⟨246, true, (65027/500000)⟩, ⟨129, true, (21601/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨189, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 16, 17, 18, 19, 21, 24, 27, 28, 29, 30, 33, 34, 35, 36, 42, 43, 44, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 38, [61, 6, 44], ⟨14, true, (53117/125000)⟩⟩, ⟨.polynomial 60, [5, 56, 25], ⟨123, true, (396989/1000000)⟩⟩, ⟨.polynomial 61, [6, 55, 27], ⟨239, true, (25591/62500)⟩⟩, ⟨.polynomial 69, [31, 58, 17], ⟨124, true, (176531/250000)⟩⟩, ⟨.polynomial 40, [61, 57, 12], ⟨259, true, (125429/250000)⟩⟩, ⟨.polynomial 41, [60, 59, 17], ⟨127, true, (187773/500000)⟩⟩, ⟨.polynomial 42, [9, 59, 17], ⟨289, true, (188349/500000)⟩⟩, ⟨.polynomial 4, [28, 36, 71, 65, 43], ⟨29, true, (1277/10000)⟩⟩]
def state57 : List Endpoint := [⟨29, true, (1277/10000)⟩, ⟨289, true, (188349/500000)⟩, ⟨127, true, (187773/500000)⟩, ⟨259, true, (125429/250000)⟩, ⟨124, true, (176531/250000)⟩, ⟨239, true, (25591/62500)⟩, ⟨123, true, (396989/1000000)⟩, ⟨14, true, (53117/125000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 62, [18, 61, 5, 62, 17], ⟨236, true, (1717/15625)⟩⟩, ⟨.polynomial 73, [63, 2, 62, 25, 18], ⟨268, true, (18651/200000)⟩⟩, ⟨.polynomial 7, [31, 54, 71, 6, 32], ⟨247, true, (30931/200000)⟩⟩, ⟨.polynomial 9, [30, 56, 69, 57, 29], ⟨489, true, (24639/200000)⟩⟩, ⟨.polynomial 46, [64, 25, 13, 56, 17], ⟨347, true, (109137/1000000)⟩⟩, ⟨.polynomial 47, [77, 65, 12, 11, 49], ⟨13, true, (118749/500000)⟩⟩, ⟨.polynomial 10, [78, 41, 74, 10, 36], ⟨129, true, (3399/31250)⟩⟩, ⟨.polynomial 70, [70, 28, 69, 29, 17], ⟨246, true, (131017/1000000)⟩⟩]
def state58 : List Endpoint := [⟨246, true, (131017/1000000)⟩, ⟨129, true, (3399/31250)⟩, ⟨13, true, (118749/500000)⟩, ⟨347, true, (109137/1000000)⟩, ⟨489, true, (24639/200000)⟩, ⟨247, true, (30931/200000)⟩, ⟨268, true, (18651/200000)⟩, ⟨236, true, (1717/15625)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 11, [74, 58, 1, 61, 50], ⟨149, true, (24787/250000)⟩⟩, ⟨.polynomial 14, [72, 43, 71, 3, 11, 79, 56], ⟨167, true, (189831/1000000)⟩⟩, ⟨.polynomial 15, [72, 41, 35, 80, 71, 44, 57], ⟨679, true, (4081/20000)⟩⟩, ⟨.polynomial 17, [34, 26, 71, 82, 15, 81, 56], ⟨46, true, (108269/500000)⟩⟩, ⟨.polynomial 49, [3, 83, 5, 0, 78, 27, 56], ⟨69, true, (8669/62500)⟩⟩, ⟨.polynomial 18, [36, 27, 73, 41, 19, 82, 57], ⟨37, true, (273337/1000000)⟩⟩, ⟨.polynomial 51, [84, 80, 1, 37, 45, 6, 60], ⟨369, true, (208141/1000000)⟩⟩, ⟨.polynomial 20, [19, 85, 22, 14, 87, 24, 61], ⟨136, true, (195601/1000000)⟩⟩]
def state59 : List Endpoint := [⟨136, true, (195601/1000000)⟩, ⟨369, true, (208141/1000000)⟩, ⟨37, true, (273337/1000000)⟩, ⟨69, true, (8669/62500)⟩, ⟨46, true, (108269/500000)⟩, ⟨679, true, (4081/20000)⟩, ⟨167, true, (189831/1000000)⟩, ⟨149, true, (24787/250000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 66, [24, 7, 21, 23, 16, 76, 60], ⟨39, true, (58761/200000)⟩⟩, ⟨.polynomial 53, [46, 65, 24, 18, 89, 13, 61], ⟨89, true, (60563/250000)⟩⟩, ⟨.polynomial 54, [89, 88, 17], ⟨23, true, (18493/62500)⟩⟩, ⟨.polynomial 55, [48, 57, 63], ⟨14, false, (686753/1000000)⟩⟩, ⟨.polynomial 22, [91, 8, 12], ⟨24, true, (88111/200000)⟩⟩, ⟨.polynomial 24, [20, 84, 5], ⟨123, true, (398489/1000000)⟩⟩, ⟨.polynomial 59, [21, 83, 7], ⟨239, true, (411029/1000000)⟩⟩, ⟨.polynomial 67, [66, 26, 62], ⟨245, false, (623779/1000000)⟩⟩]
def state60 : List Endpoint := [⟨245, false, (623779/1000000)⟩, ⟨239, true, (411029/1000000)⟩, ⟨123, true, (398489/1000000)⟩, ⟨24, true, (88111/200000)⟩, ⟨14, false, (686753/1000000)⟩, ⟨23, true, (18493/62500)⟩, ⟨89, true, (60563/250000)⟩, ⟨39, true, (58761/200000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨245, false, (623779/1000000)⟩, ⟨239, true, (411029/1000000)⟩, ⟨123, true, (398489/1000000)⟩, ⟨24, true, (88111/200000)⟩, ⟨14, false, (686753/1000000)⟩, ⟨23, true, (18493/62500)⟩, ⟨89, true, (60563/250000)⟩, ⟨39, true, (58761/200000)⟩, ⟨136, true, (195601/1000000)⟩, ⟨369, true, (208141/1000000)⟩, ⟨37, true, (273337/1000000)⟩, ⟨679, true, (4081/20000)⟩, ⟨167, true, (189831/1000000)⟩, ⟨149, true, (24787/250000)⟩, ⟨246, true, (131017/1000000)⟩, ⟨129, true, (3399/31250)⟩, ⟨347, true, (109137/1000000)⟩, ⟨247, true, (30931/200000)⟩, ⟨268, true, (18651/200000)⟩, ⟨236, true, (1717/15625)⟩, ⟨29, true, (1277/10000)⟩, ⟨259, true, (125429/250000)⟩, ⟨14, true, (53117/125000)⟩, ⟨17, true, (29867/125000)⟩, ⟨237, true, (38609/125000)⟩, ⟨689, true, (95329/500000)⟩, ⟨467, true, (21879/200000)⟩, ⟨146, true, (48307/100000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨238, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨389, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 27, 31, 38, 42, 43, 45, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 71, [14, 51, 27], ⟨124, true, (707087/1000000)⟩⟩, ⟨.polynomial 27, [52, 51, 13], ⟨127, true, (375831/1000000)⟩⟩, ⟨.polynomial 28, [52, 51, 13], ⟨279, true, (7801/20000)⟩⟩, ⟨.polynomial 29, [21, 52, 28], ⟨289, true, (376913/1000000)⟩⟩, ⟨.polynomial 68, [30, 44, 15], ⟨469, true, (81289/200000)⟩⟩, ⟨.polynomial 72, [29, 35], ⟨278, true, (58423/250000)⟩⟩, ⟨.polynomial 31, [11], ⟨234, true, (18493/62500)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [44, 26, 65, 66, 29, 6, 55], ⟨146, true, (121301/250000)⟩⟩]
def state61 : List Endpoint := [⟨146, true, (121301/250000)⟩, ⟨234, true, (18493/62500)⟩, ⟨278, true, (58423/250000)⟩, ⟨469, true, (81289/200000)⟩, ⟨289, true, (376913/1000000)⟩, ⟨279, true, (7801/20000)⟩, ⟨127, true, (375831/1000000)⟩, ⟨124, true, (707087/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(0,2,3), 6, 4,7, false⟩, [45, 27, 66, 67, 65, 25, 24], ⟨467, true, (27423/250000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 1,7, true⟩, [46, 28, 67, 68, 32, 7, 55], ⟨167, true, (190691/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 8,9, false⟩, [47, 29, 68, 69, 16, 6, 55], ⟨689, true, (191763/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [15, 52, 34, 68, 16, 4, 13], ⟨237, true, (154891/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [16, 53, 35, 69, 15, 11], ⟨247, true, (155413/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [17, 54, 36, 70, 73, 47], ⟨127, false, (626511/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [18, 55, 37, 71, 34, 47, 29], ⟨279, false, (607083/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [15, 58, 67, 2, 30, 28, 54], ⟨179, true, (96267/1000000)⟩⟩]
def state62 : List Endpoint := [⟨179, true, (96267/1000000)⟩, ⟨279, false, (607083/1000000)⟩, ⟨127, false, (626511/1000000)⟩, ⟨247, true, (155413/1000000)⟩, ⟨237, true, (154891/500000)⟩, ⟨689, true, (191763/1000000)⟩, ⟨167, true, (190691/1000000)⟩, ⟨467, true, (27423/250000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [50, 8, 67, 30, 37, 58, 55], ⟨569, true, (159627/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [50, 12, 66, 31, 77, 39, 73], ⟨16, true, (128219/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [51, 58, 15, 5, 78, 40, 74], ⟨17, true, (48143/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [4, 30, 68, 69, 7, 20], ⟨236, true, (55211/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [5, 31, 69, 70, 14, 16], ⟨268, true, (93539/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [6, 32, 70, 71, 7, 5], ⟨167, false, (104953/250000)⟩⟩, ⟨.polynomial 35, [15, 53], ⟨346, true, (243579/1000000)⟩⟩, ⟨.polynomial 38, [80, 4, 64], ⟨14, true, (85343/200000)⟩⟩]
def state63 : List Endpoint := [⟨14, true, (85343/200000)⟩, ⟨346, true, (243579/1000000)⟩, ⟨167, false, (104953/250000)⟩, ⟨268, true, (93539/1000000)⟩, ⟨236, true, (55211/500000)⟩, ⟨17, true, (48143/200000)⟩, ⟨16, true, (128219/1000000)⟩, ⟨569, true, (159627/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 60, [4, 75, 32], ⟨123, true, (399023/1000000)⟩⟩, ⟨.polynomial 61, [5, 74, 34], ⟨239, true, (411563/1000000)⟩⟩, ⟨.polynomial 69, [40, 77, 18], ⟨124, true, (709221/1000000)⟩⟩, ⟨.polynomial 40, [80, 76, 10], ⟨259, true, (252627/500000)⟩⟩, ⟨.polynomial 41, [79, 78, 18], ⟨127, true, (376691/1000000)⟩⟩, ⟨.polynomial 42, [8, 78, 18], ⟨289, true, (189151/500000)⟩⟩, ⟨.polynomial 74, [73, 21, 68], ⟨456, true, (73923/250000)⟩⟩, ⟨.polynomial 4, [34, 46, 91, 85, 65], ⟨29, true, (64153/500000)⟩⟩]
def state64 : List Endpoint := [⟨29, true, (64153/500000)⟩, ⟨456, true, (73923/250000)⟩, ⟨289, true, (189151/500000)⟩, ⟨127, true, (376691/1000000)⟩, ⟨259, true, (252627/500000)⟩, ⟨124, true, (709221/1000000)⟩, ⟨239, true, (411563/1000000)⟩, ⟨123, true, (399023/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def kept65 : List Endpoint := [⟨29, true, (64153/500000)⟩, ⟨456, true, (73923/250000)⟩, ⟨289, true, (189151/500000)⟩, ⟨127, true, (376691/1000000)⟩, ⟨259, true, (252627/500000)⟩, ⟨124, true, (709221/1000000)⟩, ⟨239, true, (411563/1000000)⟩, ⟨123, true, (399023/1000000)⟩, ⟨14, true, (85343/200000)⟩, ⟨346, true, (243579/1000000)⟩, ⟨167, false, (104953/250000)⟩, ⟨17, true, (48143/200000)⟩, ⟨16, true, (128219/1000000)⟩, ⟨179, true, (96267/1000000)⟩, ⟨279, false, (607083/1000000)⟩, ⟨237, true, (154891/500000)⟩, ⟨689, true, (191763/1000000)⟩, ⟨467, true, (27423/250000)⟩, ⟨146, true, (121301/250000)⟩, ⟨234, true, (18493/62500)⟩, ⟨278, true, (58423/250000)⟩, ⟨279, true, (7801/20000)⟩, ⟨24, true, (88111/200000)⟩, ⟨14, false, (686753/1000000)⟩, ⟨39, true, (58761/200000)⟩, ⟨37, true, (273337/1000000)⟩, ⟨149, true, (24787/250000)⟩, ⟨12, false, (249/1000)⟩, ⟨459, false, (249/1000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked65 : references state64 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 16, 17, 20, 21, 23, 24, 25, 26, 29, 35, 36, 39, 42, 45, 60, 61, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept65 := by decide +kernel

def steps65 : List Step := [⟨.polynomial 62, [15, 44, 6, 45, 14], ⟨236, true, (110503/1000000)⟩⟩, ⟨.polynomial 73, [46, 3, 45, 21, 15], ⟨268, true, (11719/125000)⟩⟩, ⟨.polynomial 47, [57, 45, 10, 9, 34], ⟨13, true, (119647/500000)⟩⟩, ⟨.polynomial 10, [58, 29, 54, 8, 26], ⟨129, true, (109469/1000000)⟩⟩, ⟨.polynomial 70, [50, 21, 49, 22, 14], ⟨246, true, (26357/200000)⟩⟩, ⟨.polynomial 11, [54, 41, 1, 44, 35], ⟨149, true, (49617/500000)⟩⟩, ⟨.polynomial 14, [52, 31, 51, 3, 9, 59, 41], ⟨167, true, (19083/100000)⟩⟩, ⟨.polynomial 15, [52, 31, 28, 60, 51, 32, 42], ⟨679, true, (205393/1000000)⟩⟩]
def state65 : List Endpoint := [⟨679, true, (205393/1000000)⟩, ⟨167, true, (19083/100000)⟩, ⟨149, true, (49617/500000)⟩, ⟨246, true, (26357/200000)⟩, ⟨129, true, (109469/1000000)⟩, ⟨13, true, (119647/500000)⟩, ⟨268, true, (11719/125000)⟩, ⟨236, true, (110503/1000000)⟩] ++ kept65
theorem checked65 : replayWithCorners facts clauses kept65 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 17, [27, 20, 51, 62, 13, 61, 41], ⟨46, true, (108613/500000)⟩⟩, ⟨.polynomial 48, [50, 63, 12, 62, 24, 21, 42], ⟨67, true, (126367/1000000)⟩⟩, ⟨.polynomial 49, [4, 64, 6, 1, 59, 22, 42], ⟨69, true, (69591/500000)⟩⟩, ⟨.polynomial 51, [64, 60, 0, 30, 35, 6, 45], ⟨369, true, (104669/500000)⟩⟩, ⟨.polynomial 20, [17, 65, 20, 11, 67, 21, 46], ⟨136, true, (98379/500000)⟩⟩, ⟨.polynomial 75, [35, 49, 21, 17, 40, 41, 45], ⟨59, true, (110993/500000)⟩⟩, ⟨.polynomial 52, [36, 27, 22, 35, 69, 51, 46], ⟨79, true, (248147/1000000)⟩⟩, ⟨.polynomial 54, [69, 68, 14], ⟨23, true, (296503/1000000)⟩⟩]
def state66 : List Endpoint := [⟨23, true, (296503/1000000)⟩, ⟨79, true, (248147/1000000)⟩, ⟨59, true, (110993/500000)⟩, ⟨136, true, (98379/500000)⟩, ⟨369, true, (104669/500000)⟩, ⟨69, true, (69591/500000)⟩, ⟨67, true, (126367/1000000)⟩, ⟨46, true, (108613/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 54, [51, 69, 15], ⟨26, false, (14369/62500)⟩⟩, ⟨.polynomial 55, [39, 44, 49], ⟨14, false, (34247/50000)⟩⟩, ⟨.polynomial 22, [72, 9, 13], ⟨24, true, (442011/1000000)⟩⟩, ⟨.polynomial 56, [73, 9, 64], ⟨27, true, (312367/1000000)⟩⟩, ⟨.polynomial 57, [72, 5, 57], ⟨49, true, (434147/1000000)⟩⟩, ⟨.polynomial 24, [20, 67, 8], ⟨123, true, (400261/1000000)⟩⟩, ⟨.polynomial 59, [21, 66, 10], ⟨239, true, (412841/1000000)⟩⟩, ⟨.polynomial 71, [18, 69, 41], ⟨124, true, (709989/1000000)⟩⟩]
def state67 : List Endpoint := [⟨124, true, (709989/1000000)⟩, ⟨239, true, (412841/1000000)⟩, ⟨123, true, (400261/1000000)⟩, ⟨49, true, (434147/1000000)⟩, ⟨27, true, (312367/1000000)⟩, ⟨24, true, (442011/1000000)⟩, ⟨14, false, (34247/50000)⟩, ⟨26, false, (14369/62500)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 27, [70, 69, 17], ⟨127, true, (37683/100000)⟩⟩, ⟨.polynomial 28, [70, 69, 17], ⟨279, true, (391393/1000000)⟩⟩, ⟨.polynomial 29, [24, 70, 42], ⟨289, true, (75703/200000)⟩⟩, ⟨.polynomial 68, [44, 64, 19], ⟨469, true, (81617/200000)⟩⟩, ⟨.polynomial 31, [12], ⟨234, true, (296503/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,3), 6, 4,1, false⟩, [64, 28, 82, 83, 37, 5, 72], ⟨146, true, (486281/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [12, 68, 41, 82, 14, 1, 8], ⟨237, true, (310591/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [13, 69, 42, 83, 12, 7], ⟨247, true, (2444/15625)⟩⟩]
def state68 : List Endpoint := [⟨247, true, (2444/15625)⟩, ⟨237, true, (310591/1000000)⟩, ⟨146, true, (486281/1000000)⟩, ⟨234, true, (296503/1000000)⟩, ⟨469, true, (81617/200000)⟩, ⟨289, true, (75703/200000)⟩, ⟨279, true, (391393/1000000)⟩, ⟨127, true, (37683/100000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨247, true, (2444/15625)⟩, ⟨237, true, (310591/1000000)⟩, ⟨146, true, (486281/1000000)⟩, ⟨234, true, (296503/1000000)⟩, ⟨469, true, (81617/200000)⟩, ⟨289, true, (75703/200000)⟩, ⟨279, true, (391393/1000000)⟩, ⟨127, true, (37683/100000)⟩, ⟨239, true, (412841/1000000)⟩, ⟨123, true, (400261/1000000)⟩, ⟨49, true, (434147/1000000)⟩, ⟨27, true, (312367/1000000)⟩, ⟨14, false, (34247/50000)⟩, ⟨26, false, (14369/62500)⟩, ⟨23, true, (296503/1000000)⟩, ⟨59, true, (110993/500000)⟩, ⟨136, true, (98379/500000)⟩, ⟨679, true, (205393/1000000)⟩, ⟨149, true, (49617/500000)⟩, ⟨246, true, (26357/200000)⟩, ⟨129, true, (109469/1000000)⟩, ⟨13, true, (119647/500000)⟩, ⟨29, true, (64153/500000)⟩, ⟨456, true, (73923/250000)⟩, ⟨259, true, (252627/500000)⟩, ⟨14, true, (85343/200000)⟩, ⟨17, true, (48143/200000)⟩, ⟨236, false, (247407/1000000)⟩, ⟨259, false, (189/251)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 16, 18, 19, 24, 26, 27, 28, 29, 32, 33, 36, 40, 43, 61, 62, 63, 64, 68, 69, 70, 71, 72, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [12, 33, 26, 45, 22, 29, 20], ⟨279, false, (37887/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [31, 3, 40, 20, 25, 35, 32], ⟨569, true, (321719/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [32, 35, 9, 2, 26, 36, 33], ⟨579, true, (68371/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [32, 7, 40, 22, 50, 28, 47], ⟨16, true, (16051/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [33, 36, 10, 4, 51, 29, 48], ⟨17, true, (121009/500000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,1, true⟩, [33, 3, 42, 46, 35, 40, 23], ⟨146, false, (158119/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [5, 23, 43, 44, 7, 14], ⟨236, true, (55493/500000)⟩⟩]
def state69 : List Endpoint := [⟨236, true, (55493/500000)⟩, ⟨146, false, (158119/250000)⟩, ⟨17, true, (121009/500000)⟩, ⟨16, true, (16051/125000)⟩, ⟨579, true, (68371/500000)⟩, ⟨569, true, (321719/1000000)⟩, ⟨279, false, (37887/62500)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-296503/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-119647/500000),[])]
def factor3 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-434147/1000000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-85343/200000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-110993/500000),[])]
def factor6 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-296503/1000000),[])]
def factor9 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-400261/1000000),[])]
def factor10 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-75703/200000),[])]
def factor11 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-252627/500000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((14369/62500),[])]
def factor16 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-55493/500000),[])]
def factor17 : Polynomial := [(-1,[2, 7]), (1,[1, 7]), ((247407/1000000),[])]
def factor18 : Polynomial := [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), ((176077/250000),[]), (1,[3, 6])]
def factor19 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-321719/1000000),[])]
def factor20 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-16051/125000),[])]
def factor21 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-98379/500000),[])]
def factor22 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-312367/1000000),[])]
def factor23 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-310591/1000000),[])]
def factor24 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-68371/500000),[])]
def factor25 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-121009/500000),[])]
def factor26 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor27 : Polynomial := [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6]), ((158119/250000),[])]
def factor32 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-391393/1000000),[])]
def factor35 : Polynomial := [(1,[5]),(-1,[3])]
def factor36 : Polynomial := [(1,[2]),(-1,[4])]
def factor37 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor43 : Polynomial := [(1,[7]), (-1,[0])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (296503/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((296503/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨13, true, (119647/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((119647/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (434147/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((434147/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (85343/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((85343/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (110993/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((110993/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (296503/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((296503/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (400261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((400261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (75703/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((75703/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (252627/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((252627/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨26, false, (14369/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((14369/62500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (55493/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((55493/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, false, (247407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,6)) ≤ (((247407/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨456, true, (73923/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,6) true hs (by decide) (by decide +kernel)
    change (((73923/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,6)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (321719/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((321719/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (16051/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((16051/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (98379/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((98379/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (312367/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((312367/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (310591/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((310591/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (68371/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((68371/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (121009/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((121009/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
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
  · have he := hb (⟨146, false, (158119/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((158119/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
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
  · have he := hb (⟨279, true, (391393/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((391393/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have he := p.projected_budgets.2.t6
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.2
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((49221/125000),(22489/50000)), ((47219/200000),(274837/1000000)), ((752029/1000000),(87053/100000)), ((520739/1000000),(862807/1000000)), ((710711/1000000),(87053/100000)), ((820483/1000000),(862807/1000000)), ((160139/500000),(351157/1000000)), ((81397/500000),(2537/12500)), ((7419/12500),(220/251)), ((25363/50000),(12218/15625)), ((101229/125000),1), ((4553/31250),(488961/1000000)), ((198277/1000000),(176237/500000)), ((193209/200000),1)]

def box0 : Box := [((49221/125000),(22489/50000)), ((38531/200000),(180679/500000)), ((319321/500000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((33339/50000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((8317/10000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(49221/125000)⟩, ⟨0,1,false,(180679/500000)⟩, ⟨0,2,true,(319321/500000)⟩, ⟨1,1,true,(38531/200000)⟩, ⟨1,5,true,(65113/100000)⟩, ⟨2,5,true,(33339/50000)⟩, ⟨3,13,true,(8317/10000)⟩, ⟨4,0,false,(22489/50000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((49221/125000),(22489/50000)), ((38531/200000),(180679/500000)), ((162329/250000),(220/251)), ((86717/200000),(220/251)), ((489679/1000000),(220/251)), ((820483/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((57117/100000),1), ((33999/250000),(31657/55000)), ((38531/200000),(510321/1000000)), ((8317/10000),1)]
def cutGroup1 : List Cut := [⟨4,5,true,(820483/1000000)⟩, ⟨5,4,true,(489679/1000000)⟩, ⟨5,12,false,(510321/1000000)⟩, ⟨6,12,true,(38531/200000)⟩, ⟨7,11,true,(33999/250000)⟩, ⟨8,3,true,(86717/200000)⟩, ⟨9,2,true,(162329/250000)⟩, ⟨10,10,true,(57117/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((49221/125000),(22489/50000)), ((38531/200000),(180679/500000)), ((162329/250000),(874409/1000000)), ((86717/200000),(220/251)), ((710711/1000000),(220/251)), ((820483/1000000),(216001/250000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((101229/125000),1), ((33999/250000),(31657/55000)), ((38531/200000),(371241/1000000)), ((855147/1000000),1)]
def cutGroup2 : List Cut := [⟨11,12,false,(454069/1000000)⟩, ⟨11,13,true,(855147/1000000)⟩, ⟨12,4,true,(697909/1000000)⟩, ⟨12,12,false,(371241/1000000)⟩, ⟨13,2,false,(874409/1000000)⟩, ⟨13,10,true,(101229/125000)⟩, ⟨14,4,true,(710711/1000000)⟩, ⟨14,5,false,(216001/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((49221/125000),(22489/50000)), ((38531/200000),(180679/500000)), ((162329/250000),(874409/1000000)), ((86717/200000),(220/251)), ((710711/1000000),(220/251)), ((820483/1000000),(216001/250000)), ((273071/1000000),(308131/500000)), ((81397/500000),(26477/50000)), ((31/251),(220/251)), ((31/251),(220/251)), ((101229/125000),1), ((33999/250000),(31657/55000)), ((38531/200000),(179219/500000)), ((193209/200000),1)]
def cutGroup3 : List Cut := [⟨14,12,false,(179219/500000)⟩, ⟨14,13,true,(193209/200000)⟩, ⟨15,6,false,(415937/500000)⟩, ⟨16,7,true,(81397/500000)⟩, ⟨17,7,false,(429589/500000)⟩, ⟨18,6,false,(308131/500000)⟩, ⟨19,7,false,(26477/50000)⟩, ⟨20,6,true,(273071/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((49221/125000),(22489/50000)), ((38531/200000),(180679/500000)), ((752029/1000000),(874409/1000000)), ((86717/200000),(220/251)), ((710711/1000000),(220/251)), ((820483/1000000),(216001/250000)), ((273071/1000000),(481927/1000000)), ((81397/500000),(73833/200000)), ((514673/1000000),(220/251)), ((56947/125000),(12218/15625)), ((101229/125000),1), ((33999/250000),(31657/55000)), ((38531/200000),(179219/500000)), ((193209/200000),1)]
def cutGroup4 : List Cut := [⟨21,6,false,(481927/1000000)⟩, ⟨21,7,false,(73833/200000)⟩, ⟨22,8,true,(175141/500000)⟩, ⟨23,9,true,(56947/125000)⟩, ⟨24,9,false,(400019/500000)⟩, ⟨25,8,true,(514673/1000000)⟩, ⟨26,9,false,(12218/15625)⟩, ⟨27,2,true,(752029/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((49221/125000),(22489/50000)), ((47219/200000),(274837/1000000)), ((752029/1000000),(874409/1000000)), ((86717/200000),(867171/1000000)), ((710711/1000000),(220/251)), ((820483/1000000),(216001/250000)), ((160139/500000),(351157/1000000)), ((81397/500000),(2537/12500)), ((514673/1000000),(220/251)), ((56947/125000),(12218/15625)), ((101229/125000),1), ((33999/250000),(31657/55000)), ((38531/200000),(179219/500000)), ((193209/200000),1)]
def cutGroup5 : List Cut := [⟨27,6,false,(351157/1000000)⟩, ⟨27,7,false,(2537/12500)⟩, ⟨28,1,true,(47219/200000)⟩, ⟨29,1,false,(318287/1000000)⟩, ⟨29,6,true,(288273/1000000)⟩, ⟨30,1,false,(274837/1000000)⟩, ⟨30,6,true,(160139/500000)⟩, ⟨31,3,false,(867171/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((49221/125000),(22489/50000)), ((47219/200000),(274837/1000000)), ((752029/1000000),(87053/100000)), ((520739/1000000),(216001/250000)), ((710711/1000000),(874409/1000000)), ((820483/1000000),(216001/250000)), ((160139/500000),(351157/1000000)), ((81397/500000),(2537/12500)), ((7419/12500),(220/251)), ((25363/50000),(12218/15625)), ((101229/125000),1), ((4553/31250),(31657/55000)), ((38531/200000),(179219/500000)), ((193209/200000),1)]
def cutGroup6 : List Cut := [⟨32,9,true,(25363/50000)⟩, ⟨33,8,true,(71231/125000)⟩, ⟨34,8,true,(7419/12500)⟩, ⟨35,3,false,(216001/250000)⟩, ⟨36,4,false,(874409/1000000)⟩, ⟨37,11,true,(4553/31250)⟩, ⟨38,2,false,(87053/100000)⟩, ⟨38,3,true,(520739/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def cutGroup7 : List Cut := [⟨38,11,false,(488961/1000000)⟩, ⟨39,4,false,(87053/100000)⟩, ⟨40,3,false,(862807/1000000)⟩, ⟨41,5,false,(862807/1000000)⟩, ⟨41,12,false,(176237/500000)⟩, ⟨42,12,true,(198277/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) :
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

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state69, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor43.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor43 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds false (Bracket.eval W (0,3,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hEHQ hACP hBFP hBHP hBPS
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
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
  have hkept65 := retain_endpoints hstate64 retainChecked65
  have hstate65 := replayWithCorners_sound hs hx hr hkept65 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  exact coordinate_false p hs hstate69

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rpmpmp
