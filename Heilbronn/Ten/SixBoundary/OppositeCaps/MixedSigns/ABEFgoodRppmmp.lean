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

/-! The scalar contradiction of the AB/EF route rppmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmp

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

def facts : List SFact := [Bracket.fact (0,7,8) false, Bracket.fact (2,9,7) false, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,9,2) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,5,2) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) true hBHP, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,5,3) false) :: (Bracket.fact (6,5,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 2, false, true⟩, ⟨1, .central false, .hull 4, .hull 6, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,9,2) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,5,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 5, .hull 6, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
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
  have hf18 : SFact.Holds W (Bracket.fact (2,9,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 9) (W 0) := ⟨Bracket.read_sound (b := (2,9,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (9,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 9) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 6) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abs_small
      rw [sarea_cycle (V 0) (V 1) (V 6)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,9,7) false
    exact h
  let tb19 := (Bracket.fact (2,9,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (0,7,8) false) :=
    Plucker.infer_sound (p := ⟨0,2,4,7,8⟩) ht19
      (by decide : Plucker.infer ⟨0,2,4,7,8⟩ tb19 = some (Bracket.fact (0,7,8) false))
  let tb20 := (Bracket.fact (0,7,8) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨137, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 1 0 3 4 6
def clause : Clause := [[(-1,[34, 126]), (1,[346, 12]), (-1,[46, 123]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 1 0 3 4 8
def clause : Clause := [[(1,[34, 128]), (-1,[348, 12]), (-1,[48, 123]), (-1,[38, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(-1,[46, 128]), (1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 1 0 6 7 8
def clause : Clause := [[(-1,[67, 128]), (1,[678, 12]), (-1,[78, 126]), (-1,[68, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 7 0 3 5 1
def clause : Clause := [[(1,[35, 127]), (-1,[135, 27]), (-1,[15, 237]), (-1,[13, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C17

namespace C18
def terms : SignedPoly := [(1,[(0,5,1)]),(-1,[(0,2,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C18

namespace C19
def terms : SignedPoly := [((249/1000),[]), (-1,[(9,1,0)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := earSupportTerms (1,5,4,6,0) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨0,2,4,1,6⟩
def clause : Clause := [[(1,[24, 16]), (-1,[12, 46]), (-1,[26, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 4 2 3 1 6
def clause : Clause := [[(-1,[123, 46]), (1,[136, 24]), (-1,[126, 34]), (-1,[236, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 4 2 1 6 8
def clause : Clause := [[(-1,[126, 48]), (1,[168, 24]), (-1,[268, 14]), (-1,[128, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 6 0 3 4 1
def clause : Clause := [[(-1,[34, 126]), (-1,[134, 26]), (-1,[14, 236]), (1,[13, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,1,6)
def clause : Clause := [[(1,[12]), (-1,[16]), (-1,[26]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨2,0,1,6,7⟩
def clause : Clause := [[(1,[12, 267]), (-1,[26, 127]), (-1,[27, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (0,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C18.terms (by simpa [C18.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.1) (by decide +kernel),
    signed_clause hs C19.terms (by
      have hO := p.occupied_ear 7 0 (by decide) (triangleTests_sound (a := 1) (b := 0) (c := 2) (x := 6) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 7) (j := 6) (by decide) hO
      change sarea (W 9) (W 1) (W 0) < 249/1000 at hcap
      norm_num [C19.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 1 5 4 6 0 false (351/1000) (66/125) (38/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (1,5,4) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,5,4) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 1 5 4 true
              [(1,[3, 4]), (-1,[4, 5]), (-1,[]), (1,[5])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (5,4,6) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,6,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,6,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 49, 42], ⟨246, false, (63/125)⟩⟩, ⟨.polynomial 1, [11, 50, 27], ⟨16, false, (247407/1000000)⟩⟩, ⟨.polynomial 2, [54, 28, 51, 31, 12], ⟨246, true, (75469/500000)⟩⟩, ⟨.polynomial 3, [53, 30, 51, 31, 14], ⟨127, true, (8699/62500)⟩⟩, ⟨.polynomial 4, [37, 30, 36, 33, 3], ⟨123, true, (3819/40000)⟩⟩, ⟨.polynomial 5, [51, 18, 42, 27, 6], ⟨15, true, (11851/125000)⟩⟩, ⟨.polynomial 6, [49, 33, 23, 57, 47, 34, 9], ⟨17, true, (27267/250000)⟩⟩, ⟨.polynomial 7, [54, 33, 49, 2, 52, 36, 17], ⟨346, true, (6857/40000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (6857/40000)⟩, ⟨17, true, (27267/250000)⟩, ⟨15, true, (11851/125000)⟩, ⟨123, true, (3819/40000)⟩, ⟨127, true, (8699/62500)⟩, ⟨246, true, (75469/500000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨246, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [31, 58, 48, 3, 52, 37, 17], ⟨128, true, (109677/1000000)⟩⟩, ⟨.polynomial 9, [51, 0, 44, 38, 49, 35, 19], ⟨468, true, (174473/1000000)⟩⟩, ⟨.polynomial 10, [46, 1, 44, 36, 45, 6, 20], ⟨678, true, (28317/250000)⟩⟩, ⟨.polynomial 11, [33, 59, 5, 42, 57, 38, 19], ⟨127, true, (4369/25000)⟩⟩, ⟨.polynomial 12, [61, 54, 9], ⟨24, true, (168469/500000)⟩⟩, ⟨.polynomial 13, [58, 55, 5], ⟨34, true, (14297/40000)⟩⟩, ⟨.polynomial 14, [55, 7, 31], ⟨14, true, (73767/250000)⟩⟩, ⟨.polynomial 15, [57, 50, 5], ⟨48, true, (360473/1000000)⟩⟩]
def state1 : List Endpoint := [⟨48, true, (360473/1000000)⟩, ⟨14, true, (73767/250000)⟩, ⟨34, true, (14297/40000)⟩, ⟨24, true, (168469/500000)⟩, ⟨127, true, (4369/25000)⟩, ⟨678, true, (28317/250000)⟩, ⟨468, true, (174473/1000000)⟩, ⟨128, true, (109677/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [52, 51, 5], ⟨78, true, (74817/250000)⟩⟩, ⟨.polynomial 17, [55, 27], ⟨128, true, (80399/500000)⟩⟩, ⟨.polynomial 18, [68], ⟨15, true, (279/1000)⟩⟩, ⟨.polynomial 19, [], ⟨19, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,4, false⟩, [30, 46, 59, 69, 7, 49], ⟨246, true, (163371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [31, 47, 60, 70, 7, 54, 45], ⟨346, true, (44171/200000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 1,8, true⟩, [32, 48, 61, 71, 60, 4], ⟨168, true, (94371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [32, 1, 65, 68, 4, 45, 43], ⟨156, true, (197763/1000000)⟩⟩]
def state2 : List Endpoint := [⟨156, true, (197763/1000000)⟩, ⟨168, true, (94371/1000000)⟩, ⟨346, true, (44171/200000)⟩, ⟨246, true, (163371/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨128, true, (80399/500000)⟩, ⟨78, true, (74817/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [30, 41, 17, 65, 11, 53], ⟨247, true, (94033/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [31, 42, 18, 66, 11, 49], ⟨347, true, (96563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [31, 16, 61, 68, 32, 26], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [31, 4, 62, 66, 80, 22, 57], ⟨236, true, (18661/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [31, 47, 55, 3, 78, 13, 9], ⟨17, true, (56233/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [32, 48, 56, 4, 55, 47, 5], ⟨167, true, (66173/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,6, true⟩, [32, 47, 51, 4, 2, 9, 56], ⟨267, true, (100499/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [4, 1, 46, 48, 64, 26, 3], ⟨237, true, (93391/1000000)⟩⟩]
def state3 : List Endpoint := [⟨237, true, (93391/1000000)⟩, ⟨267, true, (100499/1000000)⟩, ⟨167, true, (66173/500000)⟩, ⟨17, true, (56233/200000)⟩, ⟨236, true, (18661/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨347, true, (96563/1000000)⟩, ⟨247, true, (94033/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨237, true, (93391/1000000)⟩, ⟨267, true, (100499/1000000)⟩, ⟨167, true, (66173/500000)⟩, ⟨17, true, (56233/200000)⟩, ⟨236, true, (18661/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨346, true, (44171/200000)⟩, ⟨19, false, (249/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨128, true, (80399/500000)⟩, ⟨78, true, (74817/250000)⟩, ⟨48, true, (360473/1000000)⟩, ⟨127, true, (4369/25000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨246, false, (63/125)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 10, 12, 13, 14, 15, 16, 20, 30, 31, 35, 36, 37, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 51, 54, 55, 56, 57, 58, 59, 61, 62, 65, 67, 68, 73, 74, 77, 78, 81, 82, 85] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 20, [8, 13], ⟨156, true, (229677/1000000)⟩⟩, ⟨.polynomial 21, [45, 40, 2], ⟨27, true, (286499/1000000)⟩⟩, ⟨.polynomial 22, [44, 43, 8], ⟨34, true, (81371/200000)⟩⟩, ⟨.polynomial 23, [43, 6, 30], ⟨14, true, (93433/200000)⟩⟩, ⟨.polynomial 24, [31, 29, 6], ⟨146, true, (159173/500000)⟩⟩, ⟨.polynomial 25, [50, 46, 49, 1, 27], ⟨16, true, (10057/100000)⟩⟩, ⟨.polynomial 4, [43, 39, 10, 41, 20], ⟨123, true, (23933/250000)⟩⟩, ⟨.polynomial 26, [0, 48, 40, 4, 11, 3, 29], ⟨136, true, (4091/31250)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (4091/31250)⟩, ⟨123, true, (23933/250000)⟩, ⟨16, true, (10057/100000)⟩, ⟨146, true, (159173/500000)⟩, ⟨14, true, (93433/200000)⟩, ⟨34, true, (81371/200000)⟩, ⟨27, true, (286499/1000000)⟩, ⟨156, true, (229677/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [41, 19, 40, 4, 17, 49, 30], ⟨168, true, (133223/1000000)⟩⟩, ⟨.polynomial 9, [50, 18, 47, 44, 20, 42, 30], ⟨468, true, (8117/40000)⟩⟩, ⟨.polynomial 10, [49, 19, 20, 43, 48, 22, 31], ⟨678, true, (6811/50000)⟩⟩, ⟨.polynomial 28, [8, 44, 42, 55, 7, 15, 30], ⟨246, true, (9159/50000)⟩⟩, ⟨.polynomial 11, [41, 10, 20, 12, 55, 46, 32], ⟨127, true, (9903/50000)⟩⟩, ⟨.polynomial 12, [57, 54, 1], ⟨24, true, (18459/50000)⟩⟩, ⟨.polynomial 29, [58, 8, 47], ⟨12, true, (28657/100000)⟩⟩, ⟨.polynomial 15, [56, 53, 5], ⟨48, true, (15557/40000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (15557/40000)⟩, ⟨12, true, (28657/100000)⟩, ⟨24, true, (18459/50000)⟩, ⟨127, true, (9903/50000)⟩, ⟨246, true, (9159/50000)⟩, ⟨678, true, (6811/50000)⟩, ⟨468, true, (8117/40000)⟩, ⟨168, true, (133223/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 30, [10, 54, 7], ⟨18, true, (326793/1000000)⟩⟩, ⟨.polynomial 16, [56, 55, 6], ⟨78, true, (16111/50000)⟩⟩, ⟨.polynomial 17, [1, 39], ⟨128, true, (188343/1000000)⟩⟩, ⟨.polynomial 18, [4], ⟨15, true, (28657/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [42, 8, 61, 64, 5, 16], ⟨16, true, (10159/100000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [42, 54, 0, 65, 19, 8], ⟨267, true, (12997/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [43, 55, 1, 66, 19, 59, 53], ⟨346, true, (115731/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [41, 50, 26, 63, 9, 58], ⟨247, true, (19603/200000)⟩⟩]
def state6 : List Endpoint := [⟨247, true, (19603/200000)⟩, ⟨346, true, (115731/500000)⟩, ⟨267, true, (12997/125000)⟩, ⟨16, true, (10159/100000)⟩, ⟨15, true, (28657/100000)⟩, ⟨128, true, (188343/1000000)⟩, ⟨78, true, (16111/50000)⟩, ⟨18, true, (326793/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [40, 15, 62, 3, 70, 17, 60], ⟨236, true, (93337/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [40, 53, 59, 1, 10, 21, 5], ⟨17, true, (310911/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,6, false⟩, [41, 54, 60, 2, 59, 21, 25], ⟨167, true, (142787/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [32, 0, 52, 54, 64, 20, 2], ⟨237, true, (11679/125000)⟩⟩, ⟨.polynomial 1, [72, 7, 61], ⟨12, true, (28759/100000)⟩⟩, ⟨.polynomial 21, [73, 68, 7], ⟨27, true, (36247/125000)⟩⟩, ⟨.polynomial 22, [72, 71, 7], ⟨34, true, (208731/500000)⟩⟩, ⟨.polynomial 31, [73, 10, 23], ⟨13, true, (162751/500000)⟩⟩]
def state7 : List Endpoint := [⟨13, true, (162751/500000)⟩, ⟨34, true, (208731/500000)⟩, ⟨27, true, (36247/125000)⟩, ⟨12, true, (28759/100000)⟩, ⟨237, true, (11679/125000)⟩, ⟨167, true, (142787/1000000)⟩, ⟨17, true, (310911/1000000)⟩, ⟨236, true, (93337/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨13, true, (162751/500000)⟩, ⟨34, true, (208731/500000)⟩, ⟨27, true, (36247/125000)⟩, ⟨12, true, (28759/100000)⟩, ⟨237, true, (11679/125000)⟩, ⟨17, true, (310911/1000000)⟩, ⟨236, true, (93337/1000000)⟩, ⟨15, true, (28657/100000)⟩, ⟨128, true, (188343/1000000)⟩, ⟨78, true, (16111/50000)⟩, ⟨48, true, (15557/40000)⟩, ⟨24, true, (18459/50000)⟩, ⟨127, true, (9903/50000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 7, 12, 13, 14, 16, 18, 19, 37, 39, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 78] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 23, [41, 5, 28], ⟨14, true, (496911/1000000)⟩⟩, ⟨.polynomial 25, [4, 43, 45, 0, 24], ⟨16, true, (105737/1000000)⟩⟩, ⟨.polynomial 32, [47, 38, 5, 40, 25], ⟨123, true, (47983/500000)⟩⟩, ⟨.polynomial 33, [47, 15, 5, 37, 25], ⟨267, true, (52361/500000)⟩⟩, ⟨.polynomial 26, [1, 46, 38, 5, 10, 3, 27], ⟨136, true, (68209/500000)⟩⟩, ⟨.polynomial 27, [39, 15, 38, 4, 13, 47, 28], ⟨168, true, (7239/50000)⟩⟩, ⟨.polynomial 9, [48, 14, 45, 42, 16, 40, 28], ⟨468, true, (214941/1000000)⟩⟩, ⟨.polynomial 10, [47, 15, 16, 41, 46, 19, 29], ⟨678, true, (30411/200000)⟩⟩]
def state8 : List Endpoint := [⟨678, true, (30411/200000)⟩, ⟨468, true, (214941/1000000)⟩, ⟨168, true, (7239/50000)⟩, ⟨136, true, (68209/500000)⟩, ⟨267, true, (52361/500000)⟩, ⟨123, true, (47983/500000)⟩, ⟨16, true, (105737/1000000)⟩, ⟨14, true, (496911/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 28, [9, 42, 40, 52, 7, 14, 28], ⟨246, true, (23613/125000)⟩⟩, ⟨.polynomial 11, [39, 11, 16, 13, 9, 44, 30], ⟨127, true, (205497/1000000)⟩⟩, ⟨.polynomial 34, [21, 32, 9], ⟨124, true, (108171/250000)⟩⟩, ⟨.polynomial 12, [55, 53, 2], ⟨24, true, (46863/125000)⟩⟩, ⟨.polynomial 29, [56, 10, 46], ⟨12, true, (291737/1000000)⟩⟩, ⟨.polynomial 35, [57, 53, 9], ⟨27, true, (145361/500000)⟩⟩, ⟨.polynomial 15, [56, 53, 7], ⟨48, true, (400941/1000000)⟩⟩, ⟨.polynomial 36, [30, 20, 55], ⟨167, true, (19563/125000)⟩⟩]
def state9 : List Endpoint := [⟨167, true, (19563/125000)⟩, ⟨48, true, (400941/1000000)⟩, ⟨27, true, (145361/500000)⟩, ⟨12, true, (291737/1000000)⟩, ⟨24, true, (46863/125000)⟩, ⟨124, true, (108171/250000)⟩, ⟨127, true, (205497/1000000)⟩, ⟨246, true, (23613/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 30, [14, 55, 10], ⟨18, true, (343517/1000000)⟩⟩, ⟨.polynomial 16, [57, 56, 9], ⟨78, true, (67611/200000)⟩⟩, ⟨.polynomial 17, [1, 40], ⟨128, true, (197981/1000000)⟩⟩, ⟨.polynomial 18, [6], ⟨15, true, (291737/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [43, 11, 62, 64, 7, 19], ⟨16, true, (13287/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [43, 55, 0, 65, 7, 11], ⟨267, true, (53239/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [44, 56, 1, 66, 23, 60, 54], ⟨346, true, (116869/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [42, 51, 28, 64, 11, 12], ⟨247, true, (99743/1000000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (99743/1000000)⟩, ⟨346, true, (116869/500000)⟩, ⟨267, true, (53239/500000)⟩, ⟨16, true, (13287/125000)⟩, ⟨15, true, (291737/1000000)⟩, ⟨128, true, (197981/1000000)⟩, ⟨78, true, (67611/200000)⟩, ⟨18, true, (343517/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [41, 18, 63, 3, 69, 21, 61], ⟨236, true, (46683/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [41, 54, 60, 1, 12, 24, 5], ⟨17, true, (31939/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [39, 10, 52, 54, 64, 23, 1], ⟨237, true, (93469/1000000)⟩⟩, ⟨.polynomial 1, [71, 6, 61], ⟨12, true, (36537/125000)⟩⟩, ⟨.polynomial 21, [72, 68, 6], ⟨27, true, (146239/500000)⟩⟩, ⟨.polynomial 22, [72, 71, 6], ⟨34, true, (209869/500000)⟩⟩, ⟨.polynomial 31, [73, 9, 25], ⟨13, true, (167857/500000)⟩⟩, ⟨.polynomial 23, [72, 5, 59], ⟨14, true, (50539/100000)⟩⟩]
def state11 : List Endpoint := [⟨14, true, (50539/100000)⟩, ⟨13, true, (167857/500000)⟩, ⟨34, true, (209869/500000)⟩, ⟨27, true, (146239/500000)⟩, ⟨12, true, (36537/125000)⟩, ⟨237, true, (93469/1000000)⟩, ⟨17, true, (31939/100000)⟩, ⟨236, true, (46683/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 25, [4, 74, 76, 0, 55], ⟨16, true, (53757/500000)⟩⟩, ⟨.polynomial 32, [78, 22, 5, 71, 56], ⟨123, true, (48857/500000)⟩⟩, ⟨.polynomial 33, [78, 24, 5, 68, 56], ⟨267, true, (21371/200000)⟩⟩, ⟨.polynomial 26, [1, 77, 69, 5, 10, 3, 58], ⟨136, true, (138129/1000000)⟩⟩, ⟨.polynomial 27, [70, 21, 69, 4, 17, 78, 59], ⟨168, true, (74421/500000)⟩⟩, ⟨.polynomial 9, [79, 18, 76, 26, 22, 71, 59], ⟨468, true, (221361/1000000)⟩⟩, ⟨.polynomial 10, [78, 19, 20, 72, 77, 28, 60], ⟨678, true, (159117/1000000)⟩⟩, ⟨.polynomial 28, [9, 73, 71, 83, 7, 14, 59], ⟨246, true, (95223/500000)⟩⟩]
def state12 : List Endpoint := [⟨246, true, (95223/500000)⟩, ⟨678, true, (159117/1000000)⟩, ⟨468, true, (221361/1000000)⟩, ⟨168, true, (74421/500000)⟩, ⟨136, true, (138129/1000000)⟩, ⟨267, true, (21371/200000)⟩, ⟨123, true, (48857/500000)⟩, ⟨16, true, (53757/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨246, true, (95223/500000)⟩, ⟨678, true, (159117/1000000)⟩, ⟨468, true, (221361/1000000)⟩, ⟨168, true, (74421/500000)⟩, ⟨136, true, (138129/1000000)⟩, ⟨267, true, (21371/200000)⟩, ⟨123, true, (48857/500000)⟩, ⟨16, true, (53757/500000)⟩, ⟨14, true, (50539/100000)⟩, ⟨13, true, (167857/500000)⟩, ⟨34, true, (209869/500000)⟩, ⟨27, true, (146239/500000)⟩, ⟨237, true, (93469/1000000)⟩, ⟨17, true, (31939/100000)⟩, ⟨15, true, (291737/1000000)⟩, ⟨24, true, (46863/125000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 20, 28, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 11, [33, 11, 14, 12, 9, 38, 24], ⟨127, true, (41671/200000)⟩⟩, ⟨.polynomial 34, [16, 26, 9], ⟨124, true, (446887/1000000)⟩⟩, ⟨.polynomial 12, [48, 46, 2], ⟨24, true, (188223/500000)⟩⟩, ⟨.polynomial 29, [49, 10, 40], ⟨12, true, (146757/500000)⟩⟩, ⟨.polynomial 35, [50, 46, 9], ⟨27, true, (58571/200000)⟩⟩, ⟨.polynomial 15, [49, 46, 7], ⟨48, true, (407361/1000000)⟩⟩, ⟨.polynomial 36, [24, 19, 48], ⟨167, true, (164983/1000000)⟩⟩, ⟨.polynomial 30, [14, 48, 10], ⟨18, true, (87339/250000)⟩⟩]
def state13 : List Endpoint := [⟨18, true, (87339/250000)⟩, ⟨167, true, (164983/1000000)⟩, ⟨48, true, (407361/1000000)⟩, ⟨27, true, (58571/200000)⟩, ⟨12, true, (146757/500000)⟩, ⟨24, true, (188223/500000)⟩, ⟨124, true, (446887/1000000)⟩, ⟨127, true, (41671/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 16, [50, 49, 9], ⟨78, true, (345117/1000000)⟩⟩, ⟨.polynomial 37, [3, 35], ⟨248, true, (132601/1000000)⟩⟩, ⟨.polynomial 17, [2, 35], ⟨128, true, (201347/1000000)⟩⟩, ⟨.polynomial 18, [7], ⟨15, true, (146757/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [38, 12, 56, 58, 8, 20], ⟨16, true, (53839/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [38, 50, 0, 59, 8, 12], ⟨267, true, (107549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [39, 51, 1, 60, 24, 54, 49], ⟨346, true, (117113/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [37, 46, 28, 58, 12, 13], ⟨247, true, (12711/125000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (12711/125000)⟩, ⟨346, true, (117113/500000)⟩, ⟨267, true, (107549/1000000)⟩, ⟨16, true, (53839/500000)⟩, ⟨15, true, (146757/500000)⟩, ⟨128, true, (201347/1000000)⟩, ⟨248, true, (132601/1000000)⟩, ⟨78, true, (345117/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [37, 18, 57, 60, 42, 6], ⟨246, false, (251591/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [37, 20, 58, 4, 64, 23, 56], ⟨236, true, (46791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [37, 50, 56, 2, 14, 26, 6], ⟨17, true, (322071/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [35, 12, 48, 50, 59, 25, 1], ⟨237, true, (46873/500000)⟩⟩, ⟨.polynomial 1, [66, 7, 57], ⟨12, true, (146839/500000)⟩⟩, ⟨.polynomial 21, [67, 63, 7], ⟨27, true, (293549/1000000)⟩⟩, ⟨.polynomial 22, [67, 66, 7], ⟨34, true, (210113/500000)⟩⟩, ⟨.polynomial 31, [68, 10, 27], ⟨13, true, (338807/1000000)⟩⟩]
def state15 : List Endpoint := [⟨13, true, (338807/1000000)⟩, ⟨34, true, (210113/500000)⟩, ⟨27, true, (293549/1000000)⟩, ⟨12, true, (146839/500000)⟩, ⟨237, true, (46873/500000)⟩, ⟨17, true, (322071/1000000)⟩, ⟨236, true, (46791/500000)⟩, ⟨246, false, (251591/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [67, 5, 55], ⟨14, true, (508071/1000000)⟩⟩, ⟨.polynomial 25, [4, 69, 71, 0, 51], ⟨16, true, (108061/1000000)⟩⟩, ⟨.polynomial 33, [72, 25, 4, 63, 51], ⟨267, true, (53849/500000)⟩⟩, ⟨.polynomial 4, [67, 64, 9, 25, 10], ⟨123, true, (1003/10000)⟩⟩, ⟨.polynomial 26, [0, 72, 65, 5, 10, 3, 54], ⟨136, true, (27813/200000)⟩⟩, ⟨.polynomial 27, [66, 23, 65, 4, 18, 73, 55], ⟨168, true, (75261/500000)⟩⟩, ⟨.polynomial 9, [74, 19, 71, 28, 24, 67, 55], ⟨468, true, (56627/250000)⟩⟩, ⟨.polynomial 10, [73, 20, 22, 68, 72, 30, 56], ⟨678, true, (10123/62500)⟩⟩]
def state16 : List Endpoint := [⟨678, true, (10123/62500)⟩, ⟨468, true, (56627/250000)⟩, ⟨168, true, (75261/500000)⟩, ⟨136, true, (27813/200000)⟩, ⟨123, true, (1003/10000)⟩, ⟨267, true, (53849/500000)⟩, ⟨16, true, (108061/1000000)⟩, ⟨14, true, (508071/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨678, true, (10123/62500)⟩, ⟨468, true, (56627/250000)⟩, ⟨168, true, (75261/500000)⟩, ⟨136, true, (27813/200000)⟩, ⟨123, true, (1003/10000)⟩, ⟨267, true, (53849/500000)⟩, ⟨16, true, (108061/1000000)⟩, ⟨14, true, (508071/1000000)⟩, ⟨13, true, (338807/1000000)⟩, ⟨34, true, (210113/500000)⟩, ⟨27, true, (293549/1000000)⟩, ⟨237, true, (46873/500000)⟩, ⟨17, true, (322071/1000000)⟩, ⟨236, true, (46791/500000)⟩, ⟨15, true, (146757/500000)⟩, ⟨24, true, (188223/500000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 20, 29, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 28, [9, 37, 35, 46, 7, 13, 23], ⟨246, true, (9553/50000)⟩⟩, ⟨.polynomial 11, [34, 11, 15, 12, 9, 39, 25], ⟨127, true, (52371/250000)⟩⟩, ⟨.polynomial 34, [17, 27, 9], ⟨124, true, (45111/100000)⟩⟩, ⟨.polynomial 12, [49, 47, 2], ⟨24, true, (18853/50000)⟩⟩, ⟨.polynomial 29, [50, 10, 41], ⟨12, true, (294061/1000000)⟩⟩, ⟨.polynomial 35, [51, 47, 10], ⟨27, true, (146849/500000)⟩⟩, ⟨.polynomial 15, [50, 47, 7], ⟨48, true, (103127/250000)⟩⟩, ⟨.polynomial 36, [25, 19, 49], ⟨167, true, (10479/62500)⟩⟩]
def state17 : List Endpoint := [⟨167, true, (10479/62500)⟩, ⟨48, true, (103127/250000)⟩, ⟨27, true, (146849/500000)⟩, ⟨12, true, (294061/1000000)⟩, ⟨24, true, (18853/50000)⟩, ⟨124, true, (45111/100000)⟩, ⟨127, true, (52371/250000)⟩, ⟨246, true, (9553/50000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 30, [14, 49, 10], ⟨18, true, (351583/1000000)⟩⟩, ⟨.polynomial 16, [51, 50, 9], ⟨78, true, (5437/15625)⟩⟩, ⟨.polynomial 37, [3, 36], ⟨248, true, (33569/250000)⟩⟩, ⟨.polynomial 17, [2, 36], ⟨128, true, (20263/100000)⟩⟩, ⟨.polynomial 18, [7], ⟨15, true, (294061/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [39, 12, 57, 59, 8, 20], ⟨16, true, (108113/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [39, 51, 0, 60, 8, 12], ⟨267, true, (26993/250000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [40, 52, 1, 61, 24, 55, 50], ⟨346, true, (234331/1000000)⟩⟩]
def state18 : List Endpoint := [⟨346, true, (234331/1000000)⟩, ⟨267, true, (26993/250000)⟩, ⟨16, true, (108113/1000000)⟩, ⟨15, true, (294061/1000000)⟩, ⟨128, true, (20263/100000)⟩, ⟨248, true, (33569/250000)⟩, ⟨78, true, (5437/15625)⟩, ⟨18, true, (351583/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [38, 47, 28, 59, 12, 13], ⟨247, true, (20457/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [38, 18, 58, 61, 43, 6], ⟨246, false, (20119/40000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [38, 20, 59, 4, 65, 22, 57], ⟨236, true, (93901/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [38, 51, 57, 2, 14, 26, 6], ⟨17, true, (64581/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [36, 12, 49, 51, 60, 24, 1], ⟨237, true, (18831/200000)⟩⟩, ⟨.polynomial 1, [67, 7, 58], ⟨12, true, (294113/1000000)⟩⟩, ⟨.polynomial 21, [68, 64, 7], ⟨27, true, (73493/250000)⟩⟩, ⟨.polynomial 22, [68, 67, 7], ⟨34, true, (420331/1000000)⟩⟩]
def state19 : List Endpoint := [⟨34, true, (420331/1000000)⟩, ⟨27, true, (73493/250000)⟩, ⟨12, true, (294113/1000000)⟩, ⟨237, true, (18831/200000)⟩, ⟨17, true, (64581/200000)⟩, ⟨236, true, (93901/1000000)⟩, ⟨246, false, (20119/40000)⟩, ⟨247, true, (20457/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 31, [69, 10, 27], ⟨13, true, (170089/500000)⟩⟩, ⟨.polynomial 23, [68, 5, 56], ⟨14, true, (101781/200000)⟩⟩, ⟨.polynomial 25, [4, 70, 72, 0, 52], ⟨16, true, (13529/125000)⟩⟩, ⟨.polynomial 33, [73, 25, 4, 64, 52], ⟨267, true, (108031/1000000)⟩⟩, ⟨.polynomial 4, [68, 65, 9, 25, 10], ⟨123, true, (101413/1000000)⟩⟩, ⟨.polynomial 26, [0, 73, 66, 5, 10, 3, 55], ⟨136, true, (69789/500000)⟩⟩, ⟨.polynomial 27, [67, 23, 66, 4, 18, 74, 56], ⟨168, true, (151501/1000000)⟩⟩, ⟨.polynomial 9, [75, 19, 72, 28, 24, 68, 56], ⟨468, true, (114397/500000)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (114397/500000)⟩, ⟨168, true, (151501/1000000)⟩, ⟨136, true, (69789/500000)⟩, ⟨123, true, (101413/1000000)⟩, ⟨267, true, (108031/1000000)⟩, ⟨16, true, (13529/125000)⟩, ⟨14, true, (101781/200000)⟩, ⟨13, true, (170089/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [74, 20, 22, 69, 73, 30, 57], ⟨678, true, (163097/1000000)⟩⟩, ⟨.polynomial 28, [9, 70, 68, 79, 7, 14, 56], ⟨246, true, (191439/1000000)⟩⟩, ⟨.polynomial 11, [67, 11, 21, 13, 9, 72, 58], ⟨127, true, (210031/1000000)⟩⟩, ⟨.polynomial 34, [31, 60, 9], ⟨124, true, (226279/500000)⟩⟩, ⟨.polynomial 12, [82, 80, 2], ⟨24, true, (377439/1000000)⟩⟩, ⟨.polynomial 29, [83, 10, 74], ⟨12, true, (36779/125000)⟩⟩, ⟨.polynomial 35, [84, 80, 10], ⟨27, true, (294031/1000000)⟩⟩, ⟨.polynomial 15, [83, 80, 7], ⟨48, true, (207397/500000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (207397/500000)⟩, ⟨27, true, (294031/1000000)⟩, ⟨12, true, (36779/125000)⟩, ⟨24, true, (377439/1000000)⟩, ⟨124, true, (226279/500000)⟩, ⟨127, true, (210031/1000000)⟩, ⟨246, true, (191439/1000000)⟩, ⟨678, true, (163097/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨48, true, (207397/500000)⟩, ⟨27, true, (294031/1000000)⟩, ⟨12, true, (36779/125000)⟩, ⟨24, true, (377439/1000000)⟩, ⟨124, true, (226279/500000)⟩, ⟨127, true, (210031/1000000)⟩, ⟨246, true, (191439/1000000)⟩, ⟨678, true, (163097/1000000)⟩, ⟨468, true, (114397/500000)⟩, ⟨168, true, (151501/1000000)⟩, ⟨136, true, (69789/500000)⟩, ⟨123, true, (101413/1000000)⟩, ⟨16, true, (13529/125000)⟩, ⟨14, true, (101781/200000)⟩, ⟨34, true, (420331/1000000)⟩, ⟨17, true, (64581/200000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 20, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 36, [18, 15, 42], ⟨167, true, (84249/500000)⟩⟩, ⟨.polynomial 30, [13, 42, 10], ⟨18, true, (352733/1000000)⟩⟩, ⟨.polynomial 16, [44, 43, 9], ⟨78, true, (349097/1000000)⟩⟩, ⟨.polynomial 37, [3, 29], ⟨248, true, (6751/50000)⟩⟩, ⟨.polynomial 17, [2, 29], ⟨128, true, (203293/1000000)⟩⟩, ⟨.polynomial 18, [7], ⟨15, true, (36779/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [32, 12, 50, 52, 8, 19], ⟨16, true, (13531/125000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [32, 44, 0, 53, 8, 12], ⟨267, true, (108161/1000000)⟩⟩]
def state22 : List Endpoint := [⟨267, true, (108161/1000000)⟩, ⟨16, true, (13531/125000)⟩, ⟨15, true, (36779/125000)⟩, ⟨128, true, (203293/1000000)⟩, ⟨248, true, (6751/50000)⟩, ⟨78, true, (349097/1000000)⟩, ⟨18, true, (352733/1000000)⟩, ⟨167, true, (84249/500000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [33, 45, 1, 54, 22, 48, 43], ⟨346, true, (234353/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [31, 40, 24, 52, 12, 13], ⟨247, true, (102511/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [31, 18, 51, 54, 36, 6], ⟨246, false, (125721/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [31, 20, 52, 4, 58, 22, 50], ⟨236, true, (94039/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [31, 44, 50, 2, 14, 25, 6], ⟨17, true, (161583/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [29, 12, 42, 44, 53, 24, 1], ⟨237, true, (94331/1000000)⟩⟩, ⟨.polynomial 1, [60, 7, 51], ⟨12, true, (36781/125000)⟩⟩, ⟨.polynomial 21, [61, 57, 7], ⟨27, true, (294161/1000000)⟩⟩]
def state23 : List Endpoint := [⟨27, true, (294161/1000000)⟩, ⟨12, true, (36781/125000)⟩, ⟨237, true, (94331/1000000)⟩, ⟨17, true, (161583/500000)⟩, ⟨236, true, (94039/1000000)⟩, ⟨246, false, (125721/250000)⟩, ⟨247, true, (102511/1000000)⟩, ⟨346, true, (234353/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 22, [61, 60, 7], ⟨34, true, (420353/1000000)⟩⟩, ⟨.polynomial 31, [62, 10, 27], ⟨13, true, (170413/500000)⟩⟩, ⟨.polynomial 23, [61, 5, 49], ⟨14, true, (254583/500000)⟩⟩, ⟨.polynomial 25, [4, 63, 65, 0, 45], ⟨16, true, (54143/500000)⟩⟩, ⟨.polynomial 33, [66, 25, 4, 57, 45], ⟨267, true, (108189/1000000)⟩⟩, ⟨.polynomial 4, [61, 58, 9, 25, 10], ⟨123, true, (50913/500000)⟩⟩, ⟨.polynomial 26, [0, 66, 59, 5, 10, 3, 48], ⟨136, true, (69887/500000)⟩⟩, ⟨.polynomial 27, [60, 23, 59, 4, 18, 67, 49], ⟨168, true, (75967/500000)⟩⟩]
def state24 : List Endpoint := [⟨168, true, (75967/500000)⟩, ⟨136, true, (69887/500000)⟩, ⟨123, true, (50913/500000)⟩, ⟨267, true, (108189/1000000)⟩, ⟨16, true, (54143/500000)⟩, ⟨14, true, (254583/500000)⟩, ⟨13, true, (170413/500000)⟩, ⟨34, true, (420353/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 9, [68, 19, 65, 28, 24, 61, 49], ⟨468, true, (114869/500000)⟩⟩, ⟨.polynomial 10, [67, 20, 22, 62, 66, 30, 50], ⟨678, true, (163599/1000000)⟩⟩, ⟨.polynomial 28, [9, 63, 61, 72, 7, 14, 49], ⟨246, true, (95793/500000)⟩⟩, ⟨.polynomial 11, [60, 11, 21, 13, 9, 65, 51], ⟨127, true, (52567/250000)⟩⟩, ⟨.polynomial 34, [31, 53, 9], ⟨124, true, (226599/500000)⟩⟩, ⟨.polynomial 12, [75, 73, 2], ⟨24, true, (188793/500000)⟩⟩, ⟨.polynomial 29, [76, 10, 67], ⟨12, true, (147143/500000)⟩⟩, ⟨.polynomial 35, [77, 73, 10], ⟨27, true, (294189/1000000)⟩⟩]
def state25 : List Endpoint := [⟨27, true, (294189/1000000)⟩, ⟨12, true, (147143/500000)⟩, ⟨24, true, (188793/500000)⟩, ⟨124, true, (226599/500000)⟩, ⟨127, true, (52567/250000)⟩, ⟨246, true, (95793/500000)⟩, ⟨678, true, (163599/1000000)⟩, ⟨468, true, (114869/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨27, true, (294189/1000000)⟩, ⟨12, true, (147143/500000)⟩, ⟨24, true, (188793/500000)⟩, ⟨124, true, (226599/500000)⟩, ⟨127, true, (52567/250000)⟩, ⟨246, true, (95793/500000)⟩, ⟨678, true, (163599/1000000)⟩, ⟨468, true, (114869/500000)⟩, ⟨168, true, (75967/500000)⟩, ⟨136, true, (69887/500000)⟩, ⟨123, true, (50913/500000)⟩, ⟨16, true, (54143/500000)⟩, ⟨14, true, (254583/500000)⟩, ⟨34, true, (420353/1000000)⟩, ⟨17, true, (161583/500000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 19, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [43, 40, 7], ⟨48, true, (207869/500000)⟩⟩, ⟨.polynomial 36, [18, 15, 42], ⟨167, true, (168759/1000000)⟩⟩, ⟨.polynomial 30, [13, 42, 10], ⟨18, true, (17661/50000)⟩⟩, ⟨.polynomial 16, [44, 43, 9], ⟨78, true, (349599/1000000)⟩⟩, ⟨.polynomial 37, [3, 29], ⟨248, true, (4229/31250)⟩⟩, ⟨.polynomial 17, [2, 29], ⟨128, true, (101787/500000)⟩⟩, ⟨.polynomial 18, [7], ⟨15, true, (147143/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [32, 12, 50, 52, 8, 19], ⟨16, true, (108291/1000000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (108291/1000000)⟩, ⟨15, true, (147143/500000)⟩, ⟨128, true, (101787/500000)⟩, ⟨248, true, (4229/31250)⟩, ⟨78, true, (349599/1000000)⟩, ⟨18, true, (17661/50000)⟩, ⟨167, true, (168759/1000000)⟩, ⟨48, true, (207869/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [32, 44, 0, 53, 8, 12], ⟨267, true, (54123/500000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [33, 45, 1, 54, 22, 48, 43], ⟨346, true, (117179/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [31, 40, 24, 52, 12, 13], ⟨247, true, (6413/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [31, 18, 51, 54, 36, 6], ⟨246, false, (100569/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [31, 20, 52, 4, 58, 22, 50], ⟨236, true, (9409/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [31, 44, 50, 2, 14, 25, 6], ⟨17, true, (20203/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [29, 12, 42, 44, 53, 24, 1], ⟨237, true, (94397/1000000)⟩⟩, ⟨.polynomial 1, [60, 7, 51], ⟨12, true, (294291/1000000)⟩⟩]
def state27 : List Endpoint := [⟨12, true, (294291/1000000)⟩, ⟨237, true, (94397/1000000)⟩, ⟨17, true, (20203/62500)⟩, ⟨236, true, (9409/100000)⟩, ⟨246, false, (100569/200000)⟩, ⟨247, true, (6413/62500)⟩, ⟨346, true, (117179/500000)⟩, ⟨267, true, (54123/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 21, [61, 57, 7], ⟨27, true, (147123/500000)⟩⟩, ⟨.polynomial 22, [61, 60, 7], ⟨34, true, (210179/500000)⟩⟩, ⟨.polynomial 31, [62, 10, 27], ⟨13, true, (68213/200000)⟩⟩, ⟨.polynomial 23, [61, 5, 49], ⟨14, true, (7957/15625)⟩⟩, ⟨.polynomial 25, [4, 63, 65, 0, 45], ⟨16, true, (108303/1000000)⟩⟩, ⟨.polynomial 33, [66, 25, 4, 57, 45], ⟨267, true, (54129/500000)⟩⟩, ⟨.polynomial 4, [61, 58, 9, 25, 10], ⟨123, true, (51/500)⟩⟩, ⟨.polynomial 26, [0, 66, 59, 5, 10, 3, 48], ⟨136, true, (139847/1000000)⟩⟩]
def state28 : List Endpoint := [⟨136, true, (139847/1000000)⟩, ⟨123, true, (51/500)⟩, ⟨267, true, (54129/500000)⟩, ⟨16, true, (108303/1000000)⟩, ⟨14, true, (7957/15625)⟩, ⟨13, true, (68213/200000)⟩, ⟨34, true, (210179/500000)⟩, ⟨27, true, (147123/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 27, [60, 23, 59, 4, 18, 67, 49], ⟨168, true, (15211/100000)⟩⟩, ⟨.polynomial 9, [68, 19, 65, 28, 24, 61, 49], ⟨468, true, (115069/500000)⟩⟩, ⟨.polynomial 10, [67, 20, 22, 62, 66, 30, 50], ⟨678, true, (81909/500000)⟩⟩, ⟨.polynomial 28, [9, 63, 61, 72, 7, 14, 49], ⟨246, true, (95819/500000)⟩⟩, ⟨.polynomial 11, [60, 11, 21, 13, 9, 65, 51], ⟨127, true, (210363/1000000)⟩⟩, ⟨.polynomial 34, [31, 53, 9], ⟨124, true, (453427/1000000)⟩⟩, ⟨.polynomial 12, [75, 73, 2], ⟨24, true, (188819/500000)⟩⟩, ⟨.polynomial 29, [76, 10, 67], ⟨12, true, (294303/1000000)⟩⟩]
def state29 : List Endpoint := [⟨12, true, (294303/1000000)⟩, ⟨24, true, (188819/500000)⟩, ⟨124, true, (453427/1000000)⟩, ⟨127, true, (210363/1000000)⟩, ⟨246, true, (95819/500000)⟩, ⟨678, true, (81909/500000)⟩, ⟨468, true, (115069/500000)⟩, ⟨168, true, (15211/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨12, true, (294303/1000000)⟩, ⟨24, true, (188819/500000)⟩, ⟨124, true, (453427/1000000)⟩, ⟨127, true, (210363/1000000)⟩, ⟨246, true, (95819/500000)⟩, ⟨678, true, (81909/500000)⟩, ⟨468, true, (115069/500000)⟩, ⟨168, true, (15211/100000)⟩, ⟨136, true, (139847/1000000)⟩, ⟨123, true, (51/500)⟩, ⟨267, true, (54129/500000)⟩, ⟨16, true, (108303/1000000)⟩, ⟨14, true, (7957/15625)⟩, ⟨34, true, (210179/500000)⟩, ⟨17, true, (20203/62500)⟩, ⟨146, false, (659989/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨16, false, (247407/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 18, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 35, [45, 41, 10], ⟨27, true, (147129/500000)⟩⟩, ⟨.polynomial 15, [44, 41, 7], ⟨48, true, (208069/500000)⟩⟩, ⟨.polynomial 36, [19, 16, 43], ⟨167, true, (168841/1000000)⟩⟩, ⟨.polynomial 30, [14, 43, 10], ⟨18, true, (353413/1000000)⟩⟩, ⟨.polynomial 16, [45, 44, 9], ⟨78, true, (174909/500000)⟩⟩, ⟨.polynomial 37, [3, 30], ⟨248, true, (67729/500000)⟩⟩, ⟨.polynomial 17, [2, 30], ⟨128, true, (40737/200000)⟩⟩, ⟨.polynomial 18, [7], ⟨15, true, (294303/1000000)⟩⟩]
def state30 : List Endpoint := [⟨15, true, (294303/1000000)⟩, ⟨128, true, (40737/200000)⟩, ⟨248, true, (67729/500000)⟩, ⟨78, true, (174909/500000)⟩, ⟨18, true, (353413/1000000)⟩, ⟨167, true, (168841/1000000)⟩, ⟨48, true, (208069/500000)⟩, ⟨27, true, (147129/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 0,1, true⟩, [33, 12, 51, 53, 8, 20], ⟨16, true, (6769/62500)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [33, 45, 0, 54, 8, 12], ⟨267, true, (108281/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,1), 6, 3,4, false⟩, [34, 46, 1, 55, 23, 49, 44], ⟨346, true, (234359/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [32, 41, 25, 53, 12, 13], ⟨247, true, (102643/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [32, 18, 52, 55, 37, 6], ⟨246, false, (502829/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [32, 20, 53, 4, 59, 22, 51], ⟨236, true, (94111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [32, 45, 51, 2, 14, 26, 6], ⟨17, true, (323273/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [30, 12, 43, 45, 54, 24, 1], ⟨237, true, (11803/125000)⟩⟩]
def state31 : List Endpoint := [⟨237, true, (11803/125000)⟩, ⟨17, true, (323273/1000000)⟩, ⟨236, true, (94111/1000000)⟩, ⟨246, false, (502829/1000000)⟩, ⟨247, true, (102643/1000000)⟩, ⟨346, true, (234359/1000000)⟩, ⟨267, true, (108281/1000000)⟩, ⟨16, true, (6769/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 1, [61, 7, 52], ⟨12, true, (9197/31250)⟩⟩, ⟨.polynomial 21, [62, 58, 7], ⟨27, true, (294281/1000000)⟩⟩, ⟨.polynomial 22, [62, 61, 7], ⟨34, true, (420359/1000000)⟩⟩, ⟨.polynomial 31, [63, 10, 27], ⟨13, true, (341151/1000000)⟩⟩, ⟨.polynomial 23, [62, 5, 50], ⟨14, true, (509273/1000000)⟩⟩, ⟨.polynomial 25, [4, 64, 66, 0, 46], ⟨16, true, (27077/250000)⟩⟩, ⟨.polynomial 33, [67, 25, 4, 58, 46], ⟨267, true, (54143/500000)⟩⟩, ⟨.polynomial 4, [62, 59, 9, 25, 10], ⟨123, true, (20413/200000)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (20413/200000)⟩, ⟨267, true, (54143/500000)⟩, ⟨16, true, (27077/250000)⟩, ⟨14, true, (509273/1000000)⟩, ⟨13, true, (341151/1000000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨27, true, (294281/1000000)⟩, ⟨12, true, (9197/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 27, [60, 22, 59, 3, 17, 67, 49], ⟨168, true, (76091/500000)⟩⟩, ⟨.polynomial 9, [68, 18, 65, 27, 23, 61, 49], ⟨468, true, (230297/1000000)⟩⟩, ⟨.polynomial 10, [67, 19, 21, 62, 66, 29, 50], ⟨678, true, (163909/1000000)⟩⟩, ⟨.polynomial 28, [8, 63, 61, 72, 6, 13, 49], ⟨246, true, (95829/500000)⟩⟩, ⟨.polynomial 11, [60, 10, 20, 12, 8, 65, 51], ⟨127, true, (263/1250)⟩⟩, ⟨.polynomial 34, [30, 53, 8], ⟨124, true, (7086/15625)⟩⟩, ⟨.polynomial 12, [75, 73, 2], ⟨24, true, (188829/500000)⟩⟩, ⟨.polynomial 29, [76, 9, 67], ⟨12, true, (73577/250000)⟩⟩]
def state33 : List Endpoint := [⟨12, true, (73577/250000)⟩, ⟨24, true, (188829/500000)⟩, ⟨124, true, (7086/15625)⟩, ⟨127, true, (263/1250)⟩, ⟨246, true, (95829/500000)⟩, ⟨678, true, (163909/1000000)⟩, ⟨468, true, (230297/1000000)⟩, ⟨168, true, (76091/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨12, true, (73577/250000)⟩, ⟨24, true, (188829/500000)⟩, ⟨124, true, (7086/15625)⟩, ⟨127, true, (263/1250)⟩, ⟨678, true, (163909/1000000)⟩, ⟨468, true, (230297/1000000)⟩, ⟨168, true, (76091/500000)⟩, ⟨123, true, (20413/200000)⟩, ⟨267, true, (54143/500000)⟩, ⟨16, true, (27077/250000)⟩, ⟨14, true, (509273/1000000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨17, true, (323273/1000000)⟩, ⟨19, false, (249/1000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 17, 48, 50, 51, 52, 53, 54, 56, 57, 58, 59, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 35, [38, 34, 8], ⟨27, true, (147143/500000)⟩⟩, ⟨.polynomial 15, [37, 34, 6], ⟨48, true, (416297/1000000)⟩⟩, ⟨.polynomial 30, [11, 35, 8], ⟨18, true, (35349/100000)⟩⟩, ⟨.polynomial 16, [37, 36, 7], ⟨78, true, (349909/1000000)⟩⟩, ⟨.polynomial 37, [2, 24], ⟨248, true, (13551/100000)⟩⟩, ⟨.polynomial 17, [2, 24], ⟨128, true, (203729/1000000)⟩⟩, ⟨.polynomial 38, [18, 19], ⟨79, true, (244587/1000000)⟩⟩, ⟨.polynomial 18, [7], ⟨15, true, (73577/250000)⟩⟩]
def state34 : List Endpoint := [⟨15, true, (73577/250000)⟩, ⟨79, true, (244587/1000000)⟩, ⟨128, true, (203729/1000000)⟩, ⟨248, true, (13551/100000)⟩, ⟨78, true, (349909/1000000)⟩, ⟨18, true, (35349/100000)⟩, ⟨48, true, (416297/1000000)⟩, ⟨27, true, (147143/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,2,1), 6, 2,7, false⟩, [27, 37, 17, 46, 7, 11], ⟨267, true, (21659/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [26, 33, 21, 44, 10, 11], ⟨247, true, (20531/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,4, true⟩, [26, 15, 43, 46, 30, 5], ⟨246, false, (502823/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [26, 17, 44, 20, 50, 18, 42], ⟨236, true, (94119/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [26, 37, 42, 2, 12, 22, 4], ⟨17, true, (323281/1000000)⟩⟩, ⟨.polynomial 21, [51, 47, 4], ⟨27, true, (58859/200000)⟩⟩, ⟨.polynomial 23, [49, 1, 38], ⟨14, true, (509281/1000000)⟩⟩, ⟨.polynomial 39, [50, 8, 37], ⟨49, true, (430587/1000000)⟩⟩]
def state35 : List Endpoint := [⟨49, true, (430587/1000000)⟩, ⟨14, true, (509281/1000000)⟩, ⟨27, true, (58859/200000)⟩, ⟨17, true, (323281/1000000)⟩, ⟨236, true, (94119/1000000)⟩, ⟨246, false, (502823/1000000)⟩, ⟨247, true, (20531/200000)⟩, ⟨267, true, (21659/200000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 25, [16, 52, 54, 1, 36], ⟨16, true, (108309/1000000)⟩⟩, ⟨.polynomial 33, [55, 20, 3, 46, 36], ⟨267, true, (108297/1000000)⟩⟩, ⟨.polynomial 4, [50, 47, 6, 20, 7], ⟨123, true, (12761/125000)⟩⟩, ⟨.polynomial 26, [0, 55, 48, 30, 7, 4, 39], ⟨136, true, (34971/250000)⟩⟩, ⟨.polynomial 27, [49, 18, 48, 5, 14, 56, 40], ⟨168, true, (15221/100000)⟩⟩, ⟨.polynomial 9, [57, 15, 54, 23, 19, 50, 40], ⟨468, true, (230357/1000000)⟩⟩, ⟨.polynomial 10, [56, 16, 18, 51, 55, 25, 41], ⟨678, true, (81973/500000)⟩⟩, ⟨.polynomial 28, [34, 52, 50, 61, 8, 11, 41], ⟨246, true, (38333/200000)⟩⟩]
def state36 : List Endpoint := [⟨246, true, (38333/200000)⟩, ⟨678, true, (81973/500000)⟩, ⟨468, true, (230357/1000000)⟩, ⟨168, true, (15221/100000)⟩, ⟨136, true, (34971/250000)⟩, ⟨123, true, (12761/125000)⟩, ⟨267, true, (108297/1000000)⟩, ⟨16, true, (108309/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 34, [25, 43, 9], ⟨124, true, (113383/250000)⟩⟩, ⟨.polynomial 12, [63, 61, 1], ⟨24, true, (75533/200000)⟩⟩, ⟨.polynomial 29, [64, 9, 55], ⟨12, true, (294309/1000000)⟩⟩, ⟨.polynomial 29, [46, 10, 56], ⟨26, false, (116049/500000)⟩⟩, ⟨.polynomial 35, [66, 62, 10], ⟨27, true, (294297/1000000)⟩⟩, ⟨.polynomial 40, [66, 12, 9], ⟨13, true, (341193/1000000)⟩⟩, ⟨.polynomial 15, [66, 63, 8], ⟨48, true, (416357/1000000)⟩⟩, ⟨.polynomial 16, [65, 64, 8], ⟨78, true, (174973/500000)⟩⟩]
def state37 : List Endpoint := [⟨78, true, (174973/500000)⟩, ⟨48, true, (416357/1000000)⟩, ⟨13, true, (341193/1000000)⟩, ⟨27, true, (294297/1000000)⟩, ⟨26, false, (116049/500000)⟩, ⟨12, true, (294309/1000000)⟩, ⟨24, true, (75533/200000)⟩, ⟨124, true, (113383/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨78, true, (174973/500000)⟩, ⟨48, true, (416357/1000000)⟩, ⟨13, true, (341193/1000000)⟩, ⟨27, true, (294297/1000000)⟩, ⟨26, false, (116049/500000)⟩, ⟨12, true, (294309/1000000)⟩, ⟨24, true, (75533/200000)⟩, ⟨124, true, (113383/250000)⟩, ⟨678, true, (81973/500000)⟩, ⟨468, true, (230357/1000000)⟩, ⟨168, true, (15221/100000)⟩, ⟨136, true, (34971/250000)⟩, ⟨123, true, (12761/125000)⟩, ⟨16, true, (108309/1000000)⟩, ⟨49, true, (430587/1000000)⟩, ⟨14, true, (509281/1000000)⟩, ⟨17, true, (323281/1000000)⟩, ⟨34, true, (420359/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨24, false, (69/100)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 43, 46, 47, 49, 52, 53, 55, 56, 57, 58, 61, 62, 63, 65, 67, 68, 71] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 37, [1, 21], ⟨248, true, (135529/1000000)⟩⟩, ⟨.polynomial 18, [6], ⟨15, true, (294309/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [22, 26, 18, 33, 8, 9], ⟨247, true, (102659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [22, 13, 33, 16, 36, 15, 32], ⟨236, true, (47061/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,1, true⟩, [22, 29, 32, 1, 9, 19, 2], ⟨17, true, (323283/1000000)⟩⟩]
def state38 : List Endpoint := [⟨17, true, (323283/1000000)⟩, ⟨236, true, (47061/500000)⟩, ⟨247, true, (102659/1000000)⟩, ⟨15, true, (294309/1000000)⟩, ⟨248, true, (135529/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-294309/1000000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-420359/1000000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-341193/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-416357/1000000),[])]
def factor4 : Polynomial := [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12]), ((-430587/1000000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-135529/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[1, 7]), (1,[0, 1]), (-1,[0, 6]), ((116049/500000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-47061/500000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-230357/1000000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-108309/1000000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-34971/250000),[])]
def factor15 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8]), ((-294297/1000000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-323283/1000000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-81973/500000),[])]
def factor18 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor24 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-174973/500000),[])]
def factor25 : Polynomial := [(1,[2]),(-1,[4])]
def factor26 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[4]), (-1,[1]), ((-21/250),[])]
def factor34 : Polynomial := [(1,[6]), (-1,[1])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (294309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((294309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨34, true, (420359/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((420359/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (341193/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((341193/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (416357/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((416357/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨49, true, (430587/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,9) true hs (by decide) (by decide +kernel)
    change (((430587/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,9)) at he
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
  · have he := hb (⟨248, true, (135529/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((135529/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, false, (116049/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,2,6)) ≤ (((116049/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (47061/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((47061/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (230357/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((230357/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (108309/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((108309/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (34971/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((34971/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨27, true, (294297/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,7) true hs (by decide) (by decide +kernel)
    change (((294297/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (323283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((323283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (81973/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((81973/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (174973/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((174973/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_bounds.overlap_rational.2.2.1
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]

def terminalBox : Box := [((196459/1000000),(36517/100000)), ((195427/500000),(31657/55000)), ((645529/1000000),(863243/1000000)), ((269931/500000),(21857/25000)), ((237427/500000),(863243/1000000)), ((63483/100000),(21857/25000)), ((71919/500000),(320879/1000000)), ((45257/200000),(495883/1000000)), ((3107/6250),(220/251)), ((126813/250000),(156699/200000)), ((788001/1000000),1), ((196459/1000000),(230069/500000)), ((34301/250000),(31657/55000)), ((79239/100000),1)]

def box0 : Box := [((31/251),(36517/100000)), ((195427/500000),(31657/55000)), ((226559/500000),(220/251)), ((269931/500000),(220/251)), ((23343/55000),(220/251)), ((63483/100000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(230069/500000)), ((31/251),(31657/55000)), ((121103/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(36517/100000)⟩, ⟨0,1,true,(195427/500000)⟩, ⟨0,5,true,(63483/100000)⟩, ⟨1,3,true,(85627/200000)⟩, ⟨2,2,true,(226559/500000)⟩, ⟨3,3,true,(269931/500000)⟩, ⟨3,11,false,(230069/500000)⟩, ⟨4,13,true,(121103/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(36517/100000)), ((195427/500000),(31657/55000)), ((592967/1000000),(864233/1000000)), ((269931/500000),(220/251)), ((23343/55000),(220/251)), ((63483/100000),(220/251)), ((31/251),(220/251)), ((31/251),(843603/1000000)), ((31/251),(220/251)), ((31/251),(220/251)), ((788001/1000000),1), ((191499/1000000),(230069/500000)), ((31/251),(31657/55000)), ((79239/100000),1)]
def cutGroup1 : List Cut := [⟨5,2,true,(592967/1000000)⟩, ⟨5,11,true,(191499/1000000)⟩, ⟨6,10,true,(84821/125000)⟩, ⟨7,2,false,(864233/1000000)⟩, ⟨7,10,true,(788001/1000000)⟩, ⟨8,13,true,(42073/62500)⟩, ⟨9,13,true,(79239/100000)⟩, ⟨10,7,false,(843603/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(36517/100000)), ((195427/500000),(31657/55000)), ((592967/1000000),(864233/1000000)), ((269931/500000),(220/251)), ((23343/55000),(220/251)), ((63483/100000),(220/251)), ((71919/500000),(50859/100000)), ((19883/100000),(568757/1000000)), ((429333/1000000),(220/251)), ((76809/200000),(220/251)), ((788001/1000000),1), ((191499/1000000),(230069/500000)), ((31/251),(31657/55000)), ((79239/100000),1)]
def cutGroup2 : List Cut := [⟨11,7,true,(19883/100000)⟩, ⟨12,6,false,(66371/100000)⟩, ⟨13,6,true,(71919/500000)⟩, ⟨14,6,false,(50859/100000)⟩, ⟨14,7,false,(568757/1000000)⟩, ⟨15,9,true,(299231/1000000)⟩, ⟨16,8,true,(429333/1000000)⟩, ⟨17,9,true,(76809/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(36517/100000)), ((195427/500000),(31657/55000)), ((592967/1000000),(864233/1000000)), ((269931/500000),(220/251)), ((23343/55000),(220/251)), ((63483/100000),(220/251)), ((71919/500000),(320879/1000000)), ((45257/200000),(495883/1000000)), ((3107/6250),(220/251)), ((126813/250000),(156699/200000)), ((788001/1000000),1), ((191499/1000000),(230069/500000)), ((31/251),(31657/55000)), ((79239/100000),1)]
def cutGroup3 : List Cut := [⟨18,9,false,(156699/200000)⟩, ⟨19,7,false,(21289/40000)⟩, ⟨20,7,true,(45257/200000)⟩, ⟨21,6,false,(320879/1000000)⟩, ⟨21,7,false,(495883/1000000)⟩, ⟨22,9,true,(395261/1000000)⟩, ⟨23,8,true,(3107/6250)⟩, ⟨24,9,true,(126813/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((196459/1000000),(36517/100000)), ((195427/500000),(31657/55000)), ((645529/1000000),(863243/1000000)), ((269931/500000),(21857/25000)), ((23343/55000),(863243/1000000)), ((63483/100000),(21857/25000)), ((71919/500000),(320879/1000000)), ((45257/200000),(495883/1000000)), ((3107/6250),(220/251)), ((126813/250000),(156699/200000)), ((788001/1000000),1), ((196459/1000000),(230069/500000)), ((31/251),(31657/55000)), ((79239/100000),1)]
def cutGroup4 : List Cut := [⟨25,4,false,(864233/1000000)⟩, ⟨26,0,true,(196459/1000000)⟩, ⟨26,2,true,(645529/1000000)⟩, ⟨27,11,true,(196459/1000000)⟩, ⟨28,2,false,(863243/1000000)⟩, ⟨29,4,false,(863243/1000000)⟩, ⟨30,3,false,(21857/25000)⟩, ⟨31,5,false,(21857/25000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨32,12,true,(34301/250000)⟩, ⟨33,4,true,(237427/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state38, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor34.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor34 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds true (Bracket.eval W (2,1,6))) : False := by
  have hs := signs_hold p hc hEHQ hACP hAEP hAPR hBHP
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
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  exact coordinate_false p hs hstate38

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmp
