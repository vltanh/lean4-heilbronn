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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (2,6,8) false, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: tb8
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (0,4,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb16 := (Bracket.fact (2,5,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (2,5,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (2,7,9) true) :: (Bracket.fact (0,7,8) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyTrace_sound (steps := [(⟨0,2,4,7,8⟩, Bracket.fact (0,7,8) false), (⟨2,0,5,7,9⟩, Bracket.fact (2,7,9) true)]) ht17 (by decide +kernel)
  exact ht19

def seeds : List Endpoint := [⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((27134527/55220000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (1,[156, 24]), (-1,[126, 45]), (-1,[256, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C12

namespace C13
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [40, 37, 39, 38, 2], ⟨234, true, (107811/1000000)⟩⟩, ⟨.polynomial 1, [41, 30, 40, 31, 7], ⟨138, true, (99119/1000000)⟩⟩, ⟨.polynomial 2, [38, 49, 35, 51, 37, 50, 17], ⟨156, true, (112813/1000000)⟩⟩, ⟨.polynomial 3, [33, 45, 25, 53, 30, 48, 10], ⟨346, true, (15167/125000)⟩⟩, ⟨.polynomial 4, [52, 38, 25, 60, 50, 40, 9], ⟨17, true, (112813/1000000)⟩⟩, ⟨.polynomial 5, [52, 3, 47, 35, 50, 32, 16], ⟨468, true, (56543/500000)⟩⟩, ⟨.polynomial 6, [62, 27, 40, 54, 59, 32, 10], ⟨57, true, (98519/1000000)⟩⟩, ⟨.polynomial 7, [6, 4, 37, 42, 47, 32, 11], ⟨356, true, (73859/500000)⟩⟩]
def state0 : List Endpoint := [⟨356, true, (73859/500000)⟩, ⟨57, true, (98519/1000000)⟩, ⟨468, true, (56543/500000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨346, true, (15167/125000)⟩, ⟨156, true, (112813/1000000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨234, true, (107811/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 55, 4], ⟨34, true, (38417/125000)⟩⟩, ⟨.polynomial 9, [55, 2, 33], ⟨45, true, (284519/1000000)⟩⟩, ⟨.polynomial 10, [56, 5, 31], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 11, [58, 53, 5], ⟨48, true, (149543/500000)⟩⟩, ⟨.polynomial 12, [0, 27], ⟨248, true, (24339/250000)⟩⟩, ⟨.polynomial 13, [2, 23], ⟨15, true, (97267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [28, 49, 58, 68, 5, 13, 45], ⟨346, true, (68409/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [28, 0, 62, 66, 1, 43, 41], ⟨156, true, (136423/1000000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (136423/1000000)⟩, ⟨346, true, (68409/500000)⟩, ⟨15, true, (97267/1000000)⟩, ⟨248, true, (24339/250000)⟩, ⟨48, true, (149543/500000)⟩, ⟨14, true, (298813/1000000)⟩, ⟨45, true, (284519/1000000)⟩, ⟨34, true, (38417/125000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [28, 8, 60, 67, 4, 45, 39], ⟨468, true, (31933/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [25, 0, 59, 64, 27, 18], ⟨456, false, (2321/4000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [26, 1, 60, 65, 27, 18], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [26, 35, 61, 62, 76, 59, 58], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [23, 4, 53, 55, 19, 51, 50], ⟨346, true, (14463/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 38, 40, 45, 10, 7, 64], ⟨17, true, (12667/100000)⟩⟩, ⟨.polynomial 14, [68, 0, 43], ⟨14, true, (31267/100000)⟩⟩, ⟨.polynomial 15, [70, 65, 6], ⟨48, true, (78433/250000)⟩⟩]
def state2 : List Endpoint := [⟨48, true, (78433/250000)⟩, ⟨14, true, (31267/100000)⟩, ⟨17, true, (12667/100000)⟩, ⟨346, true, (14463/100000)⟩, ⟨236, true, (28993/250000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨468, true, (31933/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 16, [4, 57, 51], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 17, [60, 58, 9], ⟨125, true, (322423/1000000)⟩⟩, ⟨.polynomial 0, [1, 13, 65, 64, 28], ⟨234, true, (111923/1000000)⟩⟩, ⟨.polynomial 18, [49, 61, 46, 1, 48, 62, 32], ⟨167, true, (23399/250000)⟩⟩, ⟨.polynomial 19, [18, 61, 53, 83, 75, 2, 32], ⟨56, true, (47001/500000)⟩⟩, ⟨.polynomial 6, [85, 50, 63, 6, 82, 55, 33], ⟨57, true, (25523/250000)⟩⟩, ⟨.polynomial 7, [3, 14, 60, 65, 5, 55, 34], ⟨356, true, (79287/500000)⟩⟩, ⟨.polynomial 20, [85, 2, 66], ⟨25, true, (140001/500000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (140001/500000)⟩, ⟨356, true, (79287/500000)⟩, ⟨57, true, (25523/250000)⟩, ⟨56, true, (47001/500000)⟩, ⟨167, true, (23399/250000)⟩, ⟨234, true, (111923/1000000)⟩, ⟨125, true, (322423/1000000)⟩, ⟨123, true, (75493/250000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨25, true, (140001/500000)⟩, ⟨356, true, (79287/500000)⟩, ⟨57, true, (25523/250000)⟩, ⟨56, true, (47001/500000)⟩, ⟨167, true, (23399/250000)⟩, ⟨234, true, (111923/1000000)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (78433/250000)⟩, ⟨14, true, (31267/100000)⟩, ⟨346, true, (14463/100000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 34, 35, 36, 37, 39, 42, 44, 45, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 70, 71, 73, 74, 75, 78, 79, 83, 84, 85, 86, 87, 89] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 9, [45, 2, 28], ⟨45, true, (72023/250000)⟩⟩, ⟨.polynomial 21, [27, 25, 5], ⟨146, true, (69899/250000)⟩⟩, ⟨.polynomial 12, [9, 22], ⟨248, true, (102123/1000000)⟩⟩, ⟨.polynomial 13, [11, 20], ⟨15, true, (50889/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [23, 13, 50, 51, 0, 36, 34], ⟨156, true, (69967/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [23, 6, 8, 52, 12, 38, 32], ⟨468, true, (66467/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [22, 27, 49, 50, 58, 12, 47], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [20, 2, 44, 46, 12, 42, 41], ⟨346, true, (147831/1000000)⟩⟩]
def state4 : List Endpoint := [⟨346, true, (147831/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨468, true, (66467/500000)⟩, ⟨156, true, (69967/500000)⟩, ⟨15, true, (50889/500000)⟩, ⟨248, true, (102123/1000000)⟩, ⟨146, true, (69899/250000)⟩, ⟨45, true, (72023/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [19, 30, 32, 36, 16, 4, 52], ⟨17, true, (64807/500000)⟩⟩, ⟨.polynomial 14, [54, 0, 35], ⟨14, true, (157807/500000)⟩⟩, ⟨.polynomial 15, [56, 53, 4], ⟨48, true, (159467/500000)⟩⟩, ⟨.polynomial 16, [4, 48, 42], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 17, [51, 49, 7], ⟨125, true, (162967/500000)⟩⟩, ⟨.polynomial 0, [1, 10, 54, 53, 25], ⟨234, true, (113983/1000000)⟩⟩, ⟨.polynomial 18, [12, 52, 38, 1, 40, 53, 29], ⟨167, true, (94149/1000000)⟩⟩, ⟨.polynomial 19, [14, 52, 44, 66, 61, 2, 29], ⟨56, true, (47377/500000)⟩⟩]
def state5 : List Endpoint := [⟨56, true, (47377/500000)⟩, ⟨167, true, (94149/1000000)⟩, ⟨234, true, (113983/1000000)⟩, ⟨125, true, (162967/500000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (159467/500000)⟩, ⟨14, true, (157807/500000)⟩, ⟨17, true, (64807/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 6, [16, 42, 54, 6, 65, 46, 30], ⟨57, true, (102511/1000000)⟩⟩, ⟨.polynomial 7, [3, 12, 51, 56, 5, 46, 31], ⟨356, true, (32051/200000)⟩⟩, ⟨.polynomial 20, [68, 2, 57], ⟨25, true, (140377/500000)⟩⟩, ⟨.polynomial 9, [64, 2, 47], ⟨45, true, (288511/1000000)⟩⟩, ⟨.polynomial 21, [46, 44, 5], ⟨146, true, (280149/1000000)⟩⟩, ⟨.polynomial 12, [10, 41], ⟨248, true, (103817/1000000)⟩⟩, ⟨.polynomial 13, [12, 39], ⟨15, true, (6421/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [42, 15, 69, 70, 0, 55, 53], ⟨156, true, (3517/25000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (3517/25000)⟩, ⟨15, true, (6421/62500)⟩, ⟨248, true, (103817/1000000)⟩, ⟨146, true, (280149/1000000)⟩, ⟨45, true, (288511/1000000)⟩, ⟨25, true, (140377/500000)⟩, ⟨356, true, (32051/200000)⟩, ⟨57, true, (102511/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [42, 6, 8, 71, 13, 57, 51], ⟨468, true, (33577/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [41, 46, 68, 69, 77, 13, 66], ⟨236, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [39, 2, 63, 65, 12, 61, 60], ⟨346, true, (29887/200000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [38, 49, 51, 55, 17, 4, 71], ⟨17, true, (407/3125)⟩⟩, ⟨.polynomial 14, [73, 0, 54], ⟨14, true, (3953/12500)⟩⟩, ⟨.polynomial 15, [75, 72, 4], ⟨48, true, (80077/250000)⟩⟩, ⟨.polynomial 16, [4, 67, 61], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 17, [70, 68, 7], ⟨125, true, (8167/25000)⟩⟩]
def state7 : List Endpoint := [⟨125, true, (8167/25000)⟩, ⟨123, true, (7629/25000)⟩, ⟨48, true, (80077/250000)⟩, ⟨14, true, (3953/12500)⟩, ⟨17, true, (407/3125)⟩, ⟨346, true, (29887/200000)⟩, ⟨236, true, (2979/25000)⟩, ⟨468, true, (33577/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨125, true, (8167/25000)⟩, ⟨123, true, (7629/25000)⟩, ⟨48, true, (80077/250000)⟩, ⟨14, true, (3953/12500)⟩, ⟨346, true, (29887/200000)⟩, ⟨156, true, (3517/25000)⟩, ⟨248, true, (103817/1000000)⟩, ⟨146, true, (280149/1000000)⟩, ⟨45, true, (288511/1000000)⟩, ⟨25, true, (140377/500000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 5, 8, 10, 11, 12, 13, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 0, [1, 6, 41, 40, 12], ⟨234, true, (57321/500000)⟩⟩, ⟨.polynomial 18, [8, 39, 25, 1, 27, 40, 16], ⟨167, true, (23581/250000)⟩⟩, ⟨.polynomial 19, [10, 39, 31, 53, 48, 2, 16], ⟨56, true, (94877/1000000)⟩⟩, ⟨.polynomial 6, [12, 29, 41, 6, 52, 33, 17], ⟨57, true, (102657/1000000)⟩⟩, ⟨.polynomial 7, [3, 9, 38, 43, 5, 33, 18], ⟨356, true, (160569/1000000)⟩⟩, ⟨.polynomial 20, [55, 2, 44], ⟨25, true, (280877/1000000)⟩⟩, ⟨.polynomial 9, [51, 2, 34], ⟨45, true, (288657/1000000)⟩⟩, ⟨.polynomial 21, [33, 31, 5], ⟨146, true, (70081/250000)⟩⟩]
def state8 : List Endpoint := [⟨146, true, (70081/250000)⟩, ⟨45, true, (288657/1000000)⟩, ⟨25, true, (280877/1000000)⟩, ⟨356, true, (160569/1000000)⟩, ⟨57, true, (102657/1000000)⟩, ⟨56, true, (94877/1000000)⟩, ⟨167, true, (23581/250000)⟩, ⟨234, true, (57321/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 12, [10, 28], ⟨248, true, (13033/125000)⟩⟩, ⟨.polynomial 13, [12, 26], ⟨15, true, (5147/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [29, 14, 56, 57, 0, 42, 40], ⟨156, true, (140839/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [29, 6, 8, 58, 13, 44, 38], ⟨468, true, (134641/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [28, 33, 55, 56, 64, 13, 53], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [26, 2, 50, 52, 12, 48, 47], ⟨346, true, (37487/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [25, 36, 38, 42, 17, 4, 58], ⟨17, true, (130373/1000000)⟩⟩, ⟨.polynomial 14, [60, 0, 41], ⟨14, true, (316373/1000000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (316373/1000000)⟩, ⟨17, true, (130373/1000000)⟩, ⟨346, true, (37487/250000)⟩, ⟨236, true, (119203/1000000)⟩, ⟨468, true, (134641/1000000)⟩, ⟨156, true, (140839/1000000)⟩, ⟨15, true, (5147/50000)⟩, ⟨248, true, (13033/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 15, [62, 59, 4], ⟨48, true, (320641/1000000)⟩⟩, ⟨.polynomial 16, [4, 54, 48], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 17, [57, 55, 7], ⟨125, true, (326839/1000000)⟩⟩, ⟨.polynomial 0, [1, 10, 60, 59, 31], ⟨234, true, (11481/100000)⟩⟩, ⟨.polynomial 18, [12, 58, 44, 1, 46, 59, 35], ⟨167, true, (94369/1000000)⟩⟩, ⟨.polynomial 19, [14, 58, 50, 72, 67, 2, 35], ⟨56, true, (9491/100000)⟩⟩, ⟨.polynomial 6, [16, 48, 60, 6, 71, 52, 36], ⟨57, true, (25671/250000)⟩⟩, ⟨.polynomial 7, [3, 12, 57, 62, 5, 52, 37], ⟨356, true, (160631/1000000)⟩⟩]
def state10 : List Endpoint := [⟨356, true, (160631/1000000)⟩, ⟨57, true, (25671/250000)⟩, ⟨56, true, (9491/100000)⟩, ⟨167, true, (94369/1000000)⟩, ⟨234, true, (11481/100000)⟩, ⟨125, true, (326839/1000000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨48, true, (320641/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [74, 2, 63], ⟨25, true, (28091/100000)⟩⟩, ⟨.polynomial 9, [70, 2, 53], ⟨45, true, (72171/250000)⟩⟩, ⟨.polynomial 21, [52, 50, 5], ⟨146, true, (280369/1000000)⟩⟩, ⟨.polynomial 12, [10, 47], ⟨248, true, (26093/250000)⟩⟩, ⟨.polynomial 13, [12, 45], ⟨15, true, (102983/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [48, 15, 75, 76, 0, 61, 59], ⟨156, true, (17609/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 6, 8, 77, 13, 63, 57], ⟨468, true, (67359/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [47, 52, 74, 75, 83, 13, 72], ⟨236, true, (14901/125000)⟩⟩]
def state11 : List Endpoint := [⟨236, true, (14901/125000)⟩, ⟨468, true, (67359/500000)⟩, ⟨156, true, (17609/125000)⟩, ⟨15, true, (102983/1000000)⟩, ⟨248, true, (26093/250000)⟩, ⟨146, true, (280369/1000000)⟩, ⟨45, true, (72171/250000)⟩, ⟨25, true, (28091/100000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨236, true, (14901/125000)⟩, ⟨468, true, (67359/500000)⟩, ⟨156, true, (17609/125000)⟩, ⟨15, true, (102983/1000000)⟩, ⟨248, true, (26093/250000)⟩, ⟨146, true, (280369/1000000)⟩, ⟨45, true, (72171/250000)⟩, ⟨25, true, (28091/100000)⟩, ⟨234, true, (11481/100000)⟩, ⟨14, true, (316373/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 12, 16, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [13, 2, 37, 39, 8, 35, 34], ⟨346, true, (75039/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [12, 23, 25, 29, 10, 4, 45], ⟨17, true, (130401/1000000)⟩⟩, ⟨.polynomial 14, [47, 0, 28], ⟨14, true, (316401/1000000)⟩⟩, ⟨.polynomial 15, [49, 46, 4], ⟨48, true, (160359/500000)⟩⟩, ⟨.polynomial 16, [4, 41, 35], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 17, [44, 42, 7], ⟨125, true, (40859/125000)⟩⟩, ⟨.polynomial 0, [1, 10, 47, 46, 18], ⟨234, true, (2297/20000)⟩⟩, ⟨.polynomial 18, [12, 45, 31, 1, 33, 46, 22], ⟨167, true, (4719/50000)⟩⟩]
def state12 : List Endpoint := [⟨167, true, (4719/50000)⟩, ⟨234, true, (2297/20000)⟩, ⟨125, true, (40859/125000)⟩, ⟨123, true, (38151/125000)⟩, ⟨48, true, (160359/500000)⟩, ⟨14, true, (316401/1000000)⟩, ⟨17, true, (130401/1000000)⟩, ⟨346, true, (75039/500000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [14, 45, 37, 59, 54, 2, 22], ⟨56, true, (23729/250000)⟩⟩, ⟨.polynomial 6, [16, 35, 47, 6, 58, 39, 23], ⟨57, true, (102691/1000000)⟩⟩, ⟨.polynomial 7, [3, 12, 44, 49, 5, 39, 24], ⟨356, true, (160643/1000000)⟩⟩, ⟨.polynomial 20, [61, 2, 50], ⟨25, true, (70229/250000)⟩⟩, ⟨.polynomial 9, [57, 2, 40], ⟨45, true, (288691/1000000)⟩⟩, ⟨.polynomial 21, [39, 37, 5], ⟨146, true, (14019/50000)⟩⟩, ⟨.polynomial 12, [10, 34], ⟨248, true, (104397/1000000)⟩⟩, ⟨.polynomial 13, [12, 32], ⟨15, true, (6437/62500)⟩⟩]
def state13 : List Endpoint := [⟨15, true, (6437/62500)⟩, ⟨248, true, (104397/1000000)⟩, ⟨146, true, (14019/50000)⟩, ⟨45, true, (288691/1000000)⟩, ⟨25, true, (70229/250000)⟩, ⟨356, true, (160643/1000000)⟩, ⟨57, true, (102691/1000000)⟩, ⟨56, true, (23729/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [35, 15, 62, 63, 0, 48, 46], ⟨156, true, (140879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [35, 6, 8, 64, 13, 50, 44], ⟨468, true, (26947/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [34, 39, 61, 62, 70, 13, 59], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [32, 2, 56, 58, 12, 54, 53], ⟨346, true, (15011/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [31, 42, 44, 48, 17, 4, 64], ⟨17, true, (130407/1000000)⟩⟩, ⟨.polynomial 14, [66, 0, 47], ⟨14, true, (316407/1000000)⟩⟩, ⟨.polynomial 15, [68, 65, 4], ⟨48, true, (64147/200000)⟩⟩, ⟨.polynomial 16, [4, 60, 54], ⟨123, true, (305209/1000000)⟩⟩]
def state14 : List Endpoint := [⟨123, true, (305209/1000000)⟩, ⟨48, true, (64147/200000)⟩, ⟨14, true, (316407/1000000)⟩, ⟨17, true, (130407/1000000)⟩, ⟨346, true, (15011/100000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨468, true, (26947/200000)⟩, ⟨156, true, (140879/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 17, [63, 61, 7], ⟨125, true, (326879/1000000)⟩⟩, ⟨.polynomial 0, [1, 10, 66, 65, 37], ⟨234, true, (114859/1000000)⟩⟩, ⟨.polynomial 18, [12, 64, 50, 1, 52, 65, 41], ⟨167, true, (47191/500000)⟩⟩, ⟨.polynomial 19, [14, 64, 56, 78, 73, 2, 41], ⟨56, true, (94917/1000000)⟩⟩, ⟨.polynomial 6, [16, 54, 66, 6, 77, 58, 42], ⟨57, true, (25673/250000)⟩⟩, ⟨.polynomial 7, [3, 12, 63, 68, 5, 58, 43], ⟨356, true, (80323/500000)⟩⟩, ⟨.polynomial 9, [75, 1, 58], ⟨45, true, (72173/250000)⟩⟩, ⟨.polynomial 21, [57, 55, 4], ⟨146, true, (140191/500000)⟩⟩]
def state15 : List Endpoint := [⟨146, true, (140191/500000)⟩, ⟨45, true, (72173/250000)⟩, ⟨356, true, (80323/500000)⟩, ⟨57, true, (25673/250000)⟩, ⟨56, true, (94917/1000000)⟩, ⟨167, true, (47191/500000)⟩, ⟨234, true, (114859/1000000)⟩, ⟨125, true, (326879/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨146, true, (140191/500000)⟩, ⟨45, true, (72173/250000)⟩, ⟨356, true, (80323/500000)⟩, ⟨56, true, (94917/1000000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨48, true, (64147/200000)⟩, ⟨14, true, (316407/1000000)⟩, ⟨346, true, (15011/100000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨456, false, (2321/4000)⟩, ⟨128, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨24, false, (69/100)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 4, 8, 9, 10, 12, 13, 42, 43, 44, 46, 47, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [6, 14], ⟨15, true, (51497/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [17, 8, 41, 42, 0, 29, 27], ⟨156, true, (140881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [17, 4, 5, 43, 7, 31, 25], ⟨468, true, (134739/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [13, 21, 23, 27, 9, 2, 41], ⟨17, true, (16301/125000)⟩⟩, ⟨.polynomial 15, [44, 41, 1], ⟨48, true, (320739/1000000)⟩⟩, ⟨.polynomial 17, [38, 36, 3], ⟨125, true, (326881/1000000)⟩⟩, ⟨.polynomial 18, [6, 38, 26, 0, 28, 39, 19], ⟨167, true, (94383/1000000)⟩⟩, ⟨.polynomial 19, [8, 38, 32, 50, 47, 1, 19], ⟨56, true, (47459/500000)⟩⟩]
def state16 : List Endpoint := [⟨56, true, (47459/500000)⟩, ⟨167, true, (94383/1000000)⟩, ⟨125, true, (326881/1000000)⟩, ⟨48, true, (320739/1000000)⟩, ⟨17, true, (16301/125000)⟩, ⟨468, true, (134739/1000000)⟩, ⟨156, true, (140881/1000000)⟩, ⟨15, true, (51497/500000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 22, [39, 38, 1], ⟨127, true, (280383/1000000)⟩⟩, ⟨.polynomial 21, [31, 29, 2], ⟨146, true, (280383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [25, 12, 2, 51, 5, 39, 33], ⟨468, true, (6737/50000)⟩⟩, ⟨.polynomial 15, [51, 48, 0], ⟨48, true, (16037/50000)⟩⟩, ⟨.polynomial 12, [0, 29], ⟨248, true, (20881/200000)⟩⟩, ⟨.polynomial 0, [17, 0, 48, 47, 24], ⟨234, true, (57431/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [23, 7, 34, 36, 0, 18, 22], ⟨237, true, (17787/125000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (17787/125000)⟩, ⟨234, true, (57431/500000)⟩, ⟨248, true, (20881/200000)⟩, ⟨48, true, (16037/50000)⟩, ⟨468, true, (6737/50000)⟩, ⟨146, true, (280383/1000000)⟩, ⟨127, true, (280383/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-16037/50000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-305209/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-119209/1000000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-17787/125000),[])]
def factor10 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-16301/125000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-280383/1000000),[])]
def factor14 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-280383/1000000),[])]
def factor15 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-279/1000),[])]
def factor18 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
namespace CoordinateRelation20
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation20
def factor20 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor22 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (16037/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((16037/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨236, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (17787/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((17787/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (16301/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((16301/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (280383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((280383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (280383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((280383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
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
  · have he := hb (⟨78, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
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
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(111151/200000)), ((31/251),(31657/55000)), ((702049/1000000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((3917/8000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((81533/125000),1), ((31/251),(111151/200000)), ((31/251),(31657/55000)), ((545093/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(558181/1000000)⟩, ⟨0,5,true,(441819/1000000)⟩, ⟨1,11,false,(111151/200000)⟩, ⟨2,1,false,(528279/1000000)⟩, ⟨2,2,true,(471721/1000000)⟩, ⟨3,5,true,(3917/8000)⟩, ⟨4,10,true,(81533/125000)⟩, ⟨5,13,true,(545093/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((3917/8000),(220/251)), ((31/251),(153019/250000)), ((43301/200000),(161721/250000)), ((173187/1000000),(220/251)), ((7559/40000),(156699/200000)), ((81533/125000),1), ((31/251),(111151/200000)), ((31/251),(31657/55000)), ((333823/500000),1)]
def cutGroup1 : List Cut := [⟨6,13,true,(333823/500000)⟩, ⟨7,7,true,(79157/500000)⟩, ⟨8,6,false,(153019/250000)⟩, ⟨8,7,false,(161721/250000)⟩, ⟨9,9,true,(7559/40000)⟩, ⟨10,8,true,(173187/1000000)⟩, ⟨11,9,false,(156699/200000)⟩, ⟨12,7,true,(43301/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((471721/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((3917/8000),(220/251)), ((31/251),(153019/250000)), ((43301/200000),(580439/1000000)), ((163281/500000),(220/251)), ((419561/1000000),(156699/200000)), ((81533/125000),1), ((31/251),(111151/200000)), ((31/251),(31657/55000)), ((333823/500000),1)]
def cutGroup2 : List Cut := [⟨13,7,false,(37257/62500)⟩, ⟨14,8,true,(127789/500000)⟩, ⟨15,9,true,(73353/250000)⟩, ⟨16,8,true,(304797/1000000)⟩, ⟨17,9,true,(401817/1000000)⟩, ⟨18,8,true,(163281/500000)⟩, ⟨19,7,false,(580439/1000000)⟩, ⟨19,9,true,(419561/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def cutGroup3 : List Cut := [⟨20,2,true,(529671/1000000)⟩, ⟨20,5,true,(529671/1000000)⟩, ⟨21,8,true,(17231/50000)⟩, ⟨4,10,true,(702049/1000000)⟩, ⟨6,13,true,(702049/1000000)⟩, ⟨8,6,false,(110777/200000)⟩, ⟨22,6,true,(62473/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state17, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hkept12 := retain_endpoints hstate11 retainChecked12
  have hstate12 := replayWithCorners_sound hs hx hr hkept12 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  exact coordinate_bounds p hs hstate17


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,8) true, Bracket.fact (1,6,4) true, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-889302219561/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-15227981645269/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (2,1,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((938375245859/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (3,5,6) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((37270298598397/1380500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,6,9) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8300038895529/2761000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (5,6,8) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  let tb13 := (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (2,6,8) false) :: tb5
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨3, .hull 6, .central true, .central false, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩]) ht5 (by rfl)
  let tb14 := (Bracket.fact (7,9,4) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht13 (by rfl)
  have hf14 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb15 := (Bracket.fact (0,4,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb16 := (Bracket.fact (2,5,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb17 := (Bracket.fact (2,5,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (2,7,9) true) :: (Bracket.fact (0,7,8) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyTrace_sound (steps := [(⟨0,2,4,7,8⟩, Bracket.fact (0,7,8) false), (⟨2,0,5,7,9⟩, Bracket.fact (2,7,9) true)]) ht17 (by decide +kernel)
  exact ht19

def seeds : List Endpoint := [⟨458, false, (1298235891/2761000000)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (10544865931/12600200000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨234, false, (41580/63001)⟩, ⟨18, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (3905302593403/13805000000000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1298235891/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (141208199/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((141208199/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (10544865931/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((10544865931/12600200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (52510538899/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((52510538899/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,7) true (1723689/2510000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((1723689/2510000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (3905302593403/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-3905302593403/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 4 2 5 1 6
def clause : Clause := [[(-1,[125, 46]), (1,[156, 24]), (-1,[126, 45]), (-1,[256, 14])]]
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
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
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
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C14

namespace C15
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C15

namespace C16
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 1 0 4 5 6
def clause : Clause := [[(-1,[45, 126]), (-1,[456, 12]), (1,[56, 124]), (-1,[46, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [46, 42, 45, 43, 2], ⟨234, true, (54063/500000)⟩⟩, ⟨.polynomial 1, [45, 39, 44, 41, 4], ⟨246, true, (54283/500000)⟩⟩, ⟨.polynomial 2, [48, 36, 47, 37, 9], ⟨138, true, (100951/1000000)⟩⟩, ⟨.polynomial 3, [63, 26, 52, 46, 13], ⟨129, true, (243/2500)⟩⟩, ⟨.polynomial 4, [45, 58, 42, 60, 44, 59, 20], ⟨156, true, (113337/1000000)⟩⟩, ⟨.polynomial 5, [60, 44, 29, 66, 58, 46, 11], ⟨17, true, (113337/1000000)⟩⟩, ⟨.polynomial 6, [60, 3, 53, 41, 58, 38, 19], ⟨468, true, (14397/125000)⟩⟩, ⟨.polynomial 7, [68, 31, 46, 62, 65, 37, 12], ⟨57, true, (98519/1000000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (98519/1000000)⟩, ⟨468, true, (14397/125000)⟩, ⟨17, true, (113337/1000000)⟩, ⟨156, true, (113337/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨138, true, (100951/1000000)⟩, ⟨246, true, (54283/500000)⟩, ⟨234, true, (54063/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [7, 3, 43, 48, 54, 37, 13], ⟨356, true, (74601/500000)⟩⟩, ⟨.polynomial 9, [52, 28, 32, 48, 5, 37, 13], ⟨157, true, (93817/1000000)⟩⟩, ⟨.polynomial 10, [69, 64, 8], ⟨24, true, (147283/500000)⟩⟩, ⟨.polynomial 11, [64, 3, 39], ⟨45, true, (284519/1000000)⟩⟩, ⟨.polynomial 12, [65, 6, 36], ⟨14, true, (299337/1000000)⟩⟩, ⟨.polynomial 13, [67, 60, 6], ⟨48, true, (37647/125000)⟩⟩, ⟨.polynomial 14, [0, 30], ⟨248, true, (24509/250000)⟩⟩, ⟨.polynomial 15, [2, 26], ⟨15, true, (48719/500000)⟩⟩]
def state1 : List Endpoint := [⟨15, true, (48719/500000)⟩, ⟨248, true, (24509/250000)⟩, ⟨48, true, (37647/125000)⟩, ⟨14, true, (299337/1000000)⟩, ⟨45, true, (284519/1000000)⟩, ⟨24, true, (147283/500000)⟩, ⟨157, true, (93817/1000000)⟩, ⟨356, true, (74601/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [30, 7, 67, 73, 2, 50, 43], ⟨468, true, (32109/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [29, 48, 65, 74, 1, 50, 7], ⟨156, true, (140839/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [28, 42, 12, 71, 7, 61], ⟨247, true, (24419/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [29, 43, 13, 72, 79, 24], ⟨127, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [29, 3, 67, 74, 31, 20], ⟨456, false, (288817/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [29, 38, 68, 71, 83, 67, 66], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [25, 4, 60, 62, 21, 58, 57], ⟨346, true, (18323/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [3, 41, 60, 61, 66, 4], ⟨246, true, (58517/500000)⟩⟩]
def state2 : List Endpoint := [⟨246, true, (58517/500000)⟩, ⟨346, true, (18323/125000)⟩, ⟨236, true, (28993/250000)⟩, ⟨456, false, (288817/500000)⟩, ⟨127, false, (1297/2000)⟩, ⟨247, true, (24419/200000)⟩, ⟨156, true, (140839/1000000)⟩, ⟨468, true, (32109/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 44, 46, 52, 11, 8, 74], ⟨17, true, (25387/200000)⟩⟩, ⟨.polynomial 16, [84, 79, 1], ⟨24, true, (151517/500000)⟩⟩, ⟨.polynomial 17, [79, 1, 50], ⟨14, true, (62587/200000)⟩⟩, ⟨.polynomial 18, [81, 74, 10], ⟨48, true, (78609/250000)⟩⟩, ⟨.polynomial 19, [6, 66, 60], ⟨123, true, (75493/250000)⟩⟩, ⟨.polynomial 20, [10, 68, 57], ⟨245, true, (61619/200000)⟩⟩, ⟨.polynomial 21, [70, 68, 12], ⟨125, true, (326839/1000000)⟩⟩, ⟨.polynomial 0, [2, 16, 76, 74, 33], ⟨234, true, (7031/62500)⟩⟩]
def state3 : List Endpoint := [⟨234, true, (7031/62500)⟩, ⟨125, true, (326839/1000000)⟩, ⟨245, true, (61619/200000)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (78609/250000)⟩, ⟨14, true, (62587/200000)⟩, ⟨24, true, (151517/500000)⟩, ⟨17, true, (25387/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨234, true, (7031/62500)⟩, ⟨125, true, (326839/1000000)⟩, ⟨245, true, (61619/200000)⟩, ⟨123, true, (75493/250000)⟩, ⟨48, true, (78609/250000)⟩, ⟨14, true, (62587/200000)⟩, ⟨24, true, (151517/500000)⟩, ⟨346, true, (18323/125000)⟩, ⟨456, false, (288817/500000)⟩, ⟨156, true, (140839/1000000)⟩, ⟨45, true, (284519/1000000)⟩, ⟨129, true, (243/2500)⟩, ⟨145, false, (141208199/251000000)⟩, ⟨128, false, (10544865931/12600200000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨18, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 9, 11, 14, 20, 28, 33, 34, 35, 36, 37, 38, 40, 42, 43, 44, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 77, 79, 80, 82, 85, 86, 89, 90, 91, 92, 93, 94] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 22, [6, 30, 52, 47, 19], ⟨247, true, (123141/1000000)⟩⟩, ⟨.polynomial 23, [3, 28, 2, 33, 13], ⟨259, true, (328/3125)⟩⟩, ⟨.polynomial 24, [33, 47, 30, 3, 32, 48, 19], ⟨167, true, (94191/1000000)⟩⟩, ⟨.polynomial 25, [13, 47, 38, 60, 56, 4, 19], ⟨56, true, (94471/1000000)⟩⟩, ⟨.polynomial 7, [62, 34, 49, 9, 59, 40, 20], ⟨57, true, (2553/25000)⟩⟩, ⟨.polynomial 8, [5, 14, 46, 51, 8, 40, 21], ⟨356, true, (16061/100000)⟩⟩, ⟨.polynomial 26, [62, 2, 52], ⟨25, true, (280471/1000000)⟩⟩, ⟨.polynomial 11, [59, 2, 41], ⟨45, true, (7203/25000)⟩⟩]
def state4 : List Endpoint := [⟨45, true, (7203/25000)⟩, ⟨25, true, (280471/1000000)⟩, ⟨356, true, (16061/100000)⟩, ⟨57, true, (2553/25000)⟩, ⟨56, true, (94471/1000000)⟩, ⟨167, true, (94191/1000000)⟩, ⟨259, true, (328/3125)⟩, ⟨247, true, (123141/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [52, 51, 5], ⟨127, true, (280191/1000000)⟩⟩, ⟨.polynomial 14, [13, 33], ⟨248, true, (102353/1000000)⟩⟩, ⟨.polynomial 15, [15, 30], ⟨15, true, (12733/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [34, 18, 64, 65, 0, 50, 47], ⟨156, true, (141543/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [34, 6, 8, 66, 16, 52, 45], ⟨468, true, (16697/125000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [31, 38, 62, 64, 72, 16, 61], ⟨236, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [30, 44, 5, 13, 12, 46, 41], ⟨579, true, (94269/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [23, 41, 43, 49, 20, 4, 66], ⟨17, true, (129837/1000000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (129837/1000000)⟩, ⟨579, true, (94269/1000000)⟩, ⟨236, true, (118809/1000000)⟩, ⟨468, true, (16697/125000)⟩, ⟨156, true, (141543/1000000)⟩, ⟨15, true, (12733/125000)⟩, ⟨248, true, (102353/1000000)⟩, ⟨127, true, (280191/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 17, [68, 0, 46], ⟨14, true, (315837/1000000)⟩⟩, ⟨.polynomial 18, [70, 66, 4], ⟨48, true, (39947/125000)⟩⟩, ⟨.polynomial 19, [4, 62, 56], ⟨123, true, (304809/1000000)⟩⟩, ⟨.polynomial 21, [65, 63, 7], ⟨125, true, (327543/1000000)⟩⟩, ⟨.polynomial 0, [1, 10, 68, 67, 33], ⟨234, true, (114401/1000000)⟩⟩, ⟨.polynomial 25, [13, 65, 56, 78, 74, 1, 37], ⟨56, true, (94927/1000000)⟩⟩, ⟨.polynomial 7, [15, 52, 67, 5, 77, 58, 38], ⟨57, true, (12823/125000)⟩⟩, ⟨.polynomial 8, [2, 11, 64, 69, 4, 58, 39], ⟨356, true, (161911/1000000)⟩⟩]
def state6 : List Endpoint := [⟨356, true, (161911/1000000)⟩, ⟨57, true, (12823/125000)⟩, ⟨56, true, (94927/1000000)⟩, ⟨234, true, (114401/1000000)⟩, ⟨125, true, (327543/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (39947/125000)⟩, ⟨14, true, (315837/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨356, true, (161911/1000000)⟩, ⟨57, true, (12823/125000)⟩, ⟨56, true, (94927/1000000)⟩, ⟨234, true, (114401/1000000)⟩, ⟨123, true, (304809/1000000)⟩, ⟨48, true, (39947/125000)⟩, ⟨14, true, (315837/1000000)⟩, ⟨579, true, (94269/1000000)⟩, ⟨456, false, (288817/500000)⟩, ⟨129, true, (243/2500)⟩, ⟨128, false, (10544865931/12600200000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨37, false, (1723689/2510000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 5, 6, 7, 9, 32, 35, 37, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 9, [38, 7, 23, 36, 9, 26, 12], ⟨157, true, (47411/500000)⟩⟩, ⟨.polynomial 26, [48, 3, 38], ⟨25, true, (280927/1000000)⟩⟩, ⟨.polynomial 11, [45, 3, 28], ⟨45, true, (36073/125000)⟩⟩, ⟨.polynomial 14, [8, 22], ⟨248, true, (52013/500000)⟩⟩, ⟨.polynomial 15, [10, 19], ⟨15, true, (102809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [22, 5, 7, 50, 10, 37, 30], ⟨468, true, (67427/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [22, 35, 47, 51, 1, 37, 5], ⟨156, true, (142299/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [21, 27, 47, 49, 56, 11, 46], ⟨236, true, (2979/25000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (2979/25000)⟩, ⟨156, true, (142299/1000000)⟩, ⟨468, true, (67427/500000)⟩, ⟨15, true, (102809/1000000)⟩, ⟨248, true, (52013/500000)⟩, ⟨45, true, (36073/125000)⟩, ⟨25, true, (280927/1000000)⟩, ⟨157, true, (47411/500000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [19, 1, 43, 45, 11, 42, 41], ⟨346, true, (75729/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [17, 30, 31, 35, 15, 4, 51], ⟨17, true, (16307/125000)⟩⟩, ⟨.polynomial 17, [53, 0, 34], ⟨14, true, (39557/125000)⟩⟩, ⟨.polynomial 18, [55, 51, 5], ⟨48, true, (160427/500000)⟩⟩, ⟨.polynomial 19, [4, 47, 42], ⟨123, true, (7629/25000)⟩⟩, ⟨.polynomial 21, [50, 48, 6], ⟨125, true, (328299/1000000)⟩⟩, ⟨.polynomial 0, [1, 10, 53, 52, 24], ⟨234, true, (57527/500000)⟩⟩, ⟨.polynomial 25, [12, 50, 42, 63, 59, 1, 28], ⟨56, true, (95057/1000000)⟩⟩]
def state8 : List Endpoint := [⟨56, true, (95057/1000000)⟩, ⟨234, true, (57527/500000)⟩, ⟨125, true, (328299/1000000)⟩, ⟨123, true, (7629/25000)⟩, ⟨48, true, (160427/500000)⟩, ⟨14, true, (39557/125000)⟩, ⟨17, true, (16307/125000)⟩, ⟨346, true, (75729/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 7, [14, 40, 52, 5, 62, 44, 29], ⟨57, true, (51349/500000)⟩⟩, ⟨.polynomial 8, [2, 10, 50, 54, 4, 44, 30], ⟨356, true, (162227/1000000)⟩⟩, ⟨.polynomial 26, [65, 2, 55], ⟨25, true, (281057/1000000)⟩⟩, ⟨.polynomial 11, [62, 2, 45], ⟨45, true, (144349/500000)⟩⟩, ⟨.polynomial 14, [8, 39], ⟨248, true, (52221/500000)⟩⟩, ⟨.polynomial 15, [10, 36], ⟨15, true, (10301/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [40, 13, 66, 67, 0, 53, 50], ⟨156, true, (28487/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [40, 5, 7, 68, 11, 55, 48], ⟨468, true, (33793/250000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (33793/250000)⟩, ⟨156, true, (28487/200000)⟩, ⟨15, true, (10301/100000)⟩, ⟨248, true, (52221/500000)⟩, ⟨45, true, (144349/500000)⟩, ⟨25, true, (281057/1000000)⟩, ⟨356, true, (162227/1000000)⟩, ⟨57, true, (51349/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [38, 44, 64, 66, 73, 11, 63], ⟨236, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [36, 2, 60, 62, 10, 59, 58], ⟨346, true, (75983/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [34, 47, 48, 52, 15, 4, 68], ⟨17, true, (32647/250000)⟩⟩, ⟨.polynomial 17, [70, 0, 51], ⟨14, true, (79147/250000)⟩⟩, ⟨.polynomial 18, [72, 68, 4], ⟨48, true, (80293/250000)⟩⟩, ⟨.polynomial 19, [4, 64, 59], ⟨123, true, (305203/1000000)⟩⟩, ⟨.polynomial 21, [67, 65, 7], ⟨125, true, (65687/200000)⟩⟩, ⟨.polynomial 0, [1, 10, 70, 69, 41], ⟨234, true, (115211/1000000)⟩⟩]
def state10 : List Endpoint := [⟨234, true, (115211/1000000)⟩, ⟨125, true, (65687/200000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨48, true, (80293/250000)⟩, ⟨14, true, (79147/250000)⟩, ⟨17, true, (32647/250000)⟩, ⟨346, true, (75983/500000)⟩, ⟨236, true, (119203/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨234, true, (115211/1000000)⟩, ⟨125, true, (65687/200000)⟩, ⟨123, true, (305203/1000000)⟩, ⟨48, true, (80293/250000)⟩, ⟨14, true, (79147/250000)⟩, ⟨346, true, (75983/500000)⟩, ⟨156, true, (28487/200000)⟩, ⟨45, true, (144349/500000)⟩, ⟨25, true, (281057/1000000)⟩, ⟨456, false, (288817/500000)⟩, ⟨128, false, (10544865931/12600200000)⟩, ⟨125, false, (52510538899/63001000000)⟩, ⟨124, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨168, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 6, 9, 12, 13, 40, 42, 43, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 25, [7, 31, 24, 43, 39, 1, 12], ⟨56, true, (95083/1000000)⟩⟩, ⟨.polynomial 7, [9, 22, 33, 5, 42, 26, 13], ⟨57, true, (51363/500000)⟩⟩, ⟨.polynomial 8, [2, 8, 31, 35, 4, 26, 14], ⟨356, true, (40571/250000)⟩⟩, ⟨.polynomial 26, [45, 2, 36], ⟨25, true, (281083/1000000)⟩⟩, ⟨.polynomial 11, [42, 2, 27], ⟨45, true, (144363/500000)⟩⟩, ⟨.polynomial 14, [8, 22], ⟨248, true, (20909/200000)⟩⟩, ⟨.polynomial 15, [10, 20], ⟨15, true, (103053/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [23, 12, 46, 47, 0, 34, 32], ⟨156, true, (35617/250000)⟩⟩]
def state11 : List Endpoint := [⟨156, true, (35617/250000)⟩, ⟨15, true, (103053/1000000)⟩, ⟨248, true, (20909/200000)⟩, ⟨45, true, (144363/500000)⟩, ⟨25, true, (281083/1000000)⟩, ⟨356, true, (40571/250000)⟩, ⟨57, true, (51363/500000)⟩, ⟨56, true, (95083/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [23, 5, 7, 48, 11, 36, 30], ⟨468, true, (67623/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [22, 27, 45, 46, 53, 11, 44], ⟨236, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [21, 2, 41, 43, 10, 40, 39], ⟨346, true, (19011/125000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [20, 30, 31, 34, 15, 4, 48], ⟨17, true, (16327/125000)⟩⟩, ⟨.polynomial 17, [50, 0, 33], ⟨14, true, (39577/125000)⟩⟩, ⟨.polynomial 18, [52, 49, 4], ⟨48, true, (160623/500000)⟩⟩, ⟨.polynomial 19, [4, 45, 40], ⟨123, true, (38151/125000)⟩⟩, ⟨.polynomial 21, [48, 46, 7], ⟨125, true, (82117/250000)⟩⟩]
def state12 : List Endpoint := [⟨125, true, (82117/250000)⟩, ⟨123, true, (38151/125000)⟩, ⟨48, true, (160623/500000)⟩, ⟨14, true, (39577/125000)⟩, ⟨17, true, (16327/125000)⟩, ⟨346, true, (19011/125000)⟩, ⟨236, true, (14901/125000)⟩, ⟨468, true, (67623/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 0, [1, 10, 51, 50, 26], ⟨234, true, (115249/1000000)⟩⟩, ⟨.polynomial 25, [12, 48, 41, 60, 56, 1, 29], ⟨56, true, (9509/100000)⟩⟩, ⟨.polynomial 7, [14, 39, 50, 5, 59, 43, 30], ⟨57, true, (25683/250000)⟩⟩, ⟨.polynomial 8, [2, 11, 48, 52, 4, 43, 31], ⟨356, true, (20287/125000)⟩⟩, ⟨.polynomial 11, [58, 1, 43], ⟨45, true, (72183/250000)⟩⟩, ⟨.polynomial 14, [7, 38], ⟨248, true, (104569/1000000)⟩⟩, ⟨.polynomial 15, [9, 36], ⟨15, true, (51531/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [39, 12, 62, 63, 0, 50, 48], ⟨156, true, (5699/40000)⟩⟩]
def state13 : List Endpoint := [⟨156, true, (5699/40000)⟩, ⟨15, true, (51531/500000)⟩, ⟨248, true, (104569/1000000)⟩, ⟨45, true, (72183/250000)⟩, ⟨356, true, (20287/125000)⟩, ⟨57, true, (25683/250000)⟩, ⟨56, true, (9509/100000)⟩, ⟨234, true, (115249/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [39, 4, 6, 64, 10, 52, 46], ⟨468, true, (135263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [38, 43, 61, 62, 69, 10, 60], ⟨236, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [37, 2, 57, 59, 9, 56, 55], ⟨346, true, (152117/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [36, 46, 47, 50, 14, 4, 64], ⟨17, true, (65311/500000)⟩⟩, ⟨.polynomial 17, [66, 0, 49], ⟨14, true, (158311/500000)⟩⟩, ⟨.polynomial 18, [68, 65, 4], ⟨48, true, (321263/1000000)⟩⟩, ⟨.polynomial 19, [4, 61, 56], ⟨123, true, (305209/1000000)⟩⟩, ⟨.polynomial 21, [64, 62, 7], ⟨125, true, (13139/40000)⟩⟩]
def state14 : List Endpoint := [⟨125, true, (13139/40000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨48, true, (321263/1000000)⟩, ⟨14, true, (158311/500000)⟩, ⟨17, true, (65311/500000)⟩, ⟨346, true, (152117/1000000)⟩, ⟨236, true, (119209/1000000)⟩, ⟨468, true, (135263/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨125, true, (13139/40000)⟩, ⟨123, true, (305209/1000000)⟩, ⟨48, true, (321263/1000000)⟩, ⟨14, true, (158311/500000)⟩, ⟨346, true, (152117/1000000)⟩, ⟨156, true, (5699/40000)⟩, ⟨248, true, (104569/1000000)⟩, ⟨45, true, (72183/250000)⟩, ⟨128, false, (10544865931/12600200000)⟩, ⟨124, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨24, false, (69/100)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (31/251)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 5, 8, 10, 11, 42, 44, 46, 47, 48, 49, 54, 56, 57, 59, 60, 61, 63, 65, 66, 67, 68, 71, 72, 75] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 0, [1, 6, 23, 22, 8], ⟨234, true, (57629/500000)⟩⟩, ⟨.polynomial 25, [8, 21, 16, 28, 26, 1, 10], ⟨56, true, (95091/1000000)⟩⟩, ⟨.polynomial 8, [1, 7, 21, 23, 3, 17, 11], ⟨356, true, (162299/1000000)⟩⟩, ⟨.polynomial 14, [5, 16], ⟨248, true, (4183/40000)⟩⟩, ⟨.polynomial 15, [7, 14], ⟨15, true, (12883/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [17, 9, 30, 31, 0, 22, 21], ⟨156, true, (142477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [17, 3, 4, 32, 8, 24, 20], ⟨468, true, (135267/1000000)⟩⟩, ⟨.polynomial 18, [32, 31, 0], ⟨48, true, (321267/1000000)⟩⟩]
def state15 : List Endpoint := [⟨48, true, (321267/1000000)⟩, ⟨468, true, (135267/1000000)⟩, ⟨156, true, (142477/1000000)⟩, ⟨15, true, (12883/125000)⟩, ⟨248, true, (4183/40000)⟩, ⟨356, true, (162299/1000000)⟩, ⟨56, true, (95091/1000000)⟩, ⟨234, true, (57629/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 0, [9, 4, 31, 30, 16], ⟨234, true, (5763/50000)⟩⟩, ⟨.polynomial 8, [0, 3, 28, 30, 10, 24, 18], ⟨356, true, (1623/10000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [21, 0, 8, 36, 2, 28, 24], ⟨468, true, (33817/250000)⟩⟩, ⟨.polynomial 18, [36, 35, 0], ⟨48, true, (80317/250000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (80317/250000)⟩, ⟨468, true, (33817/250000)⟩, ⟨356, true, (1623/10000)⟩, ⟨234, true, (5763/50000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-80317/250000),[])]

def coordinateFactors : List Polynomial := [factor0]
theorem coordinateFactors_hold (_p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (80317/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((80317/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(558181/1000000)), ((31/251),(528279/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((62473/500000),(110777/200000)), ((43301/200000),(580439/1000000)), ((17231/50000),(220/251)), ((419561/1000000),(156699/200000)), ((702049/1000000),1), ((31/251),(555227/1000000)), ((31/251),(31657/55000)), ((702049/1000000),1)]

def cutGroup0 : List Cut := [⟨0,11,false,(555227/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state16, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP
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
  exact coordinate_bounds p hbox hs hstate16


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmmm
