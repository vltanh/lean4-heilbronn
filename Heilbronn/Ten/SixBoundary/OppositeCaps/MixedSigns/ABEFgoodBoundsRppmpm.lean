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

/-! The scalar contradiction of the AB/EF route BoundsRppmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmpm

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

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (8,0,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (1,6,8) true) :: (Bracket.fact (5,6,8) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 2, .hull 5, false, true⟩, ⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩]) ht0 (by rfl)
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
  have hf17 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    have hp : InTriangle (W 6) (W 8) (W 0) (W 2) := ⟨Bracket.read_sound (b := (8,0,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (2,8,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 8) (W 0) (W 2) := by
      intro hq
      have hc := p.two_triangle_cost (i := 3) (j := 0) (k := 1) (by decide) (by decide) (by decide) hp hq
      have hcap := p.abr_small
      rw [← sarea_cycle (V 3) (V 0) (V 1)] at hc
      exact hcap.not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (2,8,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,0,7) false
    exact h
  let tb18 := (Bracket.fact (8,0,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht18
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb18 = some (Bracket.fact (2,7,9) true))
  let tb19 := (Bracket.fact (2,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨128, false, (2908323117/3465055000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨12, false, (5983173/13805000)⟩, ⟨24, false, (69/100)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (2,1,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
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
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (105001787101/607420000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-105001787101/607420000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.supportPent (0,5,4,8,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C10

namespace C11
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C11

namespace C12
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,5,4,8,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [36, 31, 34, 32, 0], ⟨234, true, (107811/1000000)⟩⟩, ⟨.polynomial 1, [34, 28, 33, 30, 2], ⟨246, true, (107811/1000000)⟩⟩, ⟨.polynomial 2, [47, 25, 45, 26, 9], ⟨138, true, (85997/500000)⟩⟩, ⟨.polynomial 3, [53, 20, 44, 35, 7], ⟨247, true, (120173/1000000)⟩⟩, ⟨.polynomial 4, [36, 22, 35, 24, 7], ⟨148, true, (22037/200000)⟩⟩, ⟨.polynomial 5, [37, 42, 0, 52, 36, 45, 5], ⟨46, true, (9941/100000)⟩⟩, ⟨.polynomial 6, [48, 34, 23, 55, 47, 36, 9], ⟨17, true, (112813/1000000)⟩⟩, ⟨.polynomial 7, [54, 1, 5], ⟨24, true, (300221/1000000)⟩⟩]
def state0 : List Endpoint := [⟨24, true, (300221/1000000)⟩, ⟨17, true, (112813/1000000)⟩, ⟨46, true, (9941/100000)⟩, ⟨148, true, (22037/200000)⟩, ⟨247, true, (120173/1000000)⟩, ⟨138, true, (85997/500000)⟩, ⟨246, true, (107811/1000000)⟩, ⟨234, true, (107811/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [49, 1, 25], ⟨14, true, (298813/1000000)⟩⟩, ⟨.polynomial 9, [55, 15], ⟨58, true, (185623/1000000)⟩⟩, ⟨.polynomial 10, [1, 15], ⟨15, true, (97267/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [21, 9, 5, 58, 54, 45, 34], ⟨368, true, (61031/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 4,5, true⟩, [22, 10, 6, 59, 17, 15], ⟨456, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [21, 38, 50, 60, 54, 9, 28], ⟨467, true, (9739/100000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 0,5, true⟩, [20, 2, 51, 58, 60, 4], ⟨56, true, (98567/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [21, 3, 52, 59, 4, 37, 29], ⟨156, true, (162341/1000000)⟩⟩]
def state1 : List Endpoint := [⟨156, true, (162341/1000000)⟩, ⟨56, true, (98567/1000000)⟩, ⟨467, true, (9739/100000)⟩, ⟨456, false, (597/1000)⟩, ⟨368, true, (61031/500000)⟩, ⟨15, true, (97267/1000000)⟩, ⟨58, true, (185623/1000000)⟩, ⟨14, true, (298813/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [20, 33, 9, 57, 26, 25], ⟨27, false, (573089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [21, 34, 10, 58, 9, 49], ⟨247, true, (61397/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [22, 35, 11, 59, 66, 20], ⟨127, false, (1297/2000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [23, 36, 12, 60, 62, 42, 16], ⟨378, true, (3929/31250)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [1, 31, 46, 47, 52, 2], ⟨246, true, (58567/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [8, 33, 7, 40, 12, 10, 61], ⟨17, true, (125757/1000000)⟩⟩, ⟨.polynomial 11, [68, 28], ⟨58, true, (2939/12500)⟩⟩, ⟨.polynomial 12, [70, 17, 2], ⟨24, true, (38693/125000)⟩⟩]
def state2 : List Endpoint := [⟨24, true, (38693/125000)⟩, ⟨58, true, (2939/12500)⟩, ⟨17, true, (125757/1000000)⟩, ⟨246, true, (58567/500000)⟩, ⟨378, true, (3929/31250)⟩, ⟨127, false, (1297/2000)⟩, ⟨247, true, (61397/500000)⟩, ⟨27, false, (573089/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 13, [71, 9, 53], ⟨25, true, (284567/1000000)⟩⟩, ⟨.polynomial 14, [69, 62, 13], ⟨38, true, (154031/500000)⟩⟩, ⟨.polynomial 15, [67, 4, 43], ⟨14, true, (311757/1000000)⟩⟩, ⟨.polynomial 16, [56, 54, 11], ⟨125, true, (348341/1000000)⟩⟩, ⟨.polynomial 17, [45, 14, 39], ⟨146, true, (28339/100000)⟩⟩, ⟨.polynomial 18, [75, 66, 73, 6, 35], ⟨56, true, (21313/200000)⟩⟩, ⟨.polynomial 2, [75, 53, 4, 54, 37], ⟨138, true, (186689/1000000)⟩⟩, ⟨.polynomial 3, [7, 48, 72, 63, 35], ⟨247, true, (24789/200000)⟩⟩]
def state3 : List Endpoint := [⟨247, true, (24789/200000)⟩, ⟨138, true, (186689/1000000)⟩, ⟨56, true, (21313/200000)⟩, ⟨146, true, (28339/100000)⟩, ⟨125, true, (348341/1000000)⟩, ⟨14, true, (311757/1000000)⟩, ⟨38, true, (154031/500000)⟩, ⟨25, true, (284567/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨247, true, (24789/200000)⟩, ⟨138, true, (186689/1000000)⟩, ⟨56, true, (21313/200000)⟩, ⟨146, true, (28339/100000)⟩, ⟨125, true, (348341/1000000)⟩, ⟨14, true, (311757/1000000)⟩, ⟨38, true, (154031/500000)⟩, ⟨25, true, (284567/1000000)⟩, ⟨378, true, (3929/31250)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨467, true, (9739/100000)⟩, ⟨456, false, (597/1000)⟩, ⟨46, true, (9941/100000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨28, false, (31657/55000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 15, 18, 19, 26, 31, 34, 35, 36, 37, 38, 39, 40, 44, 45, 46, 47, 48, 49, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 64, 66, 67, 68, 69, 70, 71, 72, 73, 76, 77, 79, 80, 83] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 6, [5, 36, 27, 7, 46, 4, 16], ⟨17, true, (31831/250000)⟩⟩, ⟨.polynomial 19, [4, 37, 12, 5, 28, 38, 17], ⟨167, true, (99897/1000000)⟩⟩, ⟨.polynomial 20, [51, 4, 39], ⟨25, true, (58513/200000)⟩⟩, ⟨.polynomial 8, [49, 2, 30], ⟨14, true, (78331/250000)⟩⟩, ⟨.polynomial 10, [0, 22], ⟨15, true, (101991/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [15, 39, 48, 54, 11, 44, 13], ⟨368, true, (13321/100000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [27, 39, 48, 55, 52, 6, 31], ⟨467, true, (97999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [26, 1, 49, 54, 2, 37, 31], ⟨156, true, (82769/500000)⟩⟩]
def state4 : List Endpoint := [⟨156, true, (82769/500000)⟩, ⟨467, true, (97999/1000000)⟩, ⟨368, true, (13321/100000)⟩, ⟨15, true, (101991/1000000)⟩, ⟨14, true, (78331/250000)⟩, ⟨25, true, (58513/200000)⟩, ⟨167, true, (99897/1000000)⟩, ⟨17, true, (31831/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [25, 35, 7, 54, 14, 39, 9], ⟨378, true, (131133/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [18, 7, 43, 44, 47, 9], ⟨246, true, (117299/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [22, 32, 3, 38, 6, 5, 55], ⟨17, true, (128797/1000000)⟩⟩, ⟨.polynomial 12, [60, 24, 1], ⟨24, true, (309709/1000000)⟩⟩, ⟨.polynomial 14, [59, 54, 6], ⟨38, true, (31921/100000)⟩⟩, ⟨.polynomial 15, [59, 2, 40], ⟨14, true, (314797/1000000)⟩⟩, ⟨.polynomial 16, [51, 49, 6], ⟨125, true, (175769/500000)⟩⟩, ⟨.polynomial 17, [42, 8, 13], ⟨146, true, (18181/62500)⟩⟩]
def state5 : List Endpoint := [⟨146, true, (18181/62500)⟩, ⟨125, true, (175769/500000)⟩, ⟨14, true, (314797/1000000)⟩, ⟨38, true, (31921/100000)⟩, ⟨24, true, (309709/1000000)⟩, ⟨17, true, (128797/1000000)⟩, ⟨246, true, (117299/1000000)⟩, ⟨378, true, (131133/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 2, [64, 47, 3, 48, 36], ⟨138, true, (96163/500000)⟩⟩, ⟨.polynomial 3, [5, 44, 63, 55, 34], ⟨247, true, (61983/500000)⟩⟩, ⟨.polynomial 6, [4, 54, 45, 15, 64, 3, 34], ⟨17, true, (129243/1000000)⟩⟩, ⟨.polynomial 19, [3, 55, 12, 4, 46, 56, 35], ⟨167, true, (10167/100000)⟩⟩, ⟨.polynomial 8, [66, 1, 47], ⟨14, true, (315243/1000000)⟩⟩, ⟨.polynomial 10, [0, 39], ⟨15, true, (20523/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [32, 56, 65, 71, 9, 61, 13], ⟨368, true, (135897/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [44, 56, 65, 72, 69, 5, 48], ⟨467, true, (98003/1000000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (98003/1000000)⟩, ⟨368, true, (135897/1000000)⟩, ⟨15, true, (20523/200000)⟩, ⟨14, true, (315243/1000000)⟩, ⟨167, true, (10167/100000)⟩, ⟨17, true, (129243/1000000)⟩, ⟨247, true, (61983/500000)⟩, ⟨138, true, (96163/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨467, true, (98003/1000000)⟩, ⟨368, true, (135897/1000000)⟩, ⟨15, true, (20523/200000)⟩, ⟨14, true, (315243/1000000)⟩, ⟨167, true, (10167/100000)⟩, ⟨17, true, (129243/1000000)⟩, ⟨247, true, (61983/500000)⟩, ⟨138, true, (96163/500000)⟩, ⟨38, true, (31921/100000)⟩, ⟨25, true, (58513/200000)⟩, ⟨127, false, (1297/2000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨234, true, (107811/1000000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 4, 5, 6, 7, 11, 21, 33, 34, 38, 39, 40, 41, 42, 43, 44, 47, 48, 50, 51, 53, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [17, 1, 35, 39, 2, 24, 20], ⟨156, true, (165961/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [16, 23, 6, 39, 9, 26, 8], ⟨378, true, (66603/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 2,4, false⟩, [12, 6, 29, 30, 33, 8], ⟨246, true, (58651/500000)⟩⟩, ⟨.polynomial 14, [42, 38, 4], ⟨38, true, (321897/1000000)⟩⟩, ⟨.polynomial 21, [17, 1, 32], ⟨146, false, (666193/1000000)⟩⟩, ⟨.polynomial 16, [35, 33, 4], ⟨125, true, (351961/1000000)⟩⟩, ⟨.polynomial 17, [28, 6, 10], ⟨146, true, (292673/1000000)⟩⟩, ⟨.polynomial 2, [47, 32, 3, 33, 25], ⟨138, true, (38737/200000)⟩⟩]
def state7 : List Endpoint := [⟨138, true, (38737/200000)⟩, ⟨146, true, (292673/1000000)⟩, ⟨125, true, (351961/1000000)⟩, ⟨146, false, (666193/1000000)⟩, ⟨38, true, (321897/1000000)⟩, ⟨246, true, (58651/500000)⟩, ⟨378, true, (66603/500000)⟩, ⟨156, true, (165961/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 6, [11, 37, 30, 17, 46, 2, 22], ⟨17, true, (1617/12500)⟩⟩, ⟨.polynomial 19, [2, 38, 9, 3, 31, 39, 23], ⟨167, true, (25493/250000)⟩⟩, ⟨.polynomial 8, [48, 1, 32], ⟨14, true, (1971/6250)⟩⟩, ⟨.polynomial 22, [33, 11, 1], ⟨146, true, (11719/40000)⟩⟩, ⟨.polynomial 10, [1, 28], ⟨15, true, (102653/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [24, 40, 49, 54, 9, 45, 11], ⟨368, true, (136669/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [31, 0, 49, 53, 1, 38, 34], ⟨156, true, (82993/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [30, 37, 6, 53, 11, 40, 7], ⟨378, true, (26741/200000)⟩⟩]
def state8 : List Endpoint := [⟨378, true, (26741/200000)⟩, ⟨156, true, (82993/500000)⟩, ⟨368, true, (136669/1000000)⟩, ⟨15, true, (102653/1000000)⟩, ⟨146, true, (11719/40000)⟩, ⟨14, true, (1971/6250)⟩, ⟨167, true, (25493/250000)⟩, ⟨17, true, (1617/12500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 14, [55, 51, 2], ⟨38, true, (322669/1000000)⟩⟩, ⟨.polynomial 16, [47, 45, 2], ⟨125, true, (175993/500000)⟩⟩, ⟨.polynomial 2, [58, 43, 1, 44, 36], ⟨138, true, (7763/40000)⟩⟩, ⟨.polynomial 6, [8, 48, 41, 28, 57, 1, 33], ⟨17, true, (129379/1000000)⟩⟩, ⟨.polynomial 19, [8, 49, 20, 2, 42, 50, 34], ⟨167, true, (1594/15625)⟩⟩, ⟨.polynomial 8, [59, 1, 43], ⟨14, true, (315379/1000000)⟩⟩, ⟨.polynomial 22, [44, 22, 1], ⟨146, true, (293019/1000000)⟩⟩, ⟨.polynomial 10, [1, 39], ⟨15, true, (5133/50000)⟩⟩]
def state9 : List Endpoint := [⟨15, true, (5133/50000)⟩, ⟨146, true, (293019/1000000)⟩, ⟨14, true, (315379/1000000)⟩, ⟨167, true, (1594/15625)⟩, ⟨17, true, (129379/1000000)⟩, ⟨138, true, (7763/40000)⟩, ⟨125, true, (175993/500000)⟩, ⟨38, true, (322669/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [35, 51, 60, 65, 7, 56, 8], ⟨368, true, (219/1600)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [42, 0, 60, 64, 1, 49, 45], ⟨156, true, (165991/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [41, 48, 6, 64, 9, 51, 7], ⟨378, true, (133849/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [22, 6, 27, 49, 39, 61, 60], ⟨237, true, (12263/100000)⟩⟩, ⟨.polynomial 14, [67, 63, 3], ⟨38, true, (2583/8000)⟩⟩, ⟨.polynomial 16, [59, 57, 3], ⟨125, true, (351991/1000000)⟩⟩, ⟨.polynomial 2, [70, 55, 1, 56, 48], ⟨138, true, (9709/50000)⟩⟩, ⟨.polynomial 6, [9, 60, 53, 40, 69, 1, 45], ⟨17, true, (64691/500000)⟩⟩]
def state10 : List Endpoint := [⟨17, true, (64691/500000)⟩, ⟨138, true, (9709/50000)⟩, ⟨125, true, (351991/1000000)⟩, ⟨38, true, (2583/8000)⟩, ⟨237, true, (12263/100000)⟩, ⟨378, true, (133849/1000000)⟩, ⟨156, true, (165991/1000000)⟩, ⟨368, true, (219/1600)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨17, true, (64691/500000)⟩, ⟨138, true, (9709/50000)⟩, ⟨125, true, (351991/1000000)⟩, ⟨38, true, (2583/8000)⟩, ⟨237, true, (12263/100000)⟩, ⟨378, true, (133849/1000000)⟩, ⟨146, true, (293019/1000000)⟩, ⟨467, true, (98003/1000000)⟩, ⟨25, true, (58513/200000)⟩, ⟨27, false, (573089/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (31657/55000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 9, 32, 41, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 19, [6, 25, 7, 2, 18, 26, 10], ⟨167, true, (102023/1000000)⟩⟩, ⟨.polynomial 8, [35, 1, 19], ⟨14, true, (157691/500000)⟩⟩, ⟨.polynomial 22, [20, 9, 1], ⟨146, true, (146513/500000)⟩⟩, ⟨.polynomial 10, [1, 15], ⟨15, true, (102661/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [13, 27, 36, 41, 7, 32, 9], ⟨368, true, (34233/250000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [18, 0, 36, 40, 1, 25, 21], ⟨156, true, (20749/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [17, 24, 6, 40, 9, 27, 7], ⟨378, true, (133887/1000000)⟩⟩, ⟨.polynomial 14, [42, 38, 2], ⟨38, true, (80733/250000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (80733/250000)⟩, ⟨378, true, (133887/1000000)⟩, ⟨156, true, (20749/125000)⟩, ⟨368, true, (34233/250000)⟩, ⟨15, true, (102661/1000000)⟩, ⟨146, true, (146513/500000)⟩, ⟨14, true, (157691/500000)⟩, ⟨167, true, (102023/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 16, [34, 32, 2], ⟨125, true, (43999/125000)⟩⟩, ⟨.polynomial 2, [45, 30, 1, 31, 23], ⟨138, true, (6069/31250)⟩⟩, ⟨.polynomial 6, [8, 35, 28, 18, 44, 1, 20], ⟨17, true, (129383/1000000)⟩⟩, ⟨.polynomial 19, [8, 36, 18, 2, 29, 37, 21], ⟨167, true, (12753/125000)⟩⟩, ⟨.polynomial 23, [36, 35, 0], ⟨127, true, (36003/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [22, 36, 45, 50, 5, 41, 6], ⟨368, true, (34237/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [25, 32, 3, 48, 6, 35, 4], ⟨378, true, (66949/500000)⟩⟩, ⟨.polynomial 14, [50, 46, 1], ⟨38, true, (80737/250000)⟩⟩]
def state12 : List Endpoint := [⟨38, true, (80737/250000)⟩, ⟨378, true, (66949/500000)⟩, ⟨368, true, (34237/250000)⟩, ⟨127, true, (36003/125000)⟩, ⟨167, true, (12753/125000)⟩, ⟨17, true, (129383/1000000)⟩, ⟨138, true, (6069/31250)⟩, ⟨125, true, (43999/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 2, [52, 37, 0, 38, 30], ⟨138, true, (24277/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [26, 40, 49, 54, 1, 45, 2], ⟨368, true, (17119/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [29, 36, 7, 52, 2, 39, 1], ⟨378, true, (133901/1000000)⟩⟩, ⟨.polynomial 14, [54, 50, 1], ⟨38, true, (40369/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [29, 43, 52, 57, 0, 48, 1], ⟨368, true, (136953/1000000)⟩⟩, ⟨.polynomial 14, [56, 52, 0], ⟨38, true, (322953/1000000)⟩⟩]
def state13 : List Endpoint := [⟨38, true, (322953/1000000)⟩, ⟨368, true, (136953/1000000)⟩, ⟨38, true, (40369/125000)⟩, ⟨378, true, (133901/1000000)⟩, ⟨368, true, (17119/125000)⟩, ⟨138, true, (24277/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-279/1000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-12263/100000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-129383/1000000),[])]
def factor9 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-36003/125000),[])]
def factor13 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor17 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor18 : Polynomial := [(1,[7]), (-1,[0])]
namespace CoordinateRelation19
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation19
def factor19 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor20 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-322953/1000000),[])]
def factor21 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[2]),(-1,[4])]
def factor23 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
def factor29 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]
def factor30 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
def factor31 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state13, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (12263/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((12263/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (129383/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((129383/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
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
  · have he := hb (⟨127, true, (36003/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((36003/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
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
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation19.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation19.rel.index facts true).getD [] = (CoordinateRelation19.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation19.rel.terms) hs (by decide +kernel) hr
    unfold factor19
    norm_num [CoordinateRelation19.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨38, true, (322953/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((322953/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((126929/1000000),(86213/200000)), ((124641/1000000),(273093/500000)), ((532397/1000000),(171367/200000)), ((53121/125000),(171367/200000)), ((213041/500000),(171367/200000)), ((108497/200000),(873071/1000000)), ((169297/1000000),(73837/125000)), ((126929/1000000),(86213/200000)), ((372353/1000000),(220/251)), ((65997/200000),(389027/500000)), ((755483/1000000),1), ((215587/1000000),(31657/55000)), ((124641/1000000),(31657/55000)), ((88861/125000),1)]

def box0 : Box := [((31/251),(558181/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((231721/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((20161/31250),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(558181/1000000)⟩, ⟨0,5,true,(441819/1000000)⟩, ⟨1,1,false,(558181/1000000)⟩, ⟨1,2,true,(441819/1000000)⟩, ⟨2,5,true,(231721/500000)⟩, ⟨3,10,true,(39161/62500)⟩, ⟨4,13,true,(26699/50000)⟩, ⟨5,13,true,(20161/31250)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(558181/1000000)), ((31/251),(558181/1000000)), ((441819/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((231721/500000),(220/251)), ((40619/250000),(161721/250000)), ((31/251),(238219/500000)), ((236009/1000000),(220/251)), ((162857/1000000),(156699/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((20161/31250),1)]
def cutGroup1 : List Cut := [⟨6,6,false,(161721/250000)⟩, ⟨6,7,false,(161721/250000)⟩, ⟨7,9,true,(162857/1000000)⟩, ⟨8,8,true,(85913/500000)⟩, ⟨9,9,false,(156699/200000)⟩, ⟨10,7,false,(238219/500000)⟩, ⟨11,6,true,(40619/250000)⟩, ⟨12,8,true,(236009/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(238219/500000)), ((31/251),(558181/1000000)), ((529671/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((40619/250000),(308419/500000)), ((31/251),(238219/500000)), ((91383/250000),(220/251)), ((163281/500000),(156699/200000)), ((39161/62500),1), ((31/251),(31657/55000)), ((31/251),(31657/55000)), ((20161/31250),1)]
def cutGroup2 : List Cut := [⟨13,9,true,(287523/1000000)⟩, ⟨14,8,true,(12121/40000)⟩, ⟨15,6,false,(308419/500000)⟩, ⟨16,8,true,(91383/250000)⟩, ⟨17,9,true,(163281/500000)⟩, ⟨18,0,false,(238219/500000)⟩, ⟨19,2,true,(529671/1000000)⟩, ⟨19,5,true,(529671/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(238219/500000)), ((31/251),(558181/1000000)), ((529671/1000000),(173037/200000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((529671/1000000),(220/251)), ((166963/1000000),(303351/500000)), ((125391/1000000),(222297/500000)), ((91383/250000),(220/251)), ((163281/500000),(156699/200000)), ((735939/1000000),1), ((186663/1000000),(31657/55000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup3 : List Cut := [⟨20,11,true,(186663/1000000)⟩, ⟨3,2,false,(173037/200000)⟩, ⟨3,10,true,(735939/1000000)⟩, ⟨5,13,true,(702049/1000000)⟩, ⟨21,7,true,(125391/1000000)⟩, ⟨10,7,false,(222297/500000)⟩, ⟨11,6,true,(166963/1000000)⟩, ⟨15,6,false,(303351/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125391/1000000),(238219/500000)), ((124129/1000000),(558181/1000000)), ((529671/1000000),(173037/200000)), ((23343/55000),(874609/1000000)), ((23343/55000),(173037/200000)), ((529671/1000000),(874609/1000000)), ((166963/1000000),(303351/500000)), ((125391/1000000),(222297/500000)), ((370019/1000000),(220/251)), ((328447/1000000),(156699/200000)), ((735939/1000000),1), ((186663/1000000),(31657/55000)), ((124129/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup4 : List Cut := [⟨22,4,false,(173037/200000)⟩, ⟨23,0,true,(125391/1000000)⟩, ⟨24,3,false,(874609/1000000)⟩, ⟨25,5,false,(874609/1000000)⟩, ⟨26,12,true,(124129/1000000)⟩, ⟨27,1,true,(124129/1000000)⟩, ⟨16,8,true,(370019/1000000)⟩, ⟨17,9,true,(328447/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((15687/125000),(222297/500000)), ((62073/500000),(558181/1000000)), ((16599/31250),(173037/200000)), ((5309/12500),(173037/200000)), ((106333/250000),(173037/200000)), ((268477/500000),(874609/1000000)), ((166963/1000000),(303351/500000)), ((125391/1000000),(222297/500000)), ((370019/1000000),(220/251)), ((328447/1000000),(156699/200000)), ((735939/1000000),1), ((186663/1000000),(31657/55000)), ((124129/1000000),(31657/55000)), ((702049/1000000),1)]
def cutGroup5 : List Cut := [⟨18,0,false,(222297/500000)⟩, ⟨28,3,false,(173037/200000)⟩, ⟨29,3,true,(5309/12500)⟩, ⟨30,4,true,(106333/250000)⟩, ⟨19,2,true,(16599/31250)⟩, ⟨19,5,true,(268477/500000)⟩, ⟨31,0,true,(15687/125000)⟩, ⟨32,1,true,(62073/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((15687/125000),(222297/500000)), ((62073/500000),(273093/500000)), ((16599/31250),(171367/200000)), ((5309/12500),(173037/200000)), ((106333/250000),(173037/200000)), ((268477/500000),(874501/1000000)), ((166963/1000000),(303351/500000)), ((126929/1000000),(222297/500000)), ((370019/1000000),(220/251)), ((328447/1000000),(156699/200000)), ((755483/1000000),1), ((215587/1000000),(31657/55000)), ((62073/500000),(31657/55000)), ((88861/125000),1)]
def cutGroup6 : List Cut := [⟨20,11,true,(215587/1000000)⟩, ⟨33,12,true,(62073/500000)⟩, ⟨1,1,false,(273093/500000)⟩, ⟨3,2,false,(171367/200000)⟩, ⟨3,10,true,(755483/1000000)⟩, ⟨5,5,false,(874501/1000000)⟩, ⟨5,13,true,(88861/125000)⟩, ⟨21,7,true,(126929/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126929/1000000),(222297/500000)), ((62073/500000),(273093/500000)), ((16599/31250),(171367/200000)), ((5309/12500),(173037/200000)), ((106333/250000),(171367/200000)), ((268477/500000),(873071/1000000)), ((169297/1000000),(73837/125000)), ((126929/1000000),(86213/200000)), ((370019/1000000),(220/251)), ((164607/500000),(389027/500000)), ((755483/1000000),1), ((215587/1000000),(31657/55000)), ((62073/500000),(31657/55000)), ((88861/125000),1)]
def cutGroup7 : List Cut := [⟨9,9,false,(389027/500000)⟩, ⟨10,7,false,(86213/200000)⟩, ⟨11,6,true,(169297/1000000)⟩, ⟨13,9,true,(164607/500000)⟩, ⟨15,6,false,(73837/125000)⟩, ⟨22,4,false,(171367/200000)⟩, ⟨23,0,true,(126929/1000000)⟩, ⟨25,5,false,(873071/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126929/1000000),(86213/200000)), ((124641/1000000),(273093/500000)), ((16599/31250),(171367/200000)), ((53121/125000),(171367/200000)), ((213041/500000),(171367/200000)), ((268477/500000),(873071/1000000)), ((169297/1000000),(73837/125000)), ((126929/1000000),(86213/200000)), ((372353/1000000),(220/251)), ((65997/200000),(389027/500000)), ((755483/1000000),1), ((215587/1000000),(31657/55000)), ((124641/1000000),(31657/55000)), ((88861/125000),1)]
def cutGroup8 : List Cut := [⟨26,12,true,(124641/1000000)⟩, ⟨27,1,true,(124641/1000000)⟩, ⟨16,8,true,(372353/1000000)⟩, ⟨17,9,true,(65997/200000)⟩, ⟨18,0,false,(86213/200000)⟩, ⟨28,3,false,(171367/200000)⟩, ⟨29,3,true,(53121/125000)⟩, ⟨30,4,true,(213041/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def cutGroup9 : List Cut := [⟨19,2,true,(532397/1000000)⟩, ⟨19,5,true,(108497/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state13, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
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
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  exact coordinate_bounds p hs hstate13


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,7,9) true, Bracket.fact (8,0,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,5,3) false, Bracket.fact (7,8,2) false, Bracket.fact (6,8,2) false, Bracket.fact (7,0,9) false, Bracket.fact (1,6,8) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (2,1,7) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) true, Bracket.fact (2,1,6) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,1,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-14779892829/200000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((838119095347/11000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-28464636067/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,1,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-5250397271/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (4,1,6) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-654125103849/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (4,6,9) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-8410441359/343750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (5,6,8) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((54313406589/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (6,8,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  let tb14 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (7,8,2) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,0,9) false) :: (Bracket.fact (1,6,8) true) :: tb7
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨6, .central true, .hull 2, .central false, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨1, .central true, .hull 2, .hull 3, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht7 (by rfl)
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
  have hf17 : SFact.Holds W (Bracket.fact (8,0,7) false) := by
    apply Bracket.fact_intro (8,0,7) false
    change sarea (W 8) (W 0) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 0 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,0,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,0,7) true) :: tb17
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,0,7) true hp,ht17⟩
    have hl := p.domain.triangle_checked (t := (0,2,8)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
          [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((560997869141/1100000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb18 := (Bracket.fact (8,0,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,7,9) true) :=
    Plucker.infer_sound (p := ⟨2,0,5,7,9⟩) ht18
      (by decide : Plucker.infer ⟨2,0,5,7,9⟩ tb18 = some (Bracket.fact (2,7,9) true))
  let tb19 := (Bracket.fact (2,7,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨345, false, (22347896521/40000000000)⟩, ⟨128, false, (835991650889/1000000000000)⟩, ⟨125, false, (817404633079/1000000000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (373071/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (244152509879/440000000000)⟩, ⟨13, false, (63932058057/100000000000)⟩, ⟨34, false, (15917592759/20000000000)⟩, ⟨28, false, (560997869141/1100000000000)⟩, ⟨12, false, (101883078603/250000000000)⟩, ⟨25, false, (136019182237/200000000000)⟩, ⟨24, false, (33180730661/50000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2449122360019/11000000000000)⟩, ⟨156, true, (24985994679/200000000000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (16730858419/125000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (87915291327/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (88358464261/200000000000)⟩, ⟨345, true, (28633/200000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (94589295909/343750000000)⟩, ⟨47, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19462732981/40000000000)⟩, ⟨34, true, (285604069483/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,4,5) true (22347896521/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((22347896521/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (835991650889/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((835991650889/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (817404633079/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((817404633079/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,4,1) true (373071/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((373071/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,8) true (244152509879/440000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((244152509879/440000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (63932058057/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((63932058057/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (15917592759/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((15917592759/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,8) true (560997869141/1100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((560997869141/1100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (101883078603/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((101883078603/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (136019182237/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((136019182237/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (33180730661/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((33180730661/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (2449122360019/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-2449122360019/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (24985994679/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-24985994679/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (16730858419/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-16730858419/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (87915291327/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-87915291327/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (88358464261/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-88358464261/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (28633/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-28633/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (0,5,8) false (94589295909/343750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-94589295909/343750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (19462732981/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-19462732981/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (285604069483/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-285604069483/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (-1,[36, 58]), (1,[38, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,1,6⟩
def clause : Clause := [[(-1,[245, 126]), (-1,[124, 256]), (1,[246, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 0 6 2 4 1 8
def clause : Clause := [[(-1,[124, 68]), (-1,[148, 26]), (1,[128, 46]), (-1,[248, 16])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C13

namespace C14
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C14

namespace C15
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [31, 29, 16], ⟨125, true, (310929/1000000)⟩⟩, ⟨.polynomial 1, [49, 39, 47, 43, 7], ⟨56, true, (127667/1000000)⟩⟩, ⟨.polynomial 2, [39, 34, 37, 35, 3], ⟨234, true, (108241/1000000)⟩⟩, ⟨.polynomial 3, [37, 32, 36, 34, 5], ⟨246, true, (55351/500000)⟩⟩, ⟨.polynomial 4, [53, 26, 50, 29, 11], ⟨346, true, (26453/250000)⟩⟩, ⟨.polynomial 5, [52, 29, 50, 30, 13], ⟨138, true, (93737/500000)⟩⟩, ⟨.polynomial 6, [59, 24, 49, 39, 10], ⟨247, true, (4851/40000)⟩⟩, ⟨.polynomial 7, [40, 26, 39, 28, 10], ⟨148, true, (111579/1000000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (111579/1000000)⟩, ⟨247, true, (4851/40000)⟩, ⟨138, true, (93737/500000)⟩, ⟨346, true, (26453/250000)⟩, ⟨246, true, (55351/500000)⟩, ⟨234, true, (108241/1000000)⟩, ⟨56, true, (127667/1000000)⟩, ⟨125, true, (310929/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [41, 46, 0, 58, 40, 49, 9], ⟨46, true, (49981/500000)⟩⟩, ⟨.polynomial 9, [53, 39, 27, 61, 52, 8, 12], ⟨17, true, (29279/250000)⟩⟩, ⟨.polynomial 10, [60, 8, 41], ⟨25, true, (313667/1000000)⟩⟩, ⟨.polynomial 11, [57, 2, 6], ⟨34, true, (149387/500000)⟩⟩, ⟨.polynomial 12, [55, 2, 30], ⟨14, true, (75779/250000)⟩⟩, ⟨.polynomial 13, [0, 18], ⟨15, true, (24667/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [26, 10, 5, 64, 59, 49, 38], ⟨368, true, (124027/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [26, 46, 13, 65, 3, 12, 41], ⟨346, true, (139071/1000000)⟩⟩]
def state1 : List Endpoint := [⟨346, true, (139071/1000000)⟩, ⟨368, true, (124027/1000000)⟩, ⟨15, true, (24667/250000)⟩, ⟨14, true, (75779/250000)⟩, ⟨34, true, (149387/500000)⟩, ⟨25, true, (313667/1000000)⟩, ⟨17, true, (29279/250000)⟩, ⟨46, true, (49981/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [25, 43, 54, 66, 59, 9, 33], ⟨467, true, (24539/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,5, true⟩, [25, 1, 8, 63, 22, 17], ⟨456, false, (592881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [24, 3, 56, 64, 4, 41, 33], ⟨156, true, (176583/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [23, 37, 9, 62, 31, 29], ⟨27, false, (548983/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [24, 38, 10, 63, 65, 44, 14], ⟨378, true, (63979/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,1, true⟩, [3, 34, 4, 41, 8, 7, 62], ⟨17, true, (126897/1000000)⟩⟩, ⟨.polynomial 14, [70, 28], ⟨58, true, (277351/1000000)⟩⟩, ⟨.polynomial 15, [69, 61, 8], ⟨38, true, (310027/1000000)⟩⟩]
def state2 : List Endpoint := [⟨38, true, (310027/1000000)⟩, ⟨58, true, (277351/1000000)⟩, ⟨17, true, (126897/1000000)⟩, ⟨378, true, (63979/500000)⟩, ⟨27, false, (548983/1000000)⟩, ⟨156, true, (176583/1000000)⟩, ⟨456, false, (592881/1000000)⟩, ⟨467, true, (24539/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨38, true, (310027/1000000)⟩, ⟨58, true, (277351/1000000)⟩, ⟨17, true, (126897/1000000)⟩, ⟨378, true, (63979/500000)⟩, ⟨27, false, (548983/1000000)⟩, ⟨156, true, (176583/1000000)⟩, ⟨25, true, (313667/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (373071/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (244152509879/440000000000)⟩, ⟨34, false, (15917592759/20000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2449122360019/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨135, true, (87915291327/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (88358464261/200000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (19462732981/40000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 5, 13, 27, 28, 29, 30, 32, 38, 39, 42, 47, 48, 49, 52, 53, 54, 55, 59, 60, 61, 62, 63, 64, 67, 70, 71, 72, 74, 75, 78] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 16, [28, 2, 14], ⟨14, true, (312897/1000000)⟩⟩, ⟨.polynomial 0, [22, 20, 6], ⟨125, true, (362583/1000000)⟩⟩, ⟨.polynomial 1, [33, 27, 31, 3, 12], ⟨56, true, (128033/1000000)⟩⟩, ⟨.polynomial 5, [33, 19, 3, 20, 14], ⟨138, true, (204697/1000000)⟩⟩, ⟨.polynomial 9, [3, 24, 18, 10, 32, 2, 11], ⟨17, true, (133319/1000000)⟩⟩, ⟨.polynomial 10, [37, 2, 26], ⟨25, true, (314033/1000000)⟩⟩, ⟨.polynomial 12, [34, 1, 20], ⟨14, true, (319319/1000000)⟩⟩, ⟨.polynomial 13, [0, 16], ⟨15, true, (51971/500000)⟩⟩]
def state3 : List Endpoint := [⟨15, true, (51971/500000)⟩, ⟨14, true, (319319/1000000)⟩, ⟨25, true, (314033/1000000)⟩, ⟨17, true, (133319/1000000)⟩, ⟨138, true, (204697/1000000)⟩, ⟨56, true, (128033/1000000)⟩, ⟨125, true, (362583/1000000)⟩, ⟨14, true, (312897/1000000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [12, 26, 34, 40, 8, 30, 11], ⟨368, true, (135687/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [19, 0, 34, 38, 1, 24, 22], ⟨156, true, (180089/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [18, 24, 5, 38, 10, 26, 6], ⟨378, true, (33493/250000)⟩⟩, ⟨.polynomial 15, [40, 36, 2], ⟨38, true, (321687/1000000)⟩⟩, ⟨.polynomial 0, [33, 31, 2], ⟨125, true, (366089/1000000)⟩⟩, ⟨.polynomial 5, [43, 29, 1, 30, 24], ⟨138, true, (211169/1000000)⟩⟩, ⟨.polynomial 9, [7, 34, 28, 8, 42, 1, 21], ⟨17, true, (134707/1000000)⟩⟩, ⟨.polynomial 12, [43, 0, 29], ⟨14, true, (320707/1000000)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (320707/1000000)⟩, ⟨17, true, (134707/1000000)⟩, ⟨138, true, (211169/1000000)⟩, ⟨125, true, (366089/1000000)⟩, ⟨38, true, (321687/1000000)⟩, ⟨378, true, (33493/250000)⟩, ⟨156, true, (180089/1000000)⟩, ⟨368, true, (135687/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 13, [0, 25], ⟨15, true, (52197/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [21, 35, 43, 49, 5, 39, 6], ⟨368, true, (138681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [28, 0, 43, 47, 1, 33, 31], ⟨156, true, (180389/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [27, 33, 4, 47, 7, 35, 5], ⟨378, true, (17029/125000)⟩⟩, ⟨.polynomial 15, [49, 45, 2], ⟨38, true, (324681/1000000)⟩⟩, ⟨.polynomial 0, [42, 40, 2], ⟨125, true, (366389/1000000)⟩⟩, ⟨.polynomial 5, [52, 38, 1, 39, 33], ⟨138, true, (212831/1000000)⟩⟩, ⟨.polynomial 9, [7, 43, 37, 17, 51, 1, 30], ⟨17, true, (67467/500000)⟩⟩]
def state5 : List Endpoint := [⟨17, true, (67467/500000)⟩, ⟨138, true, (212831/1000000)⟩, ⟨125, true, (366389/1000000)⟩, ⟨38, true, (324681/1000000)⟩, ⟨378, true, (17029/125000)⟩, ⟨156, true, (180389/1000000)⟩, ⟨368, true, (138681/1000000)⟩, ⟨15, true, (52197/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 12, [52, 0, 38], ⟨14, true, (160467/500000)⟩⟩, ⟨.polynomial 13, [0, 34], ⟨15, true, (26117/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [30, 44, 52, 58, 5, 48, 6], ⟨368, true, (139571/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [37, 0, 52, 56, 1, 42, 40], ⟨156, true, (180439/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [36, 42, 4, 56, 7, 44, 5], ⟨378, true, (34203/250000)⟩⟩, ⟨.polynomial 15, [58, 54, 2], ⟨38, true, (325571/1000000)⟩⟩, ⟨.polynomial 0, [51, 49, 2], ⟨125, true, (366439/1000000)⟩⟩, ⟨.polynomial 5, [61, 47, 1, 48, 42], ⟨138, true, (8533/40000)⟩⟩]
def state6 : List Endpoint := [⟨138, true, (8533/40000)⟩, ⟨125, true, (366439/1000000)⟩, ⟨38, true, (325571/1000000)⟩, ⟨378, true, (34203/250000)⟩, ⟨156, true, (180439/1000000)⟩, ⟨368, true, (139571/1000000)⟩, ⟨15, true, (26117/250000)⟩, ⟨14, true, (160467/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨138, true, (8533/40000)⟩, ⟨125, true, (366439/1000000)⟩, ⟨38, true, (325571/1000000)⟩, ⟨378, true, (34203/250000)⟩, ⟨14, true, (160467/500000)⟩, ⟨25, true, (314033/1000000)⟩, ⟨27, false, (548983/1000000)⟩, ⟨245, false, (69/100)⟩, ⟨14, false, (373071/500000)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (244152509879/440000000000)⟩, ⟨34, false, (15917592759/20000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (2449122360019/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨135, true, (87915291327/200000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (88358464261/200000000000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 1, 2, 3, 7, 26, 36, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.polynomial 9, [4, 20, 14, 5, 28, 1, 7], ⟨17, true, (33743/250000)⟩⟩, ⟨.polynomial 12, [29, 0, 15], ⟨14, true, (80243/250000)⟩⟩, ⟨.polynomial 13, [0, 11], ⟨15, true, (653/6250)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [9, 21, 29, 34, 5, 25, 6], ⟨368, true, (6991/50000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [14, 0, 29, 33, 1, 19, 17], ⟨156, true, (180447/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [13, 19, 4, 33, 7, 21, 5], ⟨378, true, (27397/200000)⟩⟩, ⟨.polynomial 15, [35, 31, 2], ⟨38, true, (16291/50000)⟩⟩, ⟨.polynomial 0, [28, 26, 2], ⟨125, true, (366447/1000000)⟩⟩]
def state7 : List Endpoint := [⟨125, true, (366447/1000000)⟩, ⟨38, true, (16291/50000)⟩, ⟨378, true, (27397/200000)⟩, ⟨156, true, (180447/1000000)⟩, ⟨368, true, (6991/50000)⟩, ⟨15, true, (653/6250)⟩, ⟨14, true, (80243/250000)⟩, ⟨17, true, (33743/250000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 5, [38, 24, 1, 25, 19], ⟨138, true, (26683/125000)⟩⟩, ⟨.polynomial 9, [7, 29, 23, 14, 37, 1, 16], ⟨17, true, (67489/500000)⟩⟩, ⟨.polynomial 12, [38, 0, 24], ⟨14, true, (160489/500000)⟩⟩, ⟨.polynomial 13, [0, 20], ⟨15, true, (52241/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [18, 30, 38, 43, 5, 34, 6], ⟨368, true, (139891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 6, 5,1, false⟩, [23, 0, 38, 42, 1, 28, 26], ⟨156, true, (5639/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [22, 28, 4, 42, 7, 30, 5], ⟨378, true, (137033/1000000)⟩⟩, ⟨.polynomial 15, [44, 40, 2], ⟨38, true, (325891/1000000)⟩⟩]
def state8 : List Endpoint := [⟨38, true, (325891/1000000)⟩, ⟨378, true, (137033/1000000)⟩, ⟨156, true, (5639/31250)⟩, ⟨368, true, (139891/1000000)⟩, ⟨15, true, (52241/500000)⟩, ⟨14, true, (160489/500000)⟩, ⟨17, true, (67489/500000)⟩, ⟨138, true, (26683/125000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 0, [37, 35, 2], ⟨125, true, (22903/62500)⟩⟩, ⟨.polynomial 5, [47, 33, 1, 34, 28], ⟨138, true, (213503/1000000)⟩⟩, ⟨.polynomial 9, [7, 38, 32, 23, 46, 1, 25], ⟨17, true, (134979/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [25, 37, 45, 50, 3, 41, 4], ⟨368, true, (17489/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [28, 34, 1, 48, 4, 36, 2], ⟨378, true, (137047/1000000)⟩⟩, ⟨.polynomial 15, [50, 46, 1], ⟨38, true, (40739/125000)⟩⟩, ⟨.polynomial 5, [52, 38, 0, 39, 33], ⟨138, true, (42703/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [29, 41, 49, 54, 1, 45, 2], ⟨368, true, (69959/500000)⟩⟩]
def state9 : List Endpoint := [⟨368, true, (69959/500000)⟩, ⟨138, true, (42703/200000)⟩, ⟨38, true, (40739/125000)⟩, ⟨378, true, (137047/1000000)⟩, ⟨368, true, (17489/125000)⟩, ⟨17, true, (134979/1000000)⟩, ⟨138, true, (213503/1000000)⟩, ⟨125, true, (22903/62500)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨368, true, (69959/500000)⟩, ⟨138, true, (42703/200000)⟩, ⟨38, true, (40739/125000)⟩, ⟨17, true, (134979/1000000)⟩, ⟨27, false, (548983/1000000)⟩, ⟨14, false, (373071/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 5, 30, 32, 36, 38, 40, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 57] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [5, 7, 3, 18, 2, 8, 1], ⟨378, true, (137051/1000000)⟩⟩, ⟨.polynomial 15, [20, 16, 1], ⟨38, true, (162959/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [6, 11, 18, 22, 0, 14, 1], ⟨368, true, (139919/1000000)⟩⟩, ⟨.polynomial 15, [22, 18, 0], ⟨38, true, (325919/1000000)⟩⟩]
def state10 : List Endpoint := [⟨38, true, (325919/1000000)⟩, ⟨368, true, (139919/1000000)⟩, ⟨38, true, (162959/500000)⟩, ⟨378, true, (137051/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-325919/1000000),[])]
def factor3 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-279/1000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2]),(-1,[4])]
def factor14 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor19 : Polynomial := [(1,[7]), (-1,[0])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation21
def factor21 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor23 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (0,2,4,7) [6] false
end CoordinateRelation25
def factor25 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[9]), (-1,[3, 8]), (1,[0, 8]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state10, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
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
  · have he := hb (⟨38, true, (325919/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((325919/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨236, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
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
  · have he := p.projected_budgets.2.t8
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation22.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation22.rel.index facts true).getD [] = (CoordinateRelation22.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.rel.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,4,7) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation25.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation25.rel.index facts true).getD [] = (CoordinateRelation25.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation25.rel.terms) hs (by decide +kernel) hr
    unfold factor25
    norm_num [CoordinateRelation25.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((2017/15625),(415363/1000000)), ((62683/500000),(527377/1000000)), ((534133/1000000),(33827/40000)), ((88893/200000),(33827/40000)), ((88893/200000),(33827/40000)), ((550073/1000000),(13608/15625)), ((86137/500000),(567383/1000000)), ((14447/100000),(415363/1000000)), ((197971/500000),(220/251)), ((21937/62500),(192253/250000)), ((389141/500000),1), ((244969/1000000),(31657/55000)), ((62683/500000),(31657/55000)), ((725151/1000000),1)]

def box0 : Box := [((25403/200000),(86213/200000)), ((24931/200000),(268637/500000)), ((532397/1000000),(850787/1000000)), ((86491/200000),(171367/200000)), ((213041/500000),(171367/200000)), ((108497/200000),(873071/1000000)), ((169297/1000000),(73837/125000)), ((126929/1000000),(86213/200000)), ((372353/1000000),(220/251)), ((65997/200000),(389027/500000)), ((384201/500000),1), ((233569/1000000),(31657/55000)), ((24931/200000),(31657/55000)), ((88861/125000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(25403/200000)⟩, ⟨1,1,true,(24931/200000)⟩, ⟨2,11,true,(233569/1000000)⟩, ⟨3,12,true,(24931/200000)⟩, ⟨4,1,false,(268637/500000)⟩, ⟨5,2,false,(850787/1000000)⟩, ⟨5,3,true,(86491/200000)⟩, ⟨5,10,true,(384201/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((25403/200000),(86213/200000)), ((24931/200000),(268637/500000)), ((532397/1000000),(850787/1000000)), ((86491/200000),(171367/200000)), ((213041/500000),(171367/200000)), ((108497/200000),(872983/1000000)), ((170723/1000000),(579587/1000000)), ((5123/40000),(423431/1000000)), ((372353/1000000),(220/251)), ((166873/500000),(773971/1000000)), ((384201/500000),1), ((233569/1000000),(31657/55000)), ((24931/200000),(31657/55000)), ((44849/62500),1)]
def cutGroup1 : List Cut := [⟨6,5,false,(872983/1000000)⟩, ⟨6,13,true,(44849/62500)⟩, ⟨7,7,true,(5123/40000)⟩, ⟨8,9,false,(773971/1000000)⟩, ⟨9,7,false,(423431/1000000)⟩, ⟨10,6,true,(170723/1000000)⟩, ⟨11,9,true,(166873/500000)⟩, ⟨12,6,false,(579587/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((5123/40000),(423431/1000000)), ((5001/40000),(268637/500000)), ((532397/1000000),(850787/1000000)), ((86491/200000),(850787/1000000)), ((213041/500000),(850787/1000000)), ((108497/200000),(34877/40000)), ((170723/1000000),(579587/1000000)), ((5123/40000),(423431/1000000)), ((373779/1000000),(220/251)), ((166873/500000),(773971/1000000)), ((384201/500000),1), ((233569/1000000),(31657/55000)), ((5001/40000),(31657/55000)), ((44849/62500),1)]
def cutGroup2 : List Cut := [⟨13,4,false,(850787/1000000)⟩, ⟨14,0,true,(5123/40000)⟩, ⟨15,5,false,(34877/40000)⟩, ⟨16,12,true,(5001/40000)⟩, ⟨17,1,true,(5001/40000)⟩, ⟨18,8,true,(373779/1000000)⟩, ⟨19,0,false,(423431/1000000)⟩, ⟨20,3,false,(850787/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((128141/1000000),(423431/1000000)), ((31259/250000),(268637/500000)), ((533317/1000000),(850787/1000000)), ((86491/200000),(850787/1000000)), ((86491/200000),(850787/1000000)), ((546567/1000000),(34877/40000)), ((170723/1000000),(579587/1000000)), ((5123/40000),(423431/1000000)), ((381297/1000000),(220/251)), ((166873/500000),(773971/1000000)), ((384201/500000),1), ((24059/100000),(31657/55000)), ((31259/250000),(31657/55000)), ((44849/62500),1)]
def cutGroup3 : List Cut := [⟨20,4,true,(86491/200000)⟩, ⟨21,2,true,(533317/1000000)⟩, ⟨21,5,true,(546567/1000000)⟩, ⟨22,8,true,(381297/1000000)⟩, ⟨0,0,true,(128141/1000000)⟩, ⟨1,1,true,(31259/250000)⟩, ⟨2,11,true,(24059/100000)⟩, ⟨3,12,true,(31259/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((128141/1000000),(423431/1000000)), ((31259/250000),(265403/500000)), ((533317/1000000),(847591/1000000)), ((109967/250000),(850787/1000000)), ((86491/200000),(850787/1000000)), ((546567/1000000),(871857/1000000)), ((170723/1000000),(579587/1000000)), ((128709/1000000),(423431/1000000)), ((381297/1000000),(220/251)), ((166873/500000),(96353/125000)), ((387299/500000),1), ((24059/100000),(31657/55000)), ((31259/250000),(31657/55000)), ((180629/250000),1)]
def cutGroup4 : List Cut := [⟨4,1,false,(265403/500000)⟩, ⟨5,2,false,(847591/1000000)⟩, ⟨5,3,true,(109967/250000)⟩, ⟨5,10,true,(387299/500000)⟩, ⟨6,5,false,(871857/1000000)⟩, ⟨6,13,true,(180629/250000)⟩, ⟨7,7,true,(128709/1000000)⟩, ⟨8,9,false,(96353/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((128709/1000000),(423431/1000000)), ((31259/250000),(265403/500000)), ((533317/1000000),(847591/1000000)), ((109967/250000),(850787/1000000)), ((86491/200000),(847591/1000000)), ((546567/1000000),(871291/1000000)), ((171669/1000000),(142939/250000)), ((137643/1000000),(52327/125000)), ((381297/1000000),(220/251)), ((340001/1000000),(96353/125000)), ((387299/500000),1), ((24059/100000),(31657/55000)), ((31259/250000),(31657/55000)), ((180629/250000),1)]
def cutGroup5 : List Cut := [⟨23,7,true,(137643/1000000)⟩, ⟨9,7,false,(52327/125000)⟩, ⟨10,6,true,(171669/1000000)⟩, ⟨11,9,true,(340001/1000000)⟩, ⟨12,6,false,(142939/250000)⟩, ⟨13,4,false,(847591/1000000)⟩, ⟨14,0,true,(128709/1000000)⟩, ⟨15,5,false,(871291/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((128709/1000000),(52327/125000)), ((62619/500000),(265403/500000)), ((533827/1000000),(847591/1000000)), ((109967/250000),(847591/1000000)), ((109967/250000),(847591/1000000)), ((274377/500000),(871291/1000000)), ((171669/1000000),(142939/250000)), ((137643/1000000),(52327/125000)), ((381297/1000000),(220/251)), ((340699/1000000),(96353/125000)), ((387299/500000),1), ((24059/100000),(31657/55000)), ((62619/500000),(31657/55000)), ((180629/250000),1)]
def cutGroup6 : List Cut := [⟨16,12,true,(62619/500000)⟩, ⟨17,1,true,(62619/500000)⟩, ⟨24,9,true,(340699/1000000)⟩, ⟨19,0,false,(52327/125000)⟩, ⟨20,3,false,(847591/1000000)⟩, ⟨20,4,true,(109967/250000)⟩, ⟨21,2,true,(533827/1000000)⟩, ⟨21,5,true,(274377/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((25749/200000),(52327/125000)), ((62619/500000),(527377/1000000)), ((533827/1000000),(33827/40000)), ((88893/200000),(847591/1000000)), ((109967/250000),(847591/1000000)), ((274377/500000),(871291/1000000)), ((171669/1000000),(142939/250000)), ((137643/1000000),(52327/125000)), ((390607/1000000),(220/251)), ((4269/12500),(96353/125000)), ((389141/500000),1), ((244969/1000000),(31657/55000)), ((62619/500000),(31657/55000)), ((180629/250000),1)]
def cutGroup7 : List Cut := [⟨25,9,true,(4269/12500)⟩, ⟨22,8,true,(390607/1000000)⟩, ⟨0,0,true,(25749/200000)⟩, ⟨2,11,true,(244969/1000000)⟩, ⟨4,1,false,(527377/1000000)⟩, ⟨5,2,false,(33827/40000)⟩, ⟨5,3,true,(88893/200000)⟩, ⟨5,10,true,(389141/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25749/200000),(52327/125000)), ((62619/500000),(527377/1000000)), ((533827/1000000),(33827/40000)), ((88893/200000),(847591/1000000)), ((109967/250000),(847591/1000000)), ((274377/500000),(174251/200000)), ((86137/500000),(567383/1000000)), ((14447/100000),(415363/1000000)), ((390607/1000000),(220/251)), ((345067/1000000),(192253/250000)), ((389141/500000),1), ((244969/1000000),(31657/55000)), ((62619/500000),(31657/55000)), ((725151/1000000),1)]
def cutGroup8 : List Cut := [⟨6,5,false,(174251/200000)⟩, ⟨6,13,true,(725151/1000000)⟩, ⟨8,9,false,(192253/250000)⟩, ⟨23,7,true,(14447/100000)⟩, ⟨9,7,false,(415363/1000000)⟩, ⟨10,6,true,(86137/500000)⟩, ⟨11,9,true,(345067/1000000)⟩, ⟨12,6,false,(567383/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((2017/15625),(415363/1000000)), ((62683/500000),(527377/1000000)), ((533827/1000000),(33827/40000)), ((88893/200000),(33827/40000)), ((109967/250000),(33827/40000)), ((274377/500000),(13608/15625)), ((86137/500000),(567383/1000000)), ((14447/100000),(415363/1000000)), ((390607/1000000),(220/251)), ((173763/500000),(192253/250000)), ((389141/500000),1), ((244969/1000000),(31657/55000)), ((62683/500000),(31657/55000)), ((725151/1000000),1)]
def cutGroup9 : List Cut := [⟨13,4,false,(33827/40000)⟩, ⟨14,0,true,(2017/15625)⟩, ⟨15,5,false,(13608/15625)⟩, ⟨16,12,true,(62683/500000)⟩, ⟨17,1,true,(62683/500000)⟩, ⟨24,9,true,(173763/500000)⟩, ⟨19,0,false,(415363/1000000)⟩, ⟨20,3,false,(33827/40000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨20,4,true,(88893/200000)⟩, ⟨21,2,true,(534133/1000000)⟩, ⟨21,5,true,(550073/1000000)⟩, ⟨25,9,true,(21937/62500)⟩, ⟨22,8,true,(197971/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state10, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hstate6 := replayWithCorners_sound hs hx hr hstate5 checked6
  have hkept7 := retain_endpoints hstate6 retainChecked7
  have hstate7 := replayWithCorners_sound hs hx hr hkept7 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  exact coordinate_bounds p hbox hs hstate10


end Stage1

theorem bounds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hACP hAEP hAPR hBHP
  exact Stage1.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.BoundsRppmpm
