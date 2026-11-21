module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CRHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the HA/CR route rmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmmppm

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

open MixedSigns.CR_HA (base)

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (2,4,7) false, Bracket.fact (9,2,7) true, Bracket.fact (0,8,6) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,8) false, Bracket.fact (6,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,0) true, Bracket.fact (5,7,0) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,5,8) false, Bracket.fact (6,5,8) false, Bracket.fact (6,5,3) false, Bracket.fact (1,6,2) false, Bracket.fact (4,7,1) false, Bracket.fact (4,7,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,2,1) false, Bracket.fact (1,6,4) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (0,7,8) true, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,8) true :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,8) true hAQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,5,8) false) :: (Bracket.fact (6,5,3) false) :: (Bracket.fact (1,6,2) false) :: (Bracket.fact (4,7,1) false) :: (Bracket.fact (4,7,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (1,6,4) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .hull 5, .central true, .hull 4, false, false⟩, ⟨1, .hull 6, .central false, .hull 4, false, false⟩, ⟨2, .central false, .hull 3, .hull 5, false, false⟩, ⟨3, .central false, .hull 2, .hull 4, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,7,0) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,5,8) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 2, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 5, .central true, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,8) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central true, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,8,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 0) (V 2) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 3 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 0 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 0 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,3,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (3,8,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,8,6) true
    change 0 < sarea (W 0) (W 8) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,8,6) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb20 := (Bracket.fact (9,2,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (4,0,6)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb21 := (Bracket.fact (2,4,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,5,7) false) :=
    Plucker.infer_sound (p := ⟨2,0,4,5,7⟩) ht21
      (by decide : Plucker.infer ⟨2,0,4,5,7⟩ tb21 = some (Bracket.fact (2,5,7) false))
  let tb22 := (Bracket.fact (2,5,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (105001787101/607420000000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (279/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,5) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,6,8⟩
def clause : Clause := [[(-1,[34, 68]), (1,[36, 48]), (-1,[38, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (-1,[36, 347]), (1,[37, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 5 0 3 1 6
def clause : Clause := [[(-1,[13, 256]), (-1,[136, 25]), (1,[16, 235]), (-1,[36, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 5 3 1 6 8
def clause : Clause := [[(-1,[136, 258]), (1,[168, 235]), (-1,[368, 125]), (-1,[138, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 3 4 0 1 7 8
def clause : Clause := [[(-1,[17, 348]), (1,[178, 34]), (-1,[78, 134]), (-1,[18, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 1 0 2 5 6
def clause : Clause := [[(-1,[25, 136]), (-1,[256, 13]), (1,[56, 123]), (-1,[26, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (1,[467, 13]), (-1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (1,[456, 123]), (-1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 2 3 4
def clause : Clause := [[(-1,[23, 468]), (-1,[234, 68]), (1,[34, 268]), (-1,[24, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(-1,[37]), (-1,[78]), (1,[38]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,5,6)
def clause : Clause := [[(1,[235]), (-1,[256]), (-1,[236]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,5,6)
def clause : Clause := [[(1,[245]), (-1,[256]), (-1,[246]), (-1,[456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,5,6,8)
def clause : Clause := [[(-1,[256]), (-1,[268]), (1,[258]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(-1,[137]), (-1,[378]), (1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (8,6,0,2,3) true
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (3,8,4,5,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,8) 7
def clause : Clause := [[(1,[38]), (-1,[37]), (-1,[378]), (-1,[78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,5,8) 6
def clause : Clause := [[(1,[258]), (-1,[256]), (-1,[568]), (-1,[268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 8 3 4 6 7
def clause : Clause := [[(-1,[346, 78]), (1,[467, 38]), (-1,[367, 48]), (-1,[347, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 2 5 0 3 6 8
def clause : Clause := [[(1,[36, 258]), (-1,[368, 25]), (-1,[68, 235]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 2 5 6 8
def clause : Clause := [[(-1,[256, 138]), (1,[568, 123]), (-1,[268, 135]), (-1,[258, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(-1,[256]), (-1,[267]), (1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,6,0,2,3) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,5,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [15, 58, 56], ⟨346, false, (65333/100000)⟩⟩, ⟨.polynomial 1, [9, 45, 40], ⟨356, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [62, 49, 59, 58, 13], ⟨36, true, (120173/1000000)⟩⟩, ⟨.polynomial 3, [63, 30, 0, 37, 2], ⟨37, true, (23179/200000)⟩⟩, ⟨.polynomial 4, [36, 30, 35, 34, 5], ⟨356, true, (184147/1000000)⟩⟩, ⟨.polynomial 5, [64, 23, 54, 37, 5], ⟨15, true, (11851/125000)⟩⟩, ⟨.polynomial 6, [65, 45, 36, 69, 3, 46, 14], ⟨16, true, (18879/200000)⟩⟩, ⟨.polynomial 7, [37, 45, 33, 47, 35, 46, 15], ⟨168, true, (161999/1000000)⟩⟩]
def state0 : List Endpoint := [⟨168, true, (161999/1000000)⟩, ⟨16, true, (18879/200000)⟩, ⟨15, true, (11851/125000)⟩, ⟨356, true, (184147/1000000)⟩, ⟨37, true, (23179/200000)⟩, ⟨36, true, (120173/1000000)⟩, ⟨356, false, (566989/1000000)⟩, ⟨346, false, (65333/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 41, 54, 43, 58, 42, 23], ⟨178, true, (54427/500000)⟩⟩, ⟨.polynomial 9, [72, 39, 48, 68, 70, 41, 16], ⟨56, true, (121759/1000000)⟩⟩, ⟨.polynomial 10, [66, 39, 58, 45, 65, 40, 23], ⟨467, true, (3507/31250)⟩⟩, ⟨.polynomial 11, [67, 39, 58, 46, 65, 41, 24], ⟨468, true, (138433/1000000)⟩⟩, ⟨.polynomial 12, [2, 41, 60, 44, 65, 42, 25], ⟨567, true, (29069/250000)⟩⟩, ⟨.polynomial 13, [3, 41, 60, 45, 65, 43, 26], ⟨568, true, (150591/1000000)⟩⟩, ⟨.polynomial 14, [56, 44, 53, 49, 55, 46, 21], ⟨456, true, (39731/250000)⟩⟩, ⟨.polynomial 15, [80, 3, 60, 62, 79, 41, 30], ⟨268, true, (69497/500000)⟩⟩]
def state1 : List Endpoint := [⟨268, true, (69497/500000)⟩, ⟨456, true, (39731/250000)⟩, ⟨568, true, (150591/1000000)⟩, ⟨567, true, (29069/250000)⟩, ⟨468, true, (138433/1000000)⟩, ⟨467, true, (3507/31250)⟩, ⟨56, true, (121759/1000000)⟩, ⟨178, true, (54427/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 62, 41], ⟨38, true, (60379/200000)⟩⟩, ⟨.polynomial 17, [73, 64, 5], ⟨48, true, (324433/1000000)⟩⟩, ⟨.polynomial 18, [8, 66, 5], ⟨57, true, (66207/200000)⟩⟩, ⟨.polynomial 19, [12, 66, 11], ⟨18, true, (174697/500000)⟩⟩, ⟨.polynomial 20, [64, 59, 15], ⟨235, true, (370147/1000000)⟩⟩, ⟨.polynomial 21, [62, 60, 6], ⟨245, true, (86231/250000)⟩⟩, ⟨.polynomial 22, [61, 6, 8], ⟨258, true, (76517/200000)⟩⟩, ⟨.polynomial 23, [57, 50, 12], ⟨346, true, (18639/62500)⟩⟩]
def state2 : List Endpoint := [⟨346, true, (18639/62500)⟩, ⟨258, true, (76517/200000)⟩, ⟨245, true, (86231/250000)⟩, ⟨235, true, (370147/1000000)⟩, ⟨18, true, (174697/500000)⟩, ⟨57, true, (66207/200000)⟩, ⟨48, true, (324433/1000000)⟩, ⟨38, true, (60379/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [53, 49, 15], ⟨138, true, (147427/500000)⟩⟩, ⟨.polynomial 25, [51, 31], ⟨268, true, (80399/500000)⟩⟩, ⟨.polynomial 26, [52, 24], ⟨358, true, (62183/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [41, 22, 17, 24, 9, 60, 50], ⟨468, true, (70811/500000)⟩⟩, ⟨.barycentric ⟨(0,3,8), 7, 0,5, false⟩, [40, 53, 74, 24, 42, 38], ⟨57, false, (367437/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,3, false⟩, [40, 1, 76, 85, 89, 12], ⟨36, true, (123/1000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [1, 17, 78, 20, 95, 9, 73], ⟨236, true, (128073/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,8, true⟩, [38, 61, 68, 0, 8, 4, 50], ⟨568, true, (170163/1000000)⟩⟩]
def state3 : List Endpoint := [⟨568, true, (170163/1000000)⟩, ⟨236, true, (128073/1000000)⟩, ⟨36, true, (123/1000)⟩, ⟨57, false, (367437/500000)⟩, ⟨468, true, (70811/500000)⟩, ⟨358, true, (62183/500000)⟩, ⟨268, true, (80399/500000)⟩, ⟨138, true, (147427/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨568, true, (170163/1000000)⟩, ⟨236, true, (128073/1000000)⟩, ⟨36, true, (123/1000)⟩, ⟨57, false, (367437/500000)⟩, ⟨468, true, (70811/500000)⟩, ⟨358, true, (62183/500000)⟩, ⟨268, true, (80399/500000)⟩, ⟨138, true, (147427/500000)⟩, ⟨346, true, (18639/62500)⟩, ⟨245, true, (86231/250000)⟩, ⟨18, true, (174697/500000)⟩, ⟨57, true, (66207/200000)⟩, ⟨456, true, (39731/250000)⟩, ⟨467, true, (3507/31250)⟩, ⟨168, true, (161999/1000000)⟩, ⟨15, true, (11851/125000)⟩, ⟨356, true, (184147/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 17, 21, 24, 26, 27, 32, 33, 34, 35, 36, 37, 39, 40, 41, 44, 45, 47, 48, 49, 50, 52, 53, 54, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 71, 72, 73, 75, 77, 78, 79, 80, 81, 88, 92, 93, 94, 95, 97] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,5), 6, 3,4, true⟩, [22, 12, 46, 48, 25, 19], ⟨346, false, (279829/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 6, 4,1, true⟩, [23, 13, 47, 49, 22, 36], ⟨146, false, (77947/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [22, 2, 8, 48, 60, 17, 12], ⟨16, true, (24351/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [23, 3, 9, 49, 27, 8], ⟨356, false, (511519/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,3, false⟩, [3, 17, 42, 47, 60, 6], ⟨37, true, (135763/1000000)⟩⟩, ⟨.polynomial 27, [7, 2, 45], ⟨13, true, (67551/200000)⟩⟩, ⟨.polynomial 28, [1, 57, 42], ⟨38, true, (321763/1000000)⟩⟩, ⟨.polynomial 29, [62, 59, 11], ⟨48, true, (163811/500000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (163811/500000)⟩, ⟨38, true, (321763/1000000)⟩, ⟨13, true, (67551/200000)⟩, ⟨37, true, (135763/1000000)⟩, ⟨356, false, (511519/1000000)⟩, ⟨16, true, (24351/200000)⟩, ⟨146, false, (77947/125000)⟩, ⟨346, false, (279829/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 30, [5, 61, 38], ⟨17, true, (61551/200000)⟩⟩, ⟨.polynomial 31, [6, 61, 23], ⟨18, true, (188377/500000)⟩⟩, ⟨.polynomial 1, [11, 56, 26], ⟨235, true, (20261/50000)⟩⟩, ⟨.polynomial 32, [57, 17, 11], ⟨258, true, (423961/1000000)⟩⟩, ⟨.polynomial 4, [53, 49, 17, 52, 30], ⟨356, true, (94187/500000)⟩⟩, ⟨.polynomial 5, [7, 44, 67, 54, 30], ⟨15, true, (102727/1000000)⟩⟩, ⟨.polynomial 33, [22, 65, 52, 6, 57, 66, 40], ⟨467, true, (29037/250000)⟩⟩, ⟨.polynomial 34, [52, 74, 67, 4, 8, 61, 35], ⟨36, true, (133959/1000000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (133959/1000000)⟩, ⟨467, true, (29037/250000)⟩, ⟨15, true, (102727/1000000)⟩, ⟨356, true, (94187/500000)⟩, ⟨258, true, (423961/1000000)⟩, ⟨235, true, (20261/50000)⟩, ⟨18, true, (188377/500000)⟩, ⟨17, true, (61551/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 7, [56, 4, 53, 63, 23, 62, 40], ⟨168, true, (181861/1000000)⟩⟩, ⟨.polynomial 8, [8, 59, 68, 61, 7, 60, 45], ⟨178, true, (15359/125000)⟩⟩, ⟨.polynomial 9, [77, 58, 64, 12, 75, 59, 41], ⟨56, true, (130039/1000000)⟩⟩, ⟨.polynomial 11, [74, 26, 71, 63, 11, 59, 46], ⟨468, true, (147519/1000000)⟩⟩, ⟨.polynomial 12, [1, 59, 73, 61, 31, 60, 47], ⟨567, true, (4991/40000)⟩⟩, ⟨.polynomial 14, [30, 61, 67, 65, 69, 62, 44], ⟨456, true, (84107/500000)⟩⟩, ⟨.polynomial 35, [68, 29, 28, 63, 10, 62, 45], ⟨568, true, (204693/1000000)⟩⟩, ⟨.polynomial 17, [78, 75, 3], ⟨48, true, (333519/1000000)⟩⟩]
def state6 : List Endpoint := [⟨48, true, (333519/1000000)⟩, ⟨568, true, (204693/1000000)⟩, ⟨456, true, (84107/500000)⟩, ⟨567, true, (4991/40000)⟩, ⟨468, true, (147519/1000000)⟩, ⟨56, true, (130039/1000000)⟩, ⟨178, true, (15359/125000)⟩, ⟨168, true, (181861/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 18, [5, 77, 3], ⟨57, true, (173907/500000)⟩⟩, ⟨.polynomial 19, [22, 77, 8], ⟨18, true, (49577/125000)⟩⟩, ⟨.polynomial 20, [27, 72, 13], ⟨235, true, (409447/1000000)⟩⟩, ⟨.polynomial 21, [75, 73, 5], ⟨245, true, (177107/500000)⟩⟩, ⟨.polynomial 22, [74, 34, 5], ⟨258, true, (458491/1000000)⟩⟩, ⟨.polynomial 23, [72, 67, 14], ⟨346, true, (75537/250000)⟩⟩, ⟨.polynomial 24, [69, 66, 12], ⟨138, true, (38609/125000)⟩⟩, ⟨.polynomial 26, [68, 27], ⟨358, true, (69747/500000)⟩⟩]
def state7 : List Endpoint := [⟨358, true, (69747/500000)⟩, ⟨138, true, (38609/125000)⟩, ⟨346, true, (75537/250000)⟩, ⟨258, true, (458491/1000000)⟩, ⟨245, true, (177107/500000)⟩, ⟨235, true, (409447/1000000)⟩, ⟨18, true, (49577/125000)⟩, ⟨57, true, (173907/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨358, true, (69747/500000)⟩, ⟨138, true, (38609/125000)⟩, ⟨346, true, (75537/250000)⟩, ⟨258, true, (458491/1000000)⟩, ⟨245, true, (177107/500000)⟩, ⟨235, true, (409447/1000000)⟩, ⟨18, true, (49577/125000)⟩, ⟨57, true, (173907/500000)⟩, ⟨48, true, (333519/1000000)⟩, ⟨568, true, (204693/1000000)⟩, ⟨567, true, (4991/40000)⟩, ⟨56, true, (130039/1000000)⟩, ⟨168, true, (181861/1000000)⟩, ⟨36, true, (133959/1000000)⟩, ⟨467, true, (29037/250000)⟩, ⟨15, true, (102727/1000000)⟩, ⟨356, true, (94187/500000)⟩, ⟨146, false, (77947/125000)⟩, ⟨346, false, (279829/500000)⟩, ⟨57, false, (367437/500000)⟩, ⟨268, true, (80399/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 15, 16, 17, 18, 19, 30, 31, 35, 38, 49, 50, 52, 53, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [19, 10, 53, 11, 60, 5, 49], ⟨236, true, (133047/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [24, 10, 21, 47, 59, 16, 7], ⟨16, true, (16063/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [25, 11, 22, 48, 28, 2], ⟨356, false, (254921/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,3, false⟩, [21, 17, 41, 46, 59, 16], ⟨37, true, (8599/62500)⟩⟩, ⟨.polynomial 27, [17, 2, 44], ⟨13, true, (355463/1000000)⟩⟩, ⟨.polynomial 28, [1, 56, 41], ⟨38, true, (5056/15625)⟩⟩, ⟨.polynomial 30, [4, 59, 37], ⟨17, true, (39313/125000)⟩⟩, ⟨.polynomial 31, [5, 59, 19], ⟨18, true, (80673/200000)⟩⟩]
def state8 : List Endpoint := [⟨18, true, (80673/200000)⟩, ⟨17, true, (39313/125000)⟩, ⟨38, true, (5056/15625)⟩, ⟨13, true, (355463/1000000)⟩, ⟨37, true, (8599/62500)⟩, ⟨356, false, (254921/500000)⟩, ⟨16, true, (16063/125000)⟩, ⟨236, true, (133047/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 1, [7, 54, 24], ⟨235, true, (414421/1000000)⟩⟩, ⟨.polynomial 4, [50, 46, 9, 49, 31], ⟨356, true, (190413/1000000)⟩⟩, ⟨.polynomial 5, [5, 42, 64, 51, 31], ⟨15, true, (52557/500000)⟩⟩, ⟨.polynomial 33, [13, 62, 49, 19, 54, 63, 38], ⟨467, true, (58867/500000)⟩⟩, ⟨.polynomial 34, [49, 71, 64, 3, 6, 58, 35], ⟨36, true, (135181/1000000)⟩⟩, ⟨.polynomial 7, [53, 16, 50, 60, 14, 59, 39], ⟨168, true, (187857/1000000)⟩⟩, ⟨.polynomial 8, [7, 56, 65, 58, 6, 57, 43], ⟨178, true, (15821/125000)⟩⟩, ⟨.polynomial 9, [74, 55, 61, 10, 72, 56, 40], ⟨56, true, (66267/500000)⟩⟩]
def state9 : List Endpoint := [⟨56, true, (66267/500000)⟩, ⟨178, true, (15821/125000)⟩, ⟨168, true, (187857/1000000)⟩, ⟨36, true, (135181/1000000)⟩, ⟨467, true, (58867/500000)⟩, ⟨15, true, (52557/500000)⟩, ⟨356, true, (190413/1000000)⟩, ⟨235, true, (414421/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 11, [71, 17, 68, 60, 24, 56, 44], ⟨468, true, (6013/40000)⟩⟩, ⟨.polynomial 12, [1, 56, 70, 58, 24, 57, 45], ⟨567, true, (127491/1000000)⟩⟩, ⟨.polynomial 14, [22, 58, 64, 62, 66, 59, 43], ⟨456, true, (169523/1000000)⟩⟩, ⟨.polynomial 35, [65, 20, 39, 60, 22, 59, 44], ⟨568, true, (105767/500000)⟩⟩, ⟨.polynomial 17, [75, 72, 3], ⟨48, true, (13453/40000)⟩⟩, ⟨.polynomial 18, [5, 74, 3], ⟨57, true, (14121/40000)⟩⟩, ⟨.polynomial 19, [20, 74, 8], ⟨18, true, (409361/1000000)⟩⟩, ⟨.polynomial 20, [22, 69, 13], ⟨235, true, (20823/50000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (20823/50000)⟩, ⟨18, true, (409361/1000000)⟩, ⟨57, true, (14121/40000)⟩, ⟨48, true, (13453/40000)⟩, ⟨568, true, (105767/500000)⟩, ⟨456, true, (169523/1000000)⟩, ⟨567, true, (127491/1000000)⟩, ⟨468, true, (6013/40000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 21, [72, 70, 5], ⟨245, true, (355523/1000000)⟩⟩, ⟨.polynomial 22, [71, 45, 5], ⟨258, true, (116333/250000)⟩⟩, ⟨.polynomial 23, [69, 64, 14], ⟨346, true, (151867/500000)⟩⟩, ⟨.polynomial 24, [66, 63, 12], ⟨138, true, (39071/125000)⟩⟩, ⟨.polynomial 26, [65, 25], ⟨358, true, (8747/62500)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [48, 11, 82, 13, 89, 5, 78], ⟨236, true, (66967/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [53, 10, 50, 76, 88, 19, 7], ⟨16, true, (65187/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 3,5, true⟩, [54, 11, 51, 77, 57, 2], ⟨356, false, (15931/31250)⟩⟩]
def state11 : List Endpoint := [⟨356, false, (15931/31250)⟩, ⟨16, true, (65187/500000)⟩, ⟨236, true, (66967/500000)⟩, ⟨358, true, (8747/62500)⟩, ⟨138, true, (39071/125000)⟩, ⟨346, true, (151867/500000)⟩, ⟨258, true, (116333/250000)⟩, ⟨245, true, (355523/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨356, false, (15931/31250)⟩, ⟨16, true, (65187/500000)⟩, ⟨236, true, (66967/500000)⟩, ⟨358, true, (8747/62500)⟩, ⟨138, true, (39071/125000)⟩, ⟨346, true, (151867/500000)⟩, ⟨258, true, (116333/250000)⟩, ⟨245, true, (355523/1000000)⟩, ⟨57, true, (14121/40000)⟩, ⟨48, true, (13453/40000)⟩, ⟨168, true, (187857/1000000)⟩, ⟨36, true, (135181/1000000)⟩, ⟨467, true, (58867/500000)⟩, ⟨356, true, (190413/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨346, false, (279829/500000)⟩, ⟨57, false, (367437/500000)⟩, ⟨268, true, (80399/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 18, 19, 20, 22, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,6), 7, 0,3, false⟩, [15, 12, 35, 40, 53, 11], ⟨37, true, (137787/1000000)⟩⟩, ⟨.polynomial 27, [12, 2, 38], ⟨13, true, (71711/200000)⟩⟩, ⟨.polynomial 28, [1, 50, 35], ⟨38, true, (323787/1000000)⟩⟩, ⟨.polynomial 30, [4, 53, 31], ⟨17, true, (158187/500000)⟩⟩, ⟨.polynomial 31, [5, 53, 14], ⟨18, true, (411231/1000000)⟩⟩, ⟨.polynomial 1, [7, 48, 18], ⟨235, true, (417347/1000000)⟩⟩, ⟨.polynomial 4, [44, 40, 9, 43, 25], ⟨356, true, (7619/40000)⟩⟩, ⟨.polynomial 5, [5, 36, 58, 45, 25], ⟨15, true, (105531/1000000)⟩⟩]
def state12 : List Endpoint := [⟨15, true, (105531/1000000)⟩, ⟨356, true, (7619/40000)⟩, ⟨235, true, (417347/1000000)⟩, ⟨18, true, (411231/1000000)⟩, ⟨17, true, (158187/500000)⟩, ⟨38, true, (323787/1000000)⟩, ⟨13, true, (71711/200000)⟩, ⟨37, true, (137787/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 33, [13, 56, 43, 17, 48, 57, 32], ⟨467, true, (29611/250000)⟩⟩, ⟨.polynomial 34, [43, 65, 58, 3, 6, 52, 29], ⟨36, true, (135527/1000000)⟩⟩, ⟨.polynomial 7, [47, 16, 44, 54, 14, 53, 33], ⟨168, true, (189159/1000000)⟩⟩, ⟨.polynomial 8, [7, 50, 59, 52, 6, 51, 37], ⟨178, true, (127647/1000000)⟩⟩, ⟨.polynomial 9, [68, 49, 55, 10, 66, 50, 34], ⟨56, true, (13297/100000)⟩⟩, ⟨.polynomial 11, [65, 17, 62, 54, 22, 50, 38], ⟨468, true, (151241/1000000)⟩⟩, ⟨.polynomial 12, [1, 50, 64, 52, 22, 51, 39], ⟨567, true, (128287/1000000)⟩⟩, ⟨.polynomial 14, [22, 52, 58, 56, 60, 53, 37], ⟨456, true, (169707/1000000)⟩⟩]
def state13 : List Endpoint := [⟨456, true, (169707/1000000)⟩, ⟨567, true, (128287/1000000)⟩, ⟨468, true, (151241/1000000)⟩, ⟨56, true, (13297/100000)⟩, ⟨178, true, (127647/1000000)⟩, ⟨168, true, (189159/1000000)⟩, ⟨36, true, (135527/1000000)⟩, ⟨467, true, (29611/250000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 35, [59, 20, 33, 54, 22, 53, 38], ⟨568, true, (106509/500000)⟩⟩, ⟨.polynomial 17, [69, 66, 3], ⟨48, true, (337241/1000000)⟩⟩, ⟨.polynomial 18, [5, 68, 3], ⟨57, true, (354257/1000000)⟩⟩, ⟨.polynomial 19, [20, 68, 8], ⟨18, true, (412533/1000000)⟩⟩, ⟨.polynomial 20, [22, 63, 13], ⟨235, true, (417409/1000000)⟩⟩, ⟨.polynomial 21, [66, 64, 5], ⟨245, true, (355707/1000000)⟩⟩, ⟨.polynomial 22, [65, 39, 5], ⟨258, true, (7294/15625)⟩⟩, ⟨.polynomial 23, [63, 58, 14], ⟨346, true, (76111/250000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (76111/250000)⟩, ⟨258, true, (7294/15625)⟩, ⟨245, true, (355707/1000000)⟩, ⟨235, true, (417409/1000000)⟩, ⟨18, true, (412533/1000000)⟩, ⟨57, true, (354257/1000000)⟩, ⟨48, true, (337241/1000000)⟩, ⟨568, true, (106509/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 24, [60, 57, 12], ⟨138, true, (313647/1000000)⟩⟩, ⟨.polynomial 26, [59, 25], ⟨358, true, (27993/200000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [42, 11, 76, 13, 83, 5, 72], ⟨236, true, (67027/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [47, 10, 44, 70, 82, 19, 7], ⟨16, true, (26161/200000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,3, false⟩, [43, 19, 63, 68, 81, 18], ⟨37, true, (34461/250000)⟩⟩, ⟨.polynomial 27, [19, 1, 66], ⟨13, true, (89833/250000)⟩⟩, ⟨.polynomial 28, [1, 78, 63], ⟨38, true, (80961/250000)⟩⟩, ⟨.polynomial 30, [3, 81, 59], ⟨17, true, (63361/200000)⟩⟩]
def state15 : List Endpoint := [⟨17, true, (63361/200000)⟩, ⟨38, true, (80961/250000)⟩, ⟨13, true, (89833/250000)⟩, ⟨37, true, (34461/250000)⟩, ⟨16, true, (26161/200000)⟩, ⟨236, true, (67027/500000)⟩, ⟨358, true, (27993/200000)⟩, ⟨138, true, (313647/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨17, true, (63361/200000)⟩, ⟨38, true, (80961/250000)⟩, ⟨13, true, (89833/250000)⟩, ⟨16, true, (26161/200000)⟩, ⟨236, true, (67027/500000)⟩, ⟨358, true, (27993/200000)⟩, ⟨138, true, (313647/1000000)⟩, ⟨346, true, (76111/250000)⟩, ⟨258, true, (7294/15625)⟩, ⟨245, true, (355707/1000000)⟩, ⟨57, true, (354257/1000000)⟩, ⟨48, true, (337241/1000000)⟩, ⟨168, true, (189159/1000000)⟩, ⟨356, true, (7619/40000)⟩, ⟨146, false, (77947/125000)⟩, ⟨346, false, (279829/500000)⟩, ⟨57, false, (367437/500000)⟩, ⟨268, true, (80399/500000)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 13, 14, 21, 25, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 31, [3, 49, 12], ⟨18, true, (103241/250000)⟩⟩, ⟨.polynomial 1, [5, 44, 14], ⟨235, true, (417529/1000000)⟩⟩, ⟨.polynomial 4, [40, 36, 7, 39, 21], ⟨356, true, (190477/1000000)⟩⟩, ⟨.polynomial 5, [5, 32, 54, 41, 21], ⟨15, true, (21127/200000)⟩⟩, ⟨.polynomial 33, [11, 52, 39, 15, 44, 53, 28], ⟨467, true, (118707/1000000)⟩⟩, ⟨.polynomial 34, [39, 61, 54, 3, 6, 48, 25], ⟨36, true, (67777/500000)⟩⟩, ⟨.polynomial 7, [43, 14, 40, 50, 12, 49, 29], ⟨168, true, (7579/40000)⟩⟩, ⟨.polynomial 8, [7, 46, 55, 48, 6, 47, 33], ⟨178, true, (127887/1000000)⟩⟩]
def state16 : List Endpoint := [⟨178, true, (127887/1000000)⟩, ⟨168, true, (7579/40000)⟩, ⟨36, true, (67777/500000)⟩, ⟨467, true, (118707/1000000)⟩, ⟨15, true, (21127/200000)⟩, ⟨356, true, (190477/1000000)⟩, ⟨235, true, (417529/1000000)⟩, ⟨18, true, (103241/250000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 9, [64, 45, 51, 10, 62, 46, 30], ⟨56, true, (133079/1000000)⟩⟩, ⟨.polynomial 11, [61, 15, 58, 50, 20, 46, 34], ⟨468, true, (75761/500000)⟩⟩, ⟨.polynomial 12, [1, 46, 60, 48, 20, 47, 35], ⟨567, true, (32119/250000)⟩⟩, ⟨.polynomial 14, [20, 48, 54, 52, 56, 49, 33], ⟨456, true, (169733/1000000)⟩⟩, ⟨.polynomial 35, [55, 18, 29, 50, 20, 49, 34], ⟨568, true, (10669/50000)⟩⟩, ⟨.polynomial 17, [65, 62, 3], ⟨48, true, (168761/500000)⟩⟩, ⟨.polynomial 18, [5, 64, 3], ⟨57, true, (70911/200000)⟩⟩, ⟨.polynomial 19, [18, 64, 8], ⟨18, true, (2583/6250)⟩⟩]
def state17 : List Endpoint := [⟨18, true, (2583/6250)⟩, ⟨57, true, (70911/200000)⟩, ⟨48, true, (168761/500000)⟩, ⟨568, true, (10669/50000)⟩, ⟨456, true, (169733/1000000)⟩, ⟨567, true, (32119/250000)⟩, ⟨468, true, (75761/500000)⟩, ⟨56, true, (133079/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [20, 59, 13], ⟨235, true, (417531/1000000)⟩⟩, ⟨.polynomial 21, [62, 60, 5], ⟨245, true, (355733/1000000)⟩⟩, ⟨.polynomial 22, [61, 35, 5], ⟨258, true, (233589/500000)⟩⟩, ⟨.polynomial 24, [55, 52, 11], ⟨138, true, (313887/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [36, 9, 70, 11, 77, 3, 66], ⟨236, true, (13407/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [41, 8, 38, 64, 76, 17, 5], ⟨16, true, (32727/250000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,3, false⟩, [37, 17, 57, 62, 75, 16], ⟨37, true, (137849/1000000)⟩⟩, ⟨.polynomial 27, [17, 1, 60], ⟨13, true, (179731/500000)⟩⟩]
def state18 : List Endpoint := [⟨13, true, (179731/500000)⟩, ⟨37, true, (137849/1000000)⟩, ⟨16, true, (32727/250000)⟩, ⟨236, true, (13407/100000)⟩, ⟨138, true, (313887/1000000)⟩, ⟨258, true, (233589/500000)⟩, ⟨245, true, (355733/1000000)⟩, ⟨235, true, (417531/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [1, 72, 57], ⟨38, true, (323849/1000000)⟩⟩, ⟨.polynomial 30, [3, 75, 53], ⟨17, true, (79227/250000)⟩⟩, ⟨.polynomial 31, [4, 75, 19], ⟨18, true, (413383/1000000)⟩⟩, ⟨.polynomial 1, [6, 70, 24], ⟨235, true, (417547/1000000)⟩⟩, ⟨.polynomial 5, [4, 57, 79, 66, 46], ⟨15, true, (105653/1000000)⟩⟩, ⟨.polynomial 34, [63, 85, 78, 1, 4, 72, 49], ⟨36, true, (33889/250000)⟩⟩, ⟨.polynomial 7, [67, 11, 64, 74, 10, 73, 53], ⟨168, true, (3791/20000)⟩⟩, ⟨.polynomial 8, [5, 70, 79, 72, 4, 71, 57], ⟨178, true, (15993/125000)⟩⟩]
def state19 : List Endpoint := [⟨178, true, (15993/125000)⟩, ⟨168, true, (3791/20000)⟩, ⟨36, true, (33889/250000)⟩, ⟨15, true, (105653/1000000)⟩, ⟨235, true, (417547/1000000)⟩, ⟨18, true, (413383/1000000)⟩, ⟨17, true, (79227/250000)⟩, ⟨38, true, (323849/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨178, true, (15993/125000)⟩, ⟨168, true, (3791/20000)⟩, ⟨36, true, (33889/250000)⟩, ⟨15, true, (105653/1000000)⟩, ⟨235, true, (417547/1000000)⟩, ⟨38, true, (323849/1000000)⟩, ⟨13, true, (179731/500000)⟩, ⟨37, true, (137849/1000000)⟩, ⟨16, true, (32727/250000)⟩, ⟨138, true, (313887/1000000)⟩, ⟨258, true, (233589/500000)⟩, ⟨245, true, (355733/1000000)⟩, ⟨57, true, (70911/200000)⟩, ⟨48, true, (168761/500000)⟩, ⟨356, true, (190477/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨57, false, (367437/500000)⟩, ⟨268, true, (80399/500000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 7, 8, 9, 10, 12, 13, 14, 17, 18, 29, 46, 48, 49, 50, 52, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 9, [54, 35, 41, 6, 52, 36, 21], ⟨56, true, (133097/1000000)⟩⟩, ⟨.polynomial 11, [51, 10, 48, 40, 14, 36, 24], ⟨468, true, (37899/250000)⟩⟩, ⟨.polynomial 12, [1, 36, 50, 38, 14, 37, 25], ⟨567, true, (128521/1000000)⟩⟩, ⟨.polynomial 14, [14, 38, 44, 42, 46, 39, 24], ⟨456, true, (169737/1000000)⟩⟩, ⟨.polynomial 35, [45, 13, 21, 40, 14, 39, 25], ⟨568, true, (26683/125000)⟩⟩, ⟨.polynomial 17, [55, 52, 3], ⟨48, true, (84399/250000)⟩⟩, ⟨.polynomial 18, [5, 54, 3], ⟨57, true, (177309/500000)⟩⟩, ⟨.polynomial 19, [15, 54, 8], ⟨18, true, (206729/500000)⟩⟩]
def state20 : List Endpoint := [⟨18, true, (206729/500000)⟩, ⟨57, true, (177309/500000)⟩, ⟨48, true, (84399/250000)⟩, ⟨568, true, (26683/125000)⟩, ⟨456, true, (169737/1000000)⟩, ⟨567, true, (128521/1000000)⟩, ⟨468, true, (37899/250000)⟩, ⟨56, true, (133097/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 21, [51, 49, 4], ⟨245, true, (355737/1000000)⟩⟩, ⟨.polynomial 22, [50, 26, 4], ⟨258, true, (233631/500000)⟩⟩, ⟨.polynomial 24, [44, 41, 10], ⟨138, true, (39243/125000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 2,3, false⟩, [27, 8, 59, 10, 66, 15, 55], ⟨236, true, (16759/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [31, 7, 29, 53, 65, 15, 4], ⟨16, true, (130931/1000000)⟩⟩, ⟨.polynomial 27, [15, 0, 48], ⟨13, true, (359487/1000000)⟩⟩, ⟨.polynomial 30, [1, 62, 40], ⟨17, true, (316931/1000000)⟩⟩, ⟨.polynomial 31, [2, 62, 16], ⟨18, true, (413481/1000000)⟩⟩]
def state21 : List Endpoint := [⟨18, true, (413481/1000000)⟩, ⟨17, true, (316931/1000000)⟩, ⟨13, true, (359487/1000000)⟩, ⟨16, true, (130931/1000000)⟩, ⟨236, true, (16759/125000)⟩, ⟨138, true, (39243/125000)⟩, ⟨258, true, (233631/500000)⟩, ⟨245, true, (355737/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 1, [4, 57, 30], ⟨235, true, (417549/1000000)⟩⟩, ⟨.polynomial 5, [3, 44, 66, 53, 35], ⟨15, true, (13207/125000)⟩⟩, ⟨.polynomial 34, [50, 72, 65, 1, 23, 59, 37], ⟨36, true, (135557/1000000)⟩⟩, ⟨.polynomial 7, [54, 9, 51, 61, 8, 60, 41], ⟨168, true, (189567/1000000)⟩⟩, ⟨.polynomial 8, [5, 57, 66, 59, 4, 58, 44], ⟨178, true, (63979/500000)⟩⟩, ⟨.polynomial 9, [75, 56, 62, 7, 73, 57, 42], ⟨56, true, (133101/1000000)⟩⟩, ⟨.polynomial 11, [72, 11, 69, 61, 16, 57, 45], ⟨468, true, (75807/500000)⟩⟩, ⟨.polynomial 12, [1, 57, 71, 59, 16, 58, 46], ⟨567, true, (12853/100000)⟩⟩]
def state22 : List Endpoint := [⟨567, true, (12853/100000)⟩, ⟨468, true, (75807/500000)⟩, ⟨56, true, (133101/1000000)⟩, ⟨178, true, (63979/500000)⟩, ⟨168, true, (189567/1000000)⟩, ⟨36, true, (135557/1000000)⟩, ⟨15, true, (13207/125000)⟩, ⟨235, true, (417549/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 14, [15, 59, 65, 63, 67, 60, 45], ⟨456, true, (84869/500000)⟩⟩, ⟨.polynomial 35, [66, 14, 42, 61, 15, 60, 46], ⟨568, true, (53371/250000)⟩⟩, ⟨.polynomial 17, [76, 73, 3], ⟨48, true, (168807/500000)⟩⟩, ⟨.polynomial 18, [5, 75, 3], ⟨57, true, (354631/1000000)⟩⟩, ⟨.polynomial 19, [15, 75, 8], ⟨18, true, (206749/500000)⟩⟩, ⟨.polynomial 21, [72, 70, 4], ⟨245, true, (177869/500000)⟩⟩, ⟨.polynomial 22, [71, 47, 4], ⟨258, true, (233641/500000)⟩⟩, ⟨.polynomial 24, [65, 62, 10], ⟨138, true, (156979/500000)⟩⟩]
def state23 : List Endpoint := [⟨138, true, (156979/500000)⟩, ⟨258, true, (233641/500000)⟩, ⟨245, true, (177869/500000)⟩, ⟨18, true, (206749/500000)⟩, ⟨57, true, (354631/1000000)⟩, ⟨48, true, (168807/500000)⟩, ⟨568, true, (53371/250000)⟩, ⟨456, true, (84869/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨138, true, (156979/500000)⟩, ⟨258, true, (233641/500000)⟩, ⟨245, true, (177869/500000)⟩, ⟨18, true, (206749/500000)⟩, ⟨57, true, (354631/1000000)⟩, ⟨48, true, (168807/500000)⟩, ⟨568, true, (53371/250000)⟩, ⟨168, true, (189567/1000000)⟩, ⟨36, true, (135557/1000000)⟩, ⟨15, true, (13207/125000)⟩, ⟨235, true, (417549/1000000)⟩, ⟨236, true, (16759/125000)⟩, ⟨38, true, (323849/1000000)⟩, ⟨37, true, (137849/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨268, true, (80399/500000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 20, 37, 39, 47, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [17, 6, 15, 39, 50, 9, 3], ⟨16, true, (16367/125000)⟩⟩, ⟨.polynomial 27, [9, 0, 34], ⟨13, true, (359493/1000000)⟩⟩, ⟨.polynomial 30, [1, 47, 26], ⟨17, true, (39617/125000)⟩⟩, ⟨.polynomial 31, [2, 47, 10], ⟨18, true, (413503/1000000)⟩⟩, ⟨.polynomial 5, [2, 29, 50, 38, 20], ⟨15, true, (105657/1000000)⟩⟩, ⟨.polynomial 7, [38, 6, 35, 45, 5, 44, 25], ⟨168, true, (189571/1000000)⟩⟩, ⟨.polynomial 8, [3, 41, 49, 43, 2, 42, 28], ⟨178, true, (127961/1000000)⟩⟩, ⟨.polynomial 9, [58, 40, 46, 5, 56, 41, 26], ⟨56, true, (66551/500000)⟩⟩]
def state24 : List Endpoint := [⟨56, true, (66551/500000)⟩, ⟨178, true, (127961/1000000)⟩, ⟨168, true, (189571/1000000)⟩, ⟨15, true, (105657/1000000)⟩, ⟨18, true, (413503/1000000)⟩, ⟨17, true, (39617/125000)⟩, ⟨13, true, (359493/1000000)⟩, ⟨16, true, (16367/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 11, [55, 8, 52, 45, 13, 41, 29], ⟨468, true, (151619/1000000)⟩⟩, ⟨.polynomial 12, [1, 41, 54, 43, 13, 42, 30], ⟨567, true, (32133/250000)⟩⟩, ⟨.polynomial 35, [49, 10, 25, 44, 11, 43, 29], ⟨568, true, (213489/1000000)⟩⟩, ⟨.polynomial 17, [58, 55, 2], ⟨48, true, (337619/1000000)⟩⟩, ⟨.polynomial 19, [11, 56, 6], ⟨18, true, (413507/1000000)⟩⟩, ⟨.polynomial 36, [52, 51, 3], ⟨257, true, (78633/250000)⟩⟩, ⟨.polynomial 22, [53, 29, 3], ⟨258, true, (467287/1000000)⟩⟩, ⟨.polynomial 24, [47, 44, 8], ⟨138, true, (313961/1000000)⟩⟩]
def state25 : List Endpoint := [⟨138, true, (313961/1000000)⟩, ⟨258, true, (467287/1000000)⟩, ⟨257, true, (78633/250000)⟩, ⟨18, true, (413507/1000000)⟩, ⟨48, true, (337619/1000000)⟩, ⟨568, true, (213489/1000000)⟩, ⟨567, true, (32133/250000)⟩, ⟨468, true, (151619/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [33, 5, 31, 55, 66, 11, 3], ⟨16, true, (130937/1000000)⟩⟩, ⟨.polynomial 7, [50, 2, 47, 57, 1, 56, 37], ⟨168, true, (47393/250000)⟩⟩, ⟨.polynomial 11, [65, 2, 62, 55, 6, 51, 39], ⟨468, true, (7581/50000)⟩⟩, ⟨.polynomial 35, [58, 3, 34, 53, 4, 52, 38], ⟨568, true, (21349/100000)⟩⟩, ⟨.polynomial 17, [67, 64, 1], ⟨48, true, (16881/50000)⟩⟩, ⟨.polynomial 19, [4, 65, 3], ⟨18, true, (413509/1000000)⟩⟩, ⟨.polynomial 22, [61, 37, 2], ⟨258, true, (58411/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 6, 0,1, true⟩, [40, 3, 38, 62, 73, 18, 1], ⟨16, true, (65469/500000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (65469/500000)⟩, ⟨258, true, (58411/125000)⟩, ⟨18, true, (413509/1000000)⟩, ⟨48, true, (16881/50000)⟩, ⟨568, true, (21349/100000)⟩, ⟨468, true, (7581/50000)⟩, ⟨168, true, (47393/250000)⟩, ⟨16, true, (130937/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨16, true, (65469/500000)⟩, ⟨258, true, (58411/125000)⟩, ⟨48, true, (16881/50000)⟩, ⟨468, true, (7581/50000)⟩, ⟨168, true, (47393/250000)⟩, ⟨257, true, (78633/250000)⟩, ⟨245, true, (177869/500000)⟩, ⟨36, true, (135557/1000000)⟩, ⟨235, true, (417549/1000000)⟩, ⟨236, true, (16759/125000)⟩, ⟨38, true, (323849/1000000)⟩, ⟨37, true, (137849/1000000)⟩, ⟨146, false, (77947/125000)⟩, ⟨268, true, (80399/500000)⟩, ⟨124, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨237, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 3, 5, 6, 10, 26, 32, 34, 35, 36, 37, 38, 39, 42, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 57, 59, 60, 61, 63, 65, 66, 67, 68, 69, 70, 72, 74, 76] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 27, [7, 0, 25], ⟨13, true, (71899/200000)⟩⟩, ⟨.polynomial 30, [1, 35, 18], ⟨17, true, (158469/500000)⟩⟩, ⟨.polynomial 31, [2, 35, 6], ⟨18, true, (41351/100000)⟩⟩, ⟨.polynomial 8, [1, 29, 35, 31, 0, 30, 18], ⟨178, true, (63981/500000)⟩⟩]
def state27 : List Endpoint := [⟨178, true, (63981/500000)⟩, ⟨18, true, (41351/100000)⟩, ⟨17, true, (158469/500000)⟩, ⟨13, true, (71899/200000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-71899/200000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-16881/50000),[])]
def factor3 : Polynomial := [(1,[5, 10]), (-1,[0, 10]), ((-41351/100000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-279/1000),[])]
def factor5 : Polynomial := [(1,[2]), (-1,[1]), ((-417549/1000000),[])]
def factor6 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-58411/125000),[])]
def factor7 : Polynomial := [((322131/500000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-16759/125000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-7581/50000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-65469/500000),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-135557/1000000),[])]
def factor16 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-158469/500000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10]), ((-63981/500000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor22 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-78633/250000),[])]
def factor24 : Polynomial := [(1,[5]),(-1,[3])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[8]), (-1,[6]), ((-62/251),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (2,3,4,5) [6, 7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[2, 3]), ((32/125),[]), (-1,[1]), (-1,[3, 4])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (2,3,8,5) [6, 7] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 11]), (-1,[4, 11]), (1,[10]), (-1,[1]), ((-93/125),[])]
namespace CoordinateRelation33
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation33
def factor33 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation34
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (36372961/25000000)
end CoordinateRelation34
def factor34 : Polynomial := [((-3629613211/6275000000),[1, 13]), ((220/251),[5, 12]), ((3629613211/6275000000),[1, 5]), ((-36372961/25000000),[5]), ((36372961/25000000),[13]), ((-36372961/25000000),[3, 12])]
namespace CoordinateRelation35
def terms : SignedPoly := earSupportTerms (1,6,3,8,4) true (323761/250000)
end CoordinateRelation35
def factor35 : Polynomial := [((-77947/125000),[11]), ((167867/250000),[5, 10]), ((-167867/250000),[5]), ((77947/125000),[3, 10]), ((323761/250000),[7]), ((-323761/250000),[3, 6]), ((323761/250000),[6, 11]), ((-323761/250000),[7, 10])]
def factor36 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-323849/1000000),[])]
def factor39 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-93/1000),[])]
def factor43 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-80399/500000),[])]
def factor44 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor45 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-279/1000),[])]
def factor46 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8]), ((-137849/1000000),[])]
def factor48 : Polynomial := [(-1,[6, 9]), (1,[2, 9]), (1,[7, 8]), (-1,[2, 7]), ((-93/1000),[])]
def factor49 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor50 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (71899/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((71899/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (16881/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((16881/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨18, true, (41351/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,8) false hs (by decide) (by decide +kernel)
    change (((41351/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨235, true, (417549/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((417549/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (58411/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((58411/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (177869/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((177869/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (16759/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((16759/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (7581/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((7581/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (65469/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((65469/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (135557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((135557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (158469/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((158469/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (63981/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) true hs (by decide) (by decide +kernel)
    change (((63981/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (78633/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((78633/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.ha_separation.1 (Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel))
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,4,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation31.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation31.rel.index facts true).getD [] = (CoordinateRelation31.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation31.rel.terms) hs (by decide +kernel) hr
    unfold factor31
    norm_num [CoordinateRelation31.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (2,3,8,5) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation32.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation32.rel.index facts true).getD [] = (CoordinateRelation32.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.rel.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation33.terms (by simpa [CoordinateRelation33.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 2 4 5 9 1 true (1491/2500) (3049/10000) (3049/10000) (36372961/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (1491/2500) (177869/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨245, true, (177869/500000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.terms) hs (by decide +kernel) hr
    have hU := hb (⟨124, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,4,1)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (2,1,9)) :=
      Bracket.read_sound (b := (2,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (2,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor34
    norm_num [CoordinateRelation34.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 1 6 3 8 4 true (3049/10000) (2641/5000) (3049/10000) (323761/250000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,6,3) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨136, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (6,3,8) true (2641/5000) (279/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (279/1000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (77947/125000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((77947/125000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (4,1,8)) :=
      Bracket.read_sound (b := (4,1,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (4,1,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor35
    norm_num [CoordinateRelation35.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (323849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((323849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (80399/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((80399/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := hb (⟨368, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨37, true, (137849/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,7) true hs (by decide) (by decide +kernel)
    change (((137849/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,7)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((65639/500000),(3663/25000)), ((5123/40000),(4699/25000)), ((760353/1000000),(97231/125000)), ((101163/125000),(419933/500000)), ((726721/1000000),(97231/125000)), ((92659/125000),(857411/1000000)), ((379661/1000000),(415271/1000000)), ((333439/1000000),(171909/500000)), ((39167/62500),(773521/1000000)), ((202753/1000000),(314493/1000000)), ((95151/100000),1), ((210617/500000),(44857/100000)), ((5123/40000),(290161/1000000)), ((881009/1000000),1)]

def box0 : Box := [((31/251),(92597/200000)), ((31/251),(31657/55000)), ((29839/62500),(220/251)), ((355343/500000),(220/251)), ((23343/55000),(220/251)), ((107403/200000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((274579/500000),1), ((31/251),(4311/8000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,0,false,(466343/1000000)⟩, ⟨1,2,true,(29839/62500)⟩, ⟨1,5,true,(533657/1000000)⟩, ⟨2,11,false,(4311/8000)⟩, ⟨3,0,false,(92597/200000)⟩, ⟨3,5,true,(107403/200000)⟩, ⟨3,10,true,(274579/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(92597/200000)), ((31/251),(229473/500000)), ((270527/500000),(220/251)), ((355343/500000),(220/251)), ((23343/55000),(428129/500000)), ((107403/200000),(436541/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((177957/250000),1), ((31/251),(4311/8000)), ((31/251),(31657/55000)), ((81433/125000),1)]
def cutGroup1 : List Cut := [⟨4,1,false,(558181/1000000)⟩, ⟨5,1,false,(229473/500000)⟩, ⟨5,2,true,(270527/500000)⟩, ⟨6,10,true,(313979/500000)⟩, ⟨7,4,false,(428129/500000)⟩, ⟨8,10,true,(177957/250000)⟩, ⟨9,13,true,(81433/125000)⟩, ⟨10,5,false,(436541/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(92597/200000)), ((31/251),(229473/500000)), ((270527/500000),(220/251)), ((355343/500000),(220/251)), ((23343/55000),(428129/500000)), ((107403/200000),(436541/500000)), ((87341/500000),(295613/500000)), ((38971/200000),(37061/62500)), ((422823/1000000),(220/251)), ((31/251),(220/251)), ((177957/250000),1), ((31/251),(4311/8000)), ((31/251),(31657/55000)), ((712407/1000000),1)]
def cutGroup2 : List Cut := [⟨10,13,true,(712407/1000000)⟩, ⟨11,7,true,(178053/1000000)⟩, ⟨12,6,false,(823157/1000000)⟩, ⟨13,6,true,(87341/500000)⟩, ⟨14,6,false,(295613/500000)⟩, ⟨14,7,false,(37061/62500)⟩, ⟨15,7,true,(38971/200000)⟩, ⟨16,8,true,(422823/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(92597/200000)), ((31/251),(229473/500000)), ((270527/500000),(220/251)), ((355343/500000),(436541/500000)), ((23343/55000),(428129/500000)), ((107403/200000),(436541/500000)), ((27917/100000),(295613/500000)), ((43301/200000),(37061/62500)), ((237601/500000),(220/251)), ((31/251),(504313/1000000)), ((177957/250000),1), ((31/251),(4311/8000)), ((31/251),(31657/55000)), ((712407/1000000),1)]
def cutGroup3 : List Cut := [⟨17,9,false,(60381/100000)⟩, ⟨18,7,true,(208247/1000000)⟩, ⟨19,9,false,(4471/8000)⟩, ⟨20,9,false,(504313/1000000)⟩, ⟨21,6,true,(27917/100000)⟩, ⟨22,7,true,(43301/200000)⟩, ⟨23,8,true,(237601/500000)⟩, ⟨24,3,false,(436541/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(92597/200000)), ((12407/100000),(229473/500000)), ((270527/500000),(87593/100000)), ((355343/500000),(428129/500000)), ((111239/250000),(428129/500000)), ((355343/500000),(436541/500000)), ((27917/100000),(295613/500000)), ((43301/200000),(37061/62500)), ((526181/1000000),(220/251)), ((31/251),(504313/1000000)), ((177957/250000),1), ((31/251),(4311/8000)), ((12407/100000),(66851/125000)), ((712407/1000000),1)]
def cutGroup4 : List Cut := [⟨24,5,true,(355343/500000)⟩, ⟨25,2,false,(87593/100000)⟩, ⟨26,4,true,(111239/250000)⟩, ⟨26,12,false,(66851/125000)⟩, ⟨27,12,true,(12407/100000)⟩, ⟨28,1,true,(12407/100000)⟩, ⟨29,8,true,(526181/1000000)⟩, ⟨30,3,false,(428129/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123693/1000000),(92597/200000)), ((12407/100000),(172523/500000)), ((355343/500000),(87593/100000)), ((355343/500000),(428129/500000)), ((355343/500000),(428129/500000)), ((355343/500000),(436541/500000)), ((27917/100000),(48151/100000)), ((43301/200000),(37061/62500)), ((526181/1000000),(220/251)), ((31/251),(504313/1000000)), ((48689/62500),1), ((31/251),(4311/8000)), ((12407/100000),(66851/125000)), ((18689/25000),1)]
def cutGroup5 : List Cut := [⟨30,4,true,(355343/500000)⟩, ⟨31,1,false,(99373/250000)⟩, ⟨32,1,false,(172523/500000)⟩, ⟨32,10,true,(48689/62500)⟩, ⟨33,2,true,(355343/500000)⟩, ⟨34,13,true,(18689/25000)⟩, ⟨35,6,false,(48151/100000)⟩, ⟨36,0,true,(123693/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123693/1000000),(114893/250000)), ((124101/1000000),(172523/500000)), ((355343/500000),(87593/100000)), ((726721/1000000),(428129/500000)), ((355343/500000),(419933/500000)), ((355343/500000),(436541/500000)), ((27917/100000),(48151/100000)), ((43301/200000),(37061/62500)), ((526181/1000000),(220/251)), ((31/251),(504313/1000000)), ((48689/62500),1), ((267207/1000000),(259319/500000)), ((124101/1000000),(66851/125000)), ((18689/25000),1)]
def cutGroup6 : List Cut := [⟨37,1,true,(124101/1000000)⟩, ⟨38,11,true,(267207/1000000)⟩, ⟨0,3,true,(726721/1000000)⟩, ⟨1,0,false,(462667/1000000)⟩, ⟨2,11,false,(259319/500000)⟩, ⟨3,0,false,(114893/250000)⟩, ⟨39,12,true,(124101/1000000)⟩, ⟨7,4,false,(419933/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123693/1000000),(114893/250000)), ((124101/1000000),(172523/500000)), ((355343/500000),(842119/1000000)), ((726721/1000000),(428129/500000)), ((355343/500000),(419933/500000)), ((355343/500000),(87007/100000)), ((27917/100000),(48151/100000)), ((43301/200000),(471199/1000000)), ((526181/1000000),(220/251)), ((129523/1000000),(504313/1000000)), ((454791/500000),1), ((267207/1000000),(259319/500000)), ((124101/1000000),(32401/62500)), ((864167/1000000),1)]
def cutGroup7 : List Cut := [⟨8,2,false,(842119/1000000)⟩, ⟨8,10,true,(454791/500000)⟩, ⟨9,13,true,(32227/40000)⟩, ⟨10,5,false,(87007/100000)⟩, ⟨10,12,false,(32401/62500)⟩, ⟨10,13,true,(864167/1000000)⟩, ⟨14,7,false,(471199/1000000)⟩, ⟨40,9,true,(129523/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((123693/1000000),(114893/250000)), ((124101/1000000),(287781/1000000)), ((355343/500000),(842119/1000000)), ((726721/1000000),(428129/500000)), ((355343/500000),(419933/500000)), ((355343/500000),(87007/100000)), ((22301/62500),(48151/100000)), ((25167/100000),(11269/25000)), ((526181/1000000),(165299/200000)), ((129523/1000000),(189101/500000)), ((454791/500000),1), ((267207/1000000),(259319/500000)), ((124101/1000000),(32401/62500)), ((864167/1000000),1)]
def cutGroup8 : List Cut := [⟨41,8,false,(842119/1000000)⟩, ⟨42,8,false,(165299/200000)⟩, ⟨18,7,true,(47637/200000)⟩, ⟨19,9,false,(189101/500000)⟩, ⟨21,1,false,(287781/1000000)⟩, ⟨21,6,true,(22301/62500)⟩, ⟨21,7,false,(11269/25000)⟩, ⟨43,7,true,(25167/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((129523/1000000),(88371/200000)), ((62791/500000),(287781/1000000)), ((355343/500000),(842119/1000000)), ((726721/1000000),(428129/500000)), ((355343/500000),(419933/500000)), ((726721/1000000),(87007/100000)), ((22301/62500),(48151/100000)), ((267901/1000000),(11269/25000)), ((603827/1000000),(165299/200000)), ((129523/1000000),(189101/500000)), ((454791/500000),1), ((267207/1000000),(259319/500000)), ((62791/500000),(99911/200000)), ((864167/1000000),1)]
def cutGroup9 : List Cut := [⟨22,0,false,(88371/200000)⟩, ⟨22,7,true,(267901/1000000)⟩, ⟨24,5,true,(726721/1000000)⟩, ⟨44,0,true,(129523/1000000)⟩, ⟨26,12,false,(99911/200000)⟩, ⟨27,12,true,(62791/500000)⟩, ⟨28,1,true,(62791/500000)⟩, ⟨29,8,true,(603827/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((12979/100000),(88371/200000)), ((31407/250000),(287781/1000000)), ((726721/1000000),(842119/1000000)), ((92659/125000),(419933/500000)), ((726721/1000000),(419933/500000)), ((726721/1000000),(87007/100000)), ((22301/62500),(48151/100000)), ((267901/1000000),(11269/25000)), ((603827/1000000),(165299/200000)), ((129523/1000000),(189101/500000)), ((454791/500000),1), ((279473/1000000),(251123/500000)), ((62791/500000),(99911/200000)), ((864167/1000000),1)]
def cutGroup10 : List Cut := [⟨30,3,false,(419933/500000)⟩, ⟨30,4,true,(726721/1000000)⟩, ⟨33,2,true,(726721/1000000)⟩, ⟨36,0,true,(12979/100000)⟩, ⟨37,1,true,(31407/250000)⟩, ⟨38,11,true,(279473/1000000)⟩, ⟨0,3,true,(92659/125000)⟩, ⟨2,11,false,(251123/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((12979/100000),(88371/200000)), ((31407/250000),(287781/1000000)), ((726721/1000000),(417023/500000)), ((92659/125000),(419933/500000)), ((726721/1000000),(825283/1000000)), ((726721/1000000),(433539/500000)), ((22301/62500),(48151/100000)), ((267901/1000000),(11269/25000)), ((603827/1000000),(165299/200000)), ((129523/1000000),(189101/500000)), ((928389/1000000),1), ((279473/1000000),(99911/200000)), ((31407/250000),(121243/250000)), ((881009/1000000),1)]
def cutGroup11 : List Cut := [⟨39,12,true,(31407/250000)⟩, ⟨7,4,false,(825283/1000000)⟩, ⟨8,2,false,(417023/500000)⟩, ⟨8,10,true,(928389/1000000)⟩, ⟨8,11,false,(99911/200000)⟩, ⟨10,5,false,(433539/500000)⟩, ⟨10,12,false,(121243/250000)⟩, ⟨10,13,true,(881009/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((12979/100000),(395877/1000000)), ((31407/250000),(287781/1000000)), ((726721/1000000),(417023/500000)), ((92659/125000),(419933/500000)), ((726721/1000000),(825283/1000000)), ((726721/1000000),(433539/500000)), ((22301/62500),(212647/500000)), ((267901/1000000),(192313/500000)), ((603827/1000000),(773521/1000000)), ((202753/1000000),(189101/500000)), ((928389/1000000),1), ((210617/500000),(99911/200000)), ((31407/250000),(121243/250000)), ((881009/1000000),1)]
def cutGroup12 : List Cut := [⟨45,6,false,(212647/500000)⟩, ⟨45,11,true,(210617/500000)⟩, ⟨14,7,false,(192313/500000)⟩, ⟨40,9,true,(65639/500000)⟩, ⟨46,8,false,(773521/1000000)⟩, ⟨47,9,true,(161231/1000000)⟩, ⟨18,0,false,(395877/1000000)⟩, ⟨48,9,true,(202753/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((12979/100000),(3663/25000)), ((31407/250000),(4699/25000)), ((726721/1000000),(417023/500000)), ((92659/125000),(419933/500000)), ((726721/1000000),(825283/1000000)), ((726721/1000000),(433539/500000)), ((379661/1000000),(415271/1000000)), ((333439/1000000),(171909/500000)), ((603827/1000000),(773521/1000000)), ((202753/1000000),(314493/1000000)), ((928389/1000000),1), ((210617/500000),(99911/200000)), ((31407/250000),(121243/250000)), ((881009/1000000),1)]
def cutGroup13 : List Cut := [⟨19,9,false,(314493/1000000)⟩, ⟨21,1,false,(4699/25000)⟩, ⟨21,6,true,(379661/1000000)⟩, ⟨21,7,false,(171909/500000)⟩, ⟨43,7,true,(297459/1000000)⟩, ⟨22,0,false,(3663/25000)⟩, ⟨22,6,false,(415271/1000000)⟩, ⟨22,7,true,(333439/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((65639/500000),(3663/25000)), ((31407/250000),(4699/25000)), ((760353/1000000),(97231/125000)), ((101163/125000),(419933/500000)), ((726721/1000000),(97231/125000)), ((92659/125000),(433539/500000)), ((379661/1000000),(415271/1000000)), ((333439/1000000),(171909/500000)), ((603827/1000000),(773521/1000000)), ((202753/1000000),(314493/1000000)), ((95151/100000),1), ((210617/500000),(44857/100000)), ((31407/250000),(121243/250000)), ((881009/1000000),1)]
def cutGroup14 : List Cut := [⟨22,10,true,(95151/100000)⟩, ⟨22,11,false,(44857/100000)⟩, ⟨24,5,true,(92659/125000)⟩, ⟨44,0,true,(65639/500000)⟩, ⟨44,2,true,(760353/1000000)⟩, ⟨25,2,false,(97231/125000)⟩, ⟨25,3,true,(101163/125000)⟩, ⟨49,4,false,(97231/125000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨26,12,false,(290161/1000000)⟩, ⟨50,5,false,(857411/1000000)⟩, ⟨27,12,true,(5123/40000)⟩, ⟨28,1,true,(5123/40000)⟩, ⟨29,8,true,(39167/62500)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state27, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds p.lower_in_radial_octagon p.upper_in_radial_octagon
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor30.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor30 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 2)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQR : OrientHolds true (Bracket.eval W (0,7,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : False := by
  have hs := signs_hold p hc hAFP hAEP hAQR hBEP hBFP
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hkept20 := retain_endpoints hstate19 retainChecked20
  have hstate20 := replayWithCorners_sound hs hx hr hkept20 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  exact coordinate_false p hs hstate27

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.CR_HA.Rmmppm
