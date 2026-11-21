module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RESH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the RE/SH route rpmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rpmmmp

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

open UpperSigns.RE_SH (base)

def facts : List SFact := [Bracket.fact (7,5,8) false, Bracket.fact (6,3,9) false, Bracket.fact (6,2,9) false, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,8) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,4) false, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 4, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb12 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (6,2,8) true) :: tb8
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  have hf12 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht12 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht12 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb13 := (Bracket.fact (8,9,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb14 := (Bracket.fact (8,9,6) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (7,5,8) false) :: (Bracket.fact (6,3,9) false) :: (Bracket.fact (6,2,9) false) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyTrace_sound (steps := [(⟨6,0,2,8,9⟩, Bracket.fact (6,2,9) false), (⟨6,0,3,8,9⟩, Bracket.fact (6,3,9) false), (⟨7,0,5,8,9⟩, Bracket.fact (7,5,8) false)]) ht14 (by decide +kernel)
  exact ht17

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨348, false, (5983173/13805000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((5983173/13805000))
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,4,1,6,7⟩
def clause : Clause := [[(-1,[134, 367]), (-1,[346, 137]), (1,[347, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(1,[134, 468]), (-1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,4,6,7,8⟩
def clause : Clause := [[(1,[146, 178]), (-1,[147, 168]), (-1,[148, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,4,1,7,8⟩
def clause : Clause := [[(-1,[146, 678]), (1,[467, 168]), (-1,[468, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(-1,[146, 689]), (-1,[468, 169]), (1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,4,1,6,7⟩
def clause : Clause := [[(-1,[148, 678]), (-1,[468, 178]), (1,[478, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 3 4 1 6 8
def clause : Clause := [[(-1,[146, 38]), (-1,[168, 34]), (-1,[468, 13]), (1,[148, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 3 4 1 8
def clause : Clause := [[(-1,[134, 678]), (1,[148, 367]), (-1,[138, 467]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 7 8 3 4 1 6
def clause : Clause := [[(-1,[134, 678]), (-1,[146, 378]), (1,[136, 478]), (-1,[346, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C29

namespace C30
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 8 9 4 1 6 7
def clause : Clause := [[(-1,[146, 789]), (-1,[167, 489]), (1,[467, 189]), (-1,[147, 689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(-1,[138, 689]), (-1,[368, 189]), (1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C31.terms (by simpa [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C32.terms (by
      have h := p.upper_area.1
      norm_num [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 43, 35], ⟨347, false, (138099/200000)⟩⟩, ⟨.polynomial 1, [3, 34, 29], ⟨146, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [4, 38, 35], ⟨168, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [5, 38, 29], ⟨478, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [54, 48, 53, 50, 8], ⟨234, true, (106073/1000000)⟩⟩, ⟨.polynomial 3, [55, 49, 54, 51, 16], ⟨138, true, (110897/1000000)⟩⟩, ⟨.polynomial 4, [52, 48, 51, 49, 5], ⟨136, true, (105997/1000000)⟩⟩, ⟨.polynomial 5, [2, 41, 55, 51, 14], ⟨248, true, (6451/50000)⟩⟩]
def state0 : List Endpoint := [⟨248, true, (6451/50000)⟩, ⟨136, true, (105997/1000000)⟩, ⟨138, true, (110897/1000000)⟩, ⟨234, true, (106073/1000000)⟩, ⟨478, false, (566989/1000000)⟩, ⟨168, false, (380989/1000000)⟩, ⟨146, false, (566989/1000000)⟩, ⟨347, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [53, 42, 52, 44, 15], ⟨468, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [75, 55, 70, 59, 18], ⟨13, true, (103239/1000000)⟩⟩, ⟨.polynomial 8, [0, 44, 71, 4, 17], ⟨18, true, (117043/1000000)⟩⟩, ⟨.polynomial 9, [61, 45, 59, 5, 18], ⟨128, true, (25467/200000)⟩⟩, ⟨.polynomial 10, [58, 41, 5, 47, 10], ⟨137, true, (65609/500000)⟩⟩, ⟨.polynomial 11, [48, 41, 47, 42, 11], ⟨178, true, (129087/1000000)⟩⟩, ⟨.polynomial 12, [50, 38, 5, 43, 11], ⟨467, true, (18661/200000)⟩⟩, ⟨.polynomial 13, [51, 37, 6, 42, 12], ⟨469, true, (71853/500000)⟩⟩]
def state1 : List Endpoint := [⟨469, true, (71853/500000)⟩, ⟨467, true, (18661/200000)⟩, ⟨178, true, (129087/1000000)⟩, ⟨137, true, (65609/500000)⟩, ⟨128, true, (25467/200000)⟩, ⟨18, true, (117043/1000000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨468, true, (103239/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [65, 50, 4, 60, 24], ⟨138, true, (23147/200000)⟩⟩, ⟨.polynomial 15, [51, 41, 8, 3, 13], ⟨168, true, (137337/1000000)⟩⟩, ⟨.polynomial 16, [66, 81, 52, 85, 10, 8, 38], ⟨128, true, (139793/1000000)⟩⟩, ⟨.polynomial 17, [55, 82, 1, 84, 10, 9, 21], ⟨36, true, (199/2000)⟩⟩, ⟨.polynomial 18, [54, 84, 3, 82, 64, 78, 27], ⟨58, true, (191379/500000)⟩⟩, ⟨.polynomial 19, [43, 67, 46, 66, 48, 65, 26], ⟨168, true, (5549/40000)⟩⟩, ⟨.polynomial 20, [68, 46, 5, 7, 66, 51, 24], ⟨367, true, (111541/1000000)⟩⟩, ⟨.polynomial 21, [69, 47, 59, 63, 68, 9, 19], ⟨136, true, (180769/1000000)⟩⟩]
def state2 : List Endpoint := [⟨136, true, (180769/1000000)⟩, ⟨367, true, (111541/1000000)⟩, ⟨168, true, (5549/40000)⟩, ⟨58, true, (191379/500000)⟩, ⟨36, true, (199/2000)⟩, ⟨128, true, (139793/1000000)⟩, ⟨168, true, (137337/1000000)⟩, ⟨138, true, (23147/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [4, 84, 69], ⟨34, true, (571/2000)⟩⟩, ⟨.polynomial 23, [32, 12, 60], ⟨347, false, (652277/1000000)⟩⟩, ⟨.polynomial 24, [33, 32, 60], ⟨138, false, (615901/1000000)⟩⟩, ⟨.polynomial 25, [62, 12, 56], ⟨146, true, (55861/200000)⟩⟩, ⟨.polynomial 26, [30, 19, 6], ⟨146, false, (20441/40000)⟩⟩, ⟨.polynomial 27, [14, 20, 53], ⟨478, true, (36193/125000)⟩⟩, ⟨.polynomial 28, [21, 14, 52], ⟨489, true, (67989/200000)⟩⟩, ⟨.polynomial 29, [58, 2], ⟨149, true, (139629/1000000)⟩⟩]
def state3 : List Endpoint := [⟨149, true, (139629/1000000)⟩, ⟨489, true, (67989/200000)⟩, ⟨478, true, (36193/125000)⟩, ⟨146, false, (20441/40000)⟩, ⟨146, true, (55861/200000)⟩, ⟨138, false, (615901/1000000)⟩, ⟨347, false, (652277/1000000)⟩, ⟨34, true, (571/2000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [2, 35], ⟨578, true, (150463/1000000)⟩⟩, ⟨.polynomial 31, [28], ⟨123, true, (106073/1000000)⟩⟩, ⟨.polynomial 32, [80], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,9, false⟩, [55, 80, 95, 15, 53, 49], ⟨69, false, (74633/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, false⟩, [51, 27, 89, 96, 53, 49], ⟨56, false, (733289/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 67, 91, 94, 92, 68, 64], ⟨179, true, (116589/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 61, 89, 92, 100, 77, 75], ⟨457, true, (116177/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [46, 11, 15, 84, 83, 73], ⟨468, true, (12909/125000)⟩⟩]
def state4 : List Endpoint := [⟨468, true, (12909/125000)⟩, ⟨457, true, (116177/1000000)⟩, ⟨179, true, (116589/1000000)⟩, ⟨56, false, (733289/1000000)⟩, ⟨69, false, (74633/100000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (106073/1000000)⟩, ⟨578, true, (150463/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨468, true, (12909/125000)⟩, ⟨457, true, (116177/1000000)⟩, ⟨179, true, (116589/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (106073/1000000)⟩, ⟨578, true, (150463/1000000)⟩, ⟨149, true, (139629/1000000)⟩, ⟨489, true, (67989/200000)⟩, ⟨478, true, (36193/125000)⟩, ⟨146, false, (20441/40000)⟩, ⟨146, true, (55861/200000)⟩, ⟨138, false, (615901/1000000)⟩, ⟨347, false, (652277/1000000)⟩, ⟨34, true, (571/2000)⟩, ⟨136, true, (180769/1000000)⟩, ⟨367, true, (111541/1000000)⟩, ⟨168, true, (5549/40000)⟩, ⟨58, true, (191379/500000)⟩, ⟨128, true, (139793/1000000)⟩, ⟨138, true, (23147/200000)⟩, ⟨467, true, (18661/200000)⟩, ⟨18, true, (117043/1000000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨127, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 23, 25, 29, 30, 40, 41, 42, 43, 45, 47, 48, 49, 50, 52, 53, 54, 56, 59, 60, 61, 62, 63, 64, 69, 70, 71, 72, 74, 75, 77, 78, 79, 81, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 103, 104, 106, 107] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [12, 20, 15, 53, 4, 56, 55], ⟨126, true, (151543/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [10, 43, 21, 48, 57, 0], ⟨127, true, (104817/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [11, 44, 22, 49, 56, 16], ⟨137, true, (39799/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [12, 45, 23, 50, 49, 19], ⟨178, true, (30309/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [29, 20, 4, 14, 38, 66, 36], ⟨69, false, (368341/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,9, false⟩, [30, 21, 5, 15, 11, 12], ⟨469, true, (29049/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 5,1, true⟩, [31, 22, 6, 16, 9, 30], ⟨156, false, (15649/25000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 1,8, true⟩, [32, 23, 7, 17, 32], ⟨168, false, (92603/250000)⟩⟩]
def state5 : List Endpoint := [⟨168, false, (92603/250000)⟩, ⟨156, false, (15649/25000)⟩, ⟨469, true, (29049/200000)⟩, ⟨69, false, (368341/500000)⟩, ⟨178, true, (30309/200000)⟩, ⟨137, true, (39799/250000)⟩, ⟨127, true, (104817/1000000)⟩, ⟨126, true, (151543/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [33, 4, 16, 55, 21, 30, 76], ⟨37, true, (135679/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [34, 5, 17, 56, 37, 61], ⟨347, false, (580353/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [35, 6, 18, 57, 35], ⟨478, false, (127111/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 52, 11, 31, 24, 2, 79], ⟨36, true, (136879/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,1, true⟩, [1, 53, 12, 32, 68, 10, 30], ⟨126, true, (84847/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 54, 13, 33, 67, 10, 32], ⟨136, true, (230333/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [3, 55, 14, 34, 60, 10], ⟨168, true, (157721/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [8, 57, 58, 60, 84, 37, 3], ⟨37, true, (31191/200000)⟩⟩]
def state6 : List Endpoint := [⟨37, true, (31191/200000)⟩, ⟨168, true, (157721/1000000)⟩, ⟨136, true, (230333/1000000)⟩, ⟨126, true, (84847/500000)⟩, ⟨36, true, (136879/1000000)⟩, ⟨478, false, (127111/250000)⟩, ⟨347, false, (580353/1000000)⟩, ⟨37, true, (135679/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,8, false⟩, [9, 58, 59, 61, 33, 37, 76], ⟨78, true, (139621/1000000)⟩⟩, ⟨.polynomial 33, [5, 83, 70], ⟨34, true, (322879/1000000)⟩⟩, ⟨.polynomial 34, [83, 82, 19], ⟨45, true, (302177/1000000)⟩⟩, ⟨.polynomial 35, [2, 77, 57], ⟨89, true, (325621/1000000)⟩⟩, ⟨.polynomial 1, [45, 20, 5], ⟨146, false, (122999/250000)⟩⟩, ⟨.polynomial 36, [21, 15, 60], ⟨489, true, (341517/1000000)⟩⟩, ⟨.polynomial 37, [64, 24, 62], ⟨169, true, (302589/1000000)⟩⟩, ⟨.polynomial 3, [27, 75, 80, 77, 34], ⟨234, true, (120809/1000000)⟩⟩]
def state7 : List Endpoint := [⟨234, true, (120809/1000000)⟩, ⟨169, true, (302589/1000000)⟩, ⟨489, true, (341517/1000000)⟩, ⟨146, false, (122999/250000)⟩, ⟨89, true, (325621/1000000)⟩, ⟨45, true, (302177/1000000)⟩, ⟨34, true, (322879/1000000)⟩, ⟨78, true, (139621/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 5, [0, 70, 80, 76, 52], ⟨248, true, (8793/62500)⟩⟩, ⟨.polynomial 7, [95, 79, 92, 29, 55], ⟨13, true, (107401/1000000)⟩⟩, ⟨.polynomial 8, [0, 72, 93, 45, 54], ⟨18, true, (121879/1000000)⟩⟩, ⟨.polynomial 9, [31, 73, 83, 46, 55], ⟨128, true, (140029/1000000)⟩⟩, ⟨.polynomial 38, [84, 70, 15, 75, 7], ⟨127, true, (56151/500000)⟩⟩, ⟨.polynomial 11, [76, 14, 75, 71, 8], ⟨178, true, (160997/1000000)⟩⟩, ⟨.polynomial 12, [40, 71, 30, 72, 22], ⟨467, true, (48027/500000)⟩⟩, ⟨.polynomial 13, [41, 70, 31, 8, 23], ⟨469, true, (19311/125000)⟩⟩]
def state8 : List Endpoint := [⟨469, true, (19311/125000)⟩, ⟨467, true, (48027/500000)⟩, ⟨178, true, (160997/1000000)⟩, ⟨127, true, (56151/500000)⟩, ⟨128, true, (140029/1000000)⟩, ⟨18, true, (121879/1000000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨248, true, (8793/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨469, true, (19311/125000)⟩, ⟨467, true, (48027/500000)⟩, ⟨178, true, (160997/1000000)⟩, ⟨127, true, (56151/500000)⟩, ⟨128, true, (140029/1000000)⟩, ⟨18, true, (121879/1000000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨248, true, (8793/62500)⟩, ⟨234, true, (120809/1000000)⟩, ⟨169, true, (302589/1000000)⟩, ⟨489, true, (341517/1000000)⟩, ⟨89, true, (325621/1000000)⟩, ⟨45, true, (302177/1000000)⟩, ⟨34, true, (322879/1000000)⟩, ⟨37, true, (31191/200000)⟩, ⟨136, true, (230333/1000000)⟩, ⟨478, false, (127111/250000)⟩, ⟨347, false, (580353/1000000)⟩, ⟨69, false, (368341/500000)⟩, ⟨468, true, (12909/125000)⟩, ⟨179, true, (116589/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨578, true, (150463/1000000)⟩, ⟨149, true, (139629/1000000)⟩, ⟨146, true, (55861/200000)⟩, ⟨138, false, (615901/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 21, 22, 27, 32, 34, 35, 37, 38, 42, 43, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 14, [59, 49, 4, 55, 32], ⟨138, true, (29381/250000)⟩⟩, ⟨.polynomial 15, [50, 45, 20, 3, 17], ⟨168, true, (3991/25000)⟩⟩, ⟨.polynomial 16, [60, 70, 51, 73, 9, 8, 42], ⟨128, true, (70963/500000)⟩⟩, ⟨.polynomial 39, [52, 17, 2, 68, 58, 66, 34], ⟨78, true, (145821/1000000)⟩⟩, ⟨.polynomial 40, [51, 69, 27, 68, 55, 67, 25], ⟨79, true, (19793/200000)⟩⟩, ⟨.polynomial 41, [47, 18, 16, 61, 65, 60, 35], ⟨68, true, (102769/1000000)⟩⟩, ⟨.polynomial 20, [63, 50, 5, 7, 61, 51, 34], ⟨367, true, (1753/15625)⟩⟩, ⟨.polynomial 42, [31, 48, 52, 17, 57, 49, 33], ⟨467, true, (9621/100000)⟩⟩]
def state9 : List Endpoint := [⟨467, true, (9621/100000)⟩, ⟨367, true, (1753/15625)⟩, ⟨68, true, (102769/1000000)⟩, ⟨79, true, (19793/200000)⟩, ⟨78, true, (145821/1000000)⟩, ⟨128, true, (70963/500000)⟩, ⟨168, true, (3991/25000)⟩, ⟨138, true, (29381/250000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 43, [72, 4, 30], ⟨58, true, (97321/250000)⟩⟩, ⟨.polynomial 44, [70, 4, 52], ⟨69, true, (56993/200000)⟩⟩, ⟨.polynomial 25, [60, 2, 55], ⟨146, true, (28221/100000)⟩⟩, ⟨.polynomial 26, [39, 30, 9], ⟨146, false, (490077/1000000)⟩⟩, ⟨.polynomial 27, [4, 31, 56], ⟨478, true, (146241/500000)⟩⟩, ⟨.polynomial 45, [15, 33, 54], ⟨189, true, (185293/500000)⟩⟩, ⟨.polynomial 29, [23, 2], ⟨149, true, (157631/1000000)⟩⟩, ⟨.polynomial 30, [2, 44], ⟨578, true, (15199/100000)⟩⟩]
def state10 : List Endpoint := [⟨578, true, (15199/100000)⟩, ⟨149, true, (157631/1000000)⟩, ⟨189, true, (185293/500000)⟩, ⟨478, true, (146241/500000)⟩, ⟨146, false, (490077/1000000)⟩, ⟨146, true, (28221/100000)⟩, ⟨69, true, (56993/200000)⟩, ⟨58, true, (97321/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 31, [24], ⟨123, true, (120809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [53, 1, 13, 81, 79, 64, 3], ⟨179, true, (122453/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [36, 61, 13, 79, 30, 71, 69], ⟨457, true, (59703/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [50, 8, 34, 75, 74, 68], ⟨468, true, (5179/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [37, 12, 13, 76, 3, 78, 23], ⟨126, true, (174049/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [9, 66, 13, 71, 79, 0], ⟨127, true, (3549/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [10, 67, 14, 72, 79, 37], ⟨137, true, (175407/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [11, 68, 15, 73, 72, 21], ⟨178, true, (161991/1000000)⟩⟩]
def state11 : List Endpoint := [⟨178, true, (161991/1000000)⟩, ⟨137, true, (175407/1000000)⟩, ⟨127, true, (3549/31250)⟩, ⟨126, true, (174049/1000000)⟩, ⟨468, true, (5179/50000)⟩, ⟨457, true, (59703/500000)⟩, ⟨179, true, (122453/1000000)⟩, ⟨123, true, (120809/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [52, 22, 4, 13, 61, 86, 59], ⟨69, false, (735253/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 5,1, true⟩, [53, 23, 5, 14, 46, 52], ⟨156, false, (610803/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 1,8, true⟩, [54, 24, 6, 15, 54], ⟨168, false, (367199/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [55, 3, 14, 77, 58, 82], ⟨347, false, (568193/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [56, 4, 15, 78, 56], ⟨478, false, (248999/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 73, 9, 21, 42, 43, 97], ⟨36, true, (149023/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,1, true⟩, [1, 74, 10, 22, 88, 8, 27], ⟨126, true, (177097/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 75, 11, 23, 88, 8, 30], ⟨136, true, (118609/500000)⟩⟩]
def state12 : List Endpoint := [⟨136, true, (118609/500000)⟩, ⟨126, true, (177097/1000000)⟩, ⟨36, true, (149023/1000000)⟩, ⟨478, false, (248999/500000)⟩, ⟨347, false, (568193/1000000)⟩, ⟨168, false, (367199/1000000)⟩, ⟨156, false, (610803/1000000)⟩, ⟨69, false, (735253/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨136, true, (118609/500000)⟩, ⟨126, true, (177097/1000000)⟩, ⟨36, true, (149023/1000000)⟩, ⟨478, false, (248999/500000)⟩, ⟨347, false, (568193/1000000)⟩, ⟨168, false, (367199/1000000)⟩, ⟨156, false, (610803/1000000)⟩, ⟨69, false, (735253/1000000)⟩, ⟨178, true, (161991/1000000)⟩, ⟨468, true, (5179/50000)⟩, ⟨457, true, (59703/500000)⟩, ⟨179, true, (122453/1000000)⟩, ⟨123, true, (120809/1000000)⟩, ⟨578, true, (15199/100000)⟩, ⟨149, true, (157631/1000000)⟩, ⟨146, true, (28221/100000)⟩, ⟨69, true, (56993/200000)⟩, ⟨58, true, (97321/250000)⟩, ⟨467, true, (9621/100000)⟩, ⟨68, true, (102769/1000000)⟩, ⟨79, true, (19793/200000)⟩, ⟨138, true, (29381/250000)⟩, ⟨469, true, (19311/125000)⟩, ⟨18, true, (121879/1000000)⟩, ⟨13, true, (107401/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (615901/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23, 24, 26, 27, 31, 32, 37, 38, 53, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [3, 44, 9, 18, 49, 8], ⟨168, true, (32659/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [7, 46, 47, 49, 69, 25, 3], ⟨37, true, (81003/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,8, false⟩, [8, 47, 48, 50, 19, 25, 21], ⟨78, true, (149303/1000000)⟩⟩, ⟨.polynomial 33, [5, 68, 59], ⟨34, true, (335023/1000000)⟩⟩, ⟨.polynomial 34, [68, 67, 14], ⟨45, true, (152703/500000)⟩⟩, ⟨.polynomial 35, [2, 25, 46], ⟨89, true, (85317/250000)⟩⟩, ⟨.polynomial 1, [35, 15, 5], ⟨146, false, (243057/500000)⟩⟩, ⟨.polynomial 36, [16, 29, 49], ⟨489, true, (87767/250000)⟩⟩]
def state13 : List Endpoint := [⟨489, true, (87767/250000)⟩, ⟨146, false, (243057/500000)⟩, ⟨89, true, (85317/250000)⟩, ⟨45, true, (152703/500000)⟩, ⟨34, true, (335023/1000000)⟩, ⟨78, true, (149303/1000000)⟩, ⟨37, true, (81003/500000)⟩, ⟨168, true, (32659/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 37, [53, 19, 51], ⟨169, true, (308453/1000000)⟩⟩, ⟨.polynomial 3, [21, 64, 68, 66, 35], ⟨234, true, (61517/500000)⟩⟩, ⟨.polynomial 7, [79, 67, 76, 22, 44], ⟨13, true, (112091/1000000)⟩⟩, ⟨.polynomial 8, [0, 60, 77, 32, 43], ⟨18, true, (63081/500000)⟩⟩, ⟨.polynomial 9, [24, 61, 70, 33, 44], ⟨128, true, (152563/1000000)⟩⟩, ⟨.polynomial 38, [71, 58, 14, 63, 6], ⟨127, true, (115077/1000000)⟩⟩, ⟨.polynomial 11, [64, 13, 63, 59, 7], ⟨178, true, (164011/1000000)⟩⟩, ⟨.polynomial 12, [30, 59, 24, 60, 20], ⟨467, true, (24427/250000)⟩⟩]
def state14 : List Endpoint := [⟨467, true, (24427/250000)⟩, ⟨178, true, (164011/1000000)⟩, ⟨127, true, (115077/1000000)⟩, ⟨128, true, (152563/1000000)⟩, ⟨18, true, (63081/500000)⟩, ⟨13, true, (112091/1000000)⟩, ⟨234, true, (61517/500000)⟩, ⟨169, true, (308453/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 13, [31, 58, 25, 7, 21], ⟨469, true, (158483/1000000)⟩⟩, ⟨.polynomial 14, [76, 66, 4, 72, 50], ⟨138, true, (11929/100000)⟩⟩, ⟨.polynomial 15, [67, 62, 27, 3, 21], ⟨168, true, (40929/250000)⟩⟩, ⟨.polynomial 39, [68, 17, 1, 83, 74, 81, 51], ⟨78, true, (150799/1000000)⟩⟩, ⟨.polynomial 40, [67, 84, 34, 83, 71, 82, 45], ⟨79, true, (26109/250000)⟩⟩, ⟨.polynomial 41, [63, 17, 15, 77, 37, 76, 52], ⟨68, true, (106509/1000000)⟩⟩, ⟨.polynomial 20, [79, 66, 4, 6, 77, 67, 51], ⟨367, true, (112679/1000000)⟩⟩, ⟨.polynomial 42, [38, 64, 68, 15, 73, 65, 50], ⟨467, true, (97889/1000000)⟩⟩]
def state15 : List Endpoint := [⟨467, true, (97889/1000000)⟩, ⟨367, true, (112679/1000000)⟩, ⟨68, true, (106509/1000000)⟩, ⟨79, true, (26109/250000)⟩, ⟨78, true, (150799/1000000)⟩, ⟨168, true, (40929/250000)⟩, ⟨138, true, (11929/100000)⟩, ⟨469, true, (158483/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 43, [87, 4, 37], ⟨58, true, (395789/1000000)⟩⟩, ⟨.polynomial 44, [85, 4, 68], ⟨69, true, (72609/250000)⟩⟩, ⟨.polynomial 25, [76, 2, 71], ⟨146, true, (283889/1000000)⟩⟩, ⟨.polynomial 26, [56, 36, 8], ⟨146, false, (485693/1000000)⟩⟩, ⟨.polynomial 27, [4, 37, 72], ⟨478, true, (294469/1000000)⟩⟩, ⟨.polynomial 45, [14, 40, 70], ⟨189, true, (47433/125000)⟩⟩, ⟨.polynomial 29, [21, 2], ⟨149, true, (162007/1000000)⟩⟩, ⟨.polynomial 30, [2, 61], ⟨578, true, (153023/1000000)⟩⟩]
def state16 : List Endpoint := [⟨578, true, (153023/1000000)⟩, ⟨149, true, (162007/1000000)⟩, ⟨189, true, (47433/125000)⟩, ⟨478, true, (294469/1000000)⟩, ⟨146, false, (485693/1000000)⟩, ⟨146, true, (283889/1000000)⟩, ⟨69, true, (72609/250000)⟩, ⟨58, true, (395789/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [22], ⟨123, true, (61517/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [70, 1, 13, 96, 94, 80, 3], ⟨179, true, (24679/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [41, 77, 13, 94, 29, 87, 85], ⟨457, true, (59933/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [67, 8, 35, 91, 90, 84], ⟨468, true, (51879/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [40, 12, 13, 92, 3, 94, 22], ⟨126, true, (177793/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [9, 82, 13, 87, 95, 0], ⟨127, true, (11531/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [10, 83, 14, 88, 95, 38], ⟨137, true, (44577/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [11, 84, 15, 89, 88, 20], ⟨178, true, (82117/500000)⟩⟩]
def state17 : List Endpoint := [⟨178, true, (82117/500000)⟩, ⟨137, true, (44577/250000)⟩, ⟨127, true, (11531/100000)⟩, ⟨126, true, (177793/1000000)⟩, ⟨468, true, (51879/500000)⟩, ⟨457, true, (59933/500000)⟩, ⟨179, true, (24679/200000)⟩, ⟨123, true, (61517/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨178, true, (82117/500000)⟩, ⟨137, true, (44577/250000)⟩, ⟨127, true, (11531/100000)⟩, ⟨468, true, (51879/500000)⟩, ⟨457, true, (59933/500000)⟩, ⟨179, true, (24679/200000)⟩, ⟨123, true, (61517/500000)⟩, ⟨578, true, (153023/1000000)⟩, ⟨149, true, (162007/1000000)⟩, ⟨478, true, (294469/1000000)⟩, ⟨146, true, (283889/1000000)⟩, ⟨69, true, (72609/250000)⟩, ⟨58, true, (395789/1000000)⟩, ⟨467, true, (97889/1000000)⟩, ⟨68, true, (106509/1000000)⟩, ⟨79, true, (26109/250000)⟩, ⟨168, true, (40929/250000)⟩, ⟨138, true, (11929/100000)⟩, ⟨469, true, (158483/1000000)⟩, ⟨128, true, (152563/1000000)⟩, ⟨18, true, (63081/500000)⟩, ⟨13, true, (112091/1000000)⟩, ⟨34, true, (335023/1000000)⟩, ⟨37, true, (81003/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (615901/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 19, 21, 22, 23, 27, 28, 29, 36, 38, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [28, 16, 3, 10, 37, 60, 35], ⟨69, false, (734823/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 5,1, true⟩, [29, 17, 4, 11, 25, 28], ⟨156, false, (607717/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [30, 2, 11, 51, 30], ⟨478, false, (99151/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 46, 6, 16, 25, 26, 69], ⟨36, true, (38211/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,1, true⟩, [1, 47, 7, 17, 61, 6, 23], ⟨126, true, (45163/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 48, 8, 18, 61, 6, 22], ⟨136, true, (239453/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [3, 49, 9, 19, 54, 6], ⟨168, true, (82281/500000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [5, 51, 52, 54, 74, 28, 3], ⟨37, true, (166123/1000000)⟩⟩]
def state18 : List Endpoint := [⟨37, true, (166123/1000000)⟩, ⟨168, true, (82281/500000)⟩, ⟨136, true, (239453/1000000)⟩, ⟨126, true, (45163/250000)⟩, ⟨36, true, (38211/250000)⟩, ⟨478, false, (99151/200000)⟩, ⟨156, false, (607717/1000000)⟩, ⟨69, false, (734823/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,8, false⟩, [6, 52, 53, 55, 20, 28, 22], ⟨78, true, (30757/200000)⟩⟩, ⟨.polynomial 33, [5, 73, 64], ⟨34, true, (84711/250000)⟩⟩, ⟨.polynomial 34, [73, 72, 14], ⟨45, true, (152933/500000)⟩⟩, ⟨.polynomial 35, [2, 26, 51], ⟨89, true, (351221/1000000)⟩⟩, ⟨.polynomial 1, [40, 15, 5], ⟨146, false, (484669/1000000)⟩⟩, ⟨.polynomial 36, [16, 31, 54], ⟨489, true, (355241/1000000)⟩⟩, ⟨.polynomial 37, [58, 19, 56], ⟨169, true, (61879/200000)⟩⟩, ⟨.polynomial 3, [21, 69, 73, 71, 40], ⟨234, true, (12337/100000)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (12337/100000)⟩, ⟨169, true, (61879/200000)⟩, ⟨489, true, (355241/1000000)⟩, ⟨146, false, (484669/1000000)⟩, ⟨89, true, (351221/1000000)⟩, ⟨45, true, (152933/500000)⟩, ⟨34, true, (84711/250000)⟩, ⟨78, true, (30757/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 7, [84, 72, 81, 22, 49], ⟨13, true, (112799/1000000)⟩⟩, ⟨.polynomial 8, [0, 65, 82, 34, 48], ⟨18, true, (31821/250000)⟩⟩, ⟨.polynomial 9, [24, 66, 75, 35, 49], ⟨128, true, (7759/50000)⟩⟩, ⟨.polynomial 11, [68, 12, 67, 63, 6], ⟨178, true, (164743/1000000)⟩⟩, ⟨.polynomial 14, [78, 68, 1, 74, 52], ⟨138, true, (119659/1000000)⟩⟩, ⟨.polynomial 15, [69, 64, 24, 1, 18], ⟨168, true, (41167/250000)⟩⟩, ⟨.polynomial 39, [70, 14, 1, 85, 76, 83, 53], ⟨78, true, (77049/500000)⟩⟩, ⟨.polynomial 40, [69, 86, 31, 85, 73, 84, 47], ⟨79, true, (52883/500000)⟩⟩]
def state20 : List Endpoint := [⟨79, true, (52883/500000)⟩, ⟨78, true, (77049/500000)⟩, ⟨168, true, (41167/250000)⟩, ⟨138, true, (119659/1000000)⟩, ⟨178, true, (164743/1000000)⟩, ⟨128, true, (7759/50000)⟩, ⟨18, true, (31821/250000)⟩, ⟨13, true, (112799/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 41, [65, 14, 12, 79, 35, 78, 54], ⟨68, true, (54321/500000)⟩⟩, ⟨.polynomial 42, [35, 65, 69, 11, 74, 66, 51], ⟨467, true, (49339/500000)⟩⟩, ⟨.polynomial 43, [88, 3, 33], ⟨58, true, (400121/1000000)⟩⟩, ⟨.polynomial 44, [86, 3, 69], ⟨69, true, (145883/500000)⟩⟩, ⟨.polynomial 25, [77, 2, 72], ⟨146, true, (142339/500000)⟩⟩, ⟨.polynomial 26, [57, 32, 7], ⟨146, false, (484563/1000000)⟩⟩, ⟨.polynomial 27, [4, 33, 73], ⟨478, true, (73859/250000)⟩⟩, ⟨.polynomial 45, [11, 36, 71], ⟨189, true, (190569/500000)⟩⟩]
def state21 : List Endpoint := [⟨189, true, (190569/500000)⟩, ⟨478, true, (73859/250000)⟩, ⟨146, false, (484563/1000000)⟩, ⟨146, true, (142339/500000)⟩, ⟨69, true, (145883/500000)⟩, ⟨58, true, (400121/1000000)⟩, ⟨467, true, (49339/500000)⟩, ⟨68, true, (54321/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨189, true, (190569/500000)⟩, ⟨478, true, (73859/250000)⟩, ⟨146, false, (484563/1000000)⟩, ⟨146, true, (142339/500000)⟩, ⟨69, true, (145883/500000)⟩, ⟨58, true, (400121/1000000)⟩, ⟨467, true, (49339/500000)⟩, ⟨68, true, (54321/500000)⟩, ⟨79, true, (52883/500000)⟩, ⟨78, true, (77049/500000)⟩, ⟨168, true, (41167/250000)⟩, ⟨138, true, (119659/1000000)⟩, ⟨128, true, (7759/50000)⟩, ⟨18, true, (31821/250000)⟩, ⟨13, true, (112799/1000000)⟩, ⟨234, true, (12337/100000)⟩, ⟨169, true, (61879/200000)⟩, ⟨45, true, (152933/500000)⟩, ⟨34, true, (84711/250000)⟩, ⟨37, true, (166123/1000000)⟩, ⟨136, true, (239453/1000000)⟩, ⟨126, true, (45163/250000)⟩, ⟨69, false, (734823/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 21, 22, 24, 26, 27, 31, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 29, [16, 2], ⟨149, true, (40711/250000)⟩⟩, ⟨.polynomial 30, [2, 28], ⟨578, true, (6141/40000)⟩⟩, ⟨.polynomial 31, [17], ⟨123, true, (12337/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [37, 1, 12, 63, 61, 47, 3], ⟨179, true, (30893/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [26, 44, 12, 61, 21, 54, 52], ⟨457, true, (5997/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [34, 8, 25, 58, 57, 51], ⟨468, true, (51921/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [8, 48, 12, 53, 61, 27], ⟨127, true, (3629/31250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 49, 13, 54, 61, 27], ⟨137, true, (179153/1000000)⟩⟩]
def state22 : List Endpoint := [⟨137, true, (179153/1000000)⟩, ⟨127, true, (3629/31250)⟩, ⟨468, true, (51921/500000)⟩, ⟨457, true, (5997/50000)⟩, ⟨179, true, (30893/250000)⟩, ⟨123, true, (12337/100000)⟩, ⟨578, true, (6141/40000)⟩, ⟨149, true, (40711/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [10, 50, 14, 55, 54, 18], ⟨178, true, (103/625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [35, 19, 3, 12, 44, 67, 42], ⟨69, false, (183667/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 5,1, true⟩, [36, 20, 4, 13, 33, 35], ⟨156, false, (606949/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 1,8, true⟩, [37, 21, 5, 14, 37], ⟨168, false, (364469/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [38, 3, 13, 59, 38], ⟨478, false, (495189/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 54, 7, 19, 31, 32, 77], ⟨36, true, (30901/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,1, true⟩, [1, 55, 8, 20, 69, 7, 26], ⟨126, true, (181809/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 56, 9, 21, 69, 7, 26], ⟨136, true, (6/25)⟩⟩]
def state23 : List Endpoint := [⟨136, true, (6/25)⟩, ⟨126, true, (181809/1000000)⟩, ⟨36, true, (30901/200000)⟩, ⟨478, false, (495189/1000000)⟩, ⟨168, false, (364469/1000000)⟩, ⟨156, false, (606949/1000000)⟩, ⟨69, false, (183667/250000)⟩, ⟨178, true, (103/625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [3, 57, 10, 22, 62, 7], ⟨168, true, (5153/31250)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [6, 59, 60, 62, 82, 31, 3], ⟨37, true, (166937/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,8, false⟩, [7, 60, 61, 63, 23, 31, 25], ⟨78, true, (488/3125)⟩⟩, ⟨.polynomial 33, [5, 81, 72], ⟨34, true, (68101/200000)⟩⟩, ⟨.polynomial 34, [81, 80, 15], ⟨45, true, (15297/50000)⟩⟩, ⟨.polynomial 46, [81, 2, 19], ⟨58, true, (80537/200000)⟩⟩, ⟨.polynomial 35, [3, 30, 60], ⟨89, true, (177463/500000)⟩⟩, ⟨.polynomial 1, [49, 17, 6], ⟨146, false, (484251/1000000)⟩⟩]
def state24 : List Endpoint := [⟨146, false, (484251/1000000)⟩, ⟨89, true, (177463/500000)⟩, ⟨58, true, (80537/200000)⟩, ⟨45, true, (15297/50000)⟩, ⟨34, true, (68101/200000)⟩, ⟨78, true, (488/3125)⟩, ⟨37, true, (166937/1000000)⟩, ⟨168, true, (5153/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 37, [66, 20, 64], ⟨169, true, (77393/250000)⟩⟩, ⟨.polynomial 3, [22, 77, 81, 79, 49], ⟨234, true, (123421/1000000)⟩⟩, ⟨.polynomial 7, [92, 80, 89, 23, 57], ⟨13, true, (56453/500000)⟩⟩, ⟨.polynomial 8, [0, 73, 90, 38, 56], ⟨18, true, (127487/1000000)⟩⟩, ⟨.polynomial 9, [25, 74, 83, 39, 57], ⟨128, true, (19453/125000)⟩⟩, ⟨.polynomial 11, [76, 12, 75, 71, 5], ⟨178, true, (3299/20000)⟩⟩, ⟨.polynomial 12, [33, 71, 24, 72, 18], ⟨467, true, (1549/15625)⟩⟩, ⟨.polynomial 14, [87, 77, 2, 83, 61], ⟨138, true, (119721/1000000)⟩⟩]
def state25 : List Endpoint := [⟨138, true, (119721/1000000)⟩, ⟨467, true, (1549/15625)⟩, ⟨178, true, (3299/20000)⟩, ⟨128, true, (19453/125000)⟩, ⟨18, true, (127487/1000000)⟩, ⟨13, true, (56453/500000)⟩, ⟨234, true, (123421/1000000)⟩, ⟨169, true, (77393/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨138, true, (119721/1000000)⟩, ⟨467, true, (1549/15625)⟩, ⟨178, true, (3299/20000)⟩, ⟨128, true, (19453/125000)⟩, ⟨18, true, (127487/1000000)⟩, ⟨13, true, (56453/500000)⟩, ⟨234, true, (123421/1000000)⟩, ⟨169, true, (77393/250000)⟩, ⟨89, true, (177463/500000)⟩, ⟨58, true, (80537/200000)⟩, ⟨45, true, (15297/50000)⟩, ⟨34, true, (68101/200000)⟩, ⟨78, true, (488/3125)⟩, ⟨37, true, (166937/1000000)⟩, ⟨136, true, (6/25)⟩, ⟨126, true, (181809/1000000)⟩, ⟨478, false, (495189/1000000)⟩, ⟨69, false, (183667/250000)⟩, ⟨468, true, (51921/500000)⟩, ⟨179, true, (30893/250000)⟩, ⟨149, true, (40711/250000)⟩, ⟨69, true, (145883/500000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 19, 22, 26, 28, 31, 36, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [45, 40, 18, 2, 16], ⟨168, true, (2577/15625)⟩⟩, ⟨.polynomial 40, [44, 61, 21, 60, 48, 59, 23], ⟨79, true, (106021/1000000)⟩⟩, ⟨.polynomial 41, [40, 13, 10, 54, 23, 53, 29], ⟨68, true, (13673/125000)⟩⟩, ⟨.polynomial 44, [59, 1, 42], ⟨69, true, (292021/1000000)⟩⟩, ⟨.polynomial 25, [50, 5, 45], ⟨146, true, (17821/62500)⟩⟩, ⟨.polynomial 26, [30, 23, 4], ⟨146, false, (484219/1000000)⟩⟩, ⟨.polynomial 27, [7, 24, 46], ⟨478, true, (147989/500000)⟩⟩, ⟨.polynomial 45, [9, 26, 44], ⟨189, true, (190761/500000)⟩⟩]
def state26 : List Endpoint := [⟨189, true, (190761/500000)⟩, ⟨478, true, (147989/500000)⟩, ⟨146, false, (484219/1000000)⟩, ⟨146, true, (17821/62500)⟩, ⟨69, true, (292021/1000000)⟩, ⟨68, true, (13673/125000)⟩, ⟨79, true, (106021/1000000)⟩, ⟨168, true, (2577/15625)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [15, 2], ⟨149, true, (163041/1000000)⟩⟩, ⟨.polynomial 30, [2, 35], ⟨578, true, (153807/1000000)⟩⟩, ⟨.polynomial 31, [16], ⟨123, true, (123421/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [44, 1, 23, 70, 68, 54, 3], ⟨179, true, (123613/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [29, 51, 10, 68, 22, 61, 59], ⟨457, true, (23991/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [41, 8, 27, 65, 64, 58], ⟨468, true, (10389/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [8, 55, 15, 60, 68, 29], ⟨127, true, (116433/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 56, 16, 61, 68, 29], ⟨137, true, (35877/200000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (35877/200000)⟩, ⟨127, true, (116433/1000000)⟩, ⟨468, true, (10389/100000)⟩, ⟨457, true, (23991/200000)⟩, ⟨179, true, (123613/1000000)⟩, ⟨123, true, (123421/1000000)⟩, ⟨578, true, (153807/1000000)⟩, ⟨149, true, (163041/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [10, 57, 17, 62, 61, 15], ⟨178, true, (164967/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [42, 16, 3, 12, 51, 74, 49], ⟨69, false, (734593/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 5,1, true⟩, [43, 17, 4, 13, 40, 42], ⟨156, false, (75839/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 1,8, true⟩, [44, 18, 5, 14, 44], ⟨168, false, (363963/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [45, 3, 13, 66, 45], ⟨478, false, (247511/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 61, 7, 22, 32, 34, 84], ⟨36, true, (31003/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,1, true⟩, [1, 62, 8, 23, 76, 7, 25], ⟨126, true, (91071/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 63, 9, 24, 76, 7, 23], ⟨136, true, (60033/250000)⟩⟩]
def state28 : List Endpoint := [⟨136, true, (60033/250000)⟩, ⟨126, true, (91071/500000)⟩, ⟨36, true, (31003/200000)⟩, ⟨478, false, (247511/500000)⟩, ⟨168, false, (363963/1000000)⟩, ⟨156, false, (75839/125000)⟩, ⟨69, false, (734593/1000000)⟩, ⟨178, true, (164967/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [3, 64, 10, 25, 69, 7], ⟨168, true, (165003/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [6, 66, 67, 69, 89, 30, 3], ⟨37, true, (16711/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,8, false⟩, [7, 67, 68, 70, 35, 30, 23], ⟨78, true, (157117/1000000)⟩⟩, ⟨.polynomial 33, [5, 88, 79], ⟨34, true, (68203/200000)⟩⟩, ⟨.polynomial 34, [88, 87, 15], ⟨45, true, (61191/200000)⟩⟩, ⟨.polynomial 46, [88, 2, 19], ⟨58, true, (100981/250000)⟩⟩, ⟨.polynomial 35, [3, 28, 67], ⟨89, true, (178069/500000)⟩⟩, ⟨.polynomial 1, [56, 17, 6], ⟨146, false, (7564/15625)⟩⟩]
def state29 : List Endpoint := [⟨146, false, (7564/15625)⟩, ⟨89, true, (178069/500000)⟩, ⟨58, true, (100981/250000)⟩, ⟨45, true, (61191/200000)⟩, ⟨34, true, (68203/200000)⟩, ⟨78, true, (157117/1000000)⟩, ⟨37, true, (16711/100000)⟩, ⟨168, true, (165003/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨146, false, (7564/15625)⟩, ⟨89, true, (178069/500000)⟩, ⟨58, true, (100981/250000)⟩, ⟨45, true, (61191/200000)⟩, ⟨34, true, (68203/200000)⟩, ⟨78, true, (157117/1000000)⟩, ⟨37, true, (16711/100000)⟩, ⟨168, true, (165003/1000000)⟩, ⟨136, true, (60033/250000)⟩, ⟨126, true, (91071/500000)⟩, ⟨478, false, (247511/500000)⟩, ⟨168, false, (363963/1000000)⟩, ⟨69, false, (734593/1000000)⟩, ⟨468, true, (10389/100000)⟩, ⟨179, true, (123613/1000000)⟩, ⟨123, true, (123421/1000000)⟩, ⟨149, true, (163041/1000000)⟩, ⟨146, true, (17821/62500)⟩, ⟨69, true, (292021/1000000)⟩, ⟨138, true, (119721/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 18, 20, 21, 23, 27, 28, 32, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 37, [39, 14, 37], ⟨169, true, (309613/1000000)⟩⟩, ⟨.polynomial 3, [16, 50, 54, 52, 22], ⟨234, true, (123429/1000000)⟩⟩, ⟨.polynomial 7, [65, 53, 62, 17, 30], ⟨13, true, (112923/1000000)⟩⟩, ⟨.polynomial 8, [0, 46, 63, 22, 29], ⟨18, true, (797/6250)⟩⟩, ⟨.polynomial 9, [19, 47, 56, 23, 30], ⟨128, true, (31139/200000)⟩⟩, ⟨.polynomial 11, [49, 12, 48, 44, 5], ⟨178, true, (165023/1000000)⟩⟩, ⟨.polynomial 12, [23, 44, 19, 45, 17], ⟨467, true, (24851/250000)⟩⟩, ⟨.polynomial 14, [60, 50, 2, 56, 34], ⟨138, true, (119731/1000000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (119731/1000000)⟩, ⟨467, true, (24851/250000)⟩, ⟨178, true, (165023/1000000)⟩, ⟨128, true, (31139/200000)⟩, ⟨18, true, (797/6250)⟩, ⟨13, true, (112923/1000000)⟩, ⟨234, true, (123429/1000000)⟩, ⟨169, true, (309613/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 15, [51, 46, 21, 2, 18], ⟨168, true, (33003/200000)⟩⟩, ⟨.polynomial 40, [50, 67, 25, 66, 54, 65, 29], ⟨79, true, (106081/1000000)⟩⟩, ⟨.polynomial 41, [46, 14, 11, 60, 28, 59, 35], ⟨68, true, (109603/1000000)⟩⟩, ⟨.polynomial 44, [65, 1, 48], ⟨69, true, (292081/1000000)⟩⟩, ⟨.polynomial 25, [56, 5, 51], ⟨146, true, (71351/250000)⟩⟩, ⟨.polynomial 26, [36, 26, 4], ⟨146, false, (121021/250000)⟩⟩, ⟨.polynomial 27, [7, 27, 52], ⟨478, true, (148147/500000)⟩⟩, ⟨.polynomial 45, [9, 29, 50], ⟨189, true, (95409/250000)⟩⟩]
def state31 : List Endpoint := [⟨189, true, (95409/250000)⟩, ⟨478, true, (148147/500000)⟩, ⟨146, false, (121021/250000)⟩, ⟨146, true, (71351/250000)⟩, ⟨69, true, (292081/1000000)⟩, ⟨68, true, (109603/1000000)⟩, ⟨79, true, (106081/1000000)⟩, ⟨168, true, (33003/200000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 29, [15, 2], ⟨149, true, (5097/31250)⟩⟩, ⟨.polynomial 30, [2, 41], ⟨578, true, (153971/1000000)⟩⟩, ⟨.polynomial 31, [16], ⟨123, true, (123429/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [50, 1, 24, 76, 74, 60, 3], ⟨179, true, (989/8000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [32, 57, 10, 74, 23, 67, 65], ⟨457, true, (2999/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [47, 8, 29, 71, 70, 64], ⟨468, true, (103919/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [8, 61, 15, 66, 74, 31], ⟨127, true, (116529/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 62, 16, 67, 74, 31], ⟨137, true, (179461/1000000)⟩⟩]
def state32 : List Endpoint := [⟨137, true, (179461/1000000)⟩, ⟨127, true, (116529/1000000)⟩, ⟨468, true, (103919/1000000)⟩, ⟨457, true, (2999/25000)⟩, ⟨179, true, (989/8000)⟩, ⟨123, true, (123429/1000000)⟩, ⟨578, true, (153971/1000000)⟩, ⟨149, true, (5097/31250)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [10, 63, 17, 68, 67, 15], ⟨178, true, (16503/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [48, 16, 3, 12, 57, 80, 55], ⟨69, false, (734551/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 5,1, true⟩, [49, 17, 4, 13, 46, 48], ⟨156, false, (303309/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 1,8, true⟩, [50, 18, 5, 14, 50], ⟨168, false, (181833/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [51, 3, 13, 72, 51], ⟨478, false, (494959/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 67, 7, 22, 33, 35, 90], ⟨36, true, (3879/25000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,1, true⟩, [1, 68, 8, 23, 82, 7, 25], ⟨126, true, (36449/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 69, 9, 24, 82, 7, 23], ⟨136, true, (240173/1000000)⟩⟩]
def state33 : List Endpoint := [⟨136, true, (240173/1000000)⟩, ⟨126, true, (36449/200000)⟩, ⟨36, true, (3879/25000)⟩, ⟨478, false, (494959/1000000)⟩, ⟨168, false, (181833/500000)⟩, ⟨156, false, (303309/500000)⟩, ⟨69, false, (734551/1000000)⟩, ⟨178, true, (16503/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [3, 70, 10, 25, 75, 7], ⟨168, true, (165047/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [6, 72, 73, 75, 95, 30, 3], ⟨37, true, (167153/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,8, false⟩, [7, 73, 74, 76, 36, 30, 23], ⟨78, true, (157471/1000000)⟩⟩, ⟨.polynomial 33, [5, 94, 85], ⟨34, true, (8529/25000)⟩⟩, ⟨.polynomial 34, [94, 93, 15], ⟨45, true, (7649/25000)⟩⟩, ⟨.polynomial 46, [94, 2, 19], ⟨58, true, (202221/500000)⟩⟩, ⟨.polynomial 35, [3, 28, 73], ⟨89, true, (44569/125000)⟩⟩, ⟨.polynomial 1, [62, 17, 6], ⟨146, false, (484023/1000000)⟩⟩]
def state34 : List Endpoint := [⟨146, false, (484023/1000000)⟩, ⟨89, true, (44569/125000)⟩, ⟨58, true, (202221/500000)⟩, ⟨45, true, (7649/25000)⟩, ⟨34, true, (8529/25000)⟩, ⟨78, true, (157471/1000000)⟩, ⟨37, true, (167153/1000000)⟩, ⟨168, true, (165047/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨146, false, (484023/1000000)⟩, ⟨89, true, (44569/125000)⟩, ⟨58, true, (202221/500000)⟩, ⟨45, true, (7649/25000)⟩, ⟨34, true, (8529/25000)⟩, ⟨78, true, (157471/1000000)⟩, ⟨37, true, (167153/1000000)⟩, ⟨168, true, (165047/1000000)⟩, ⟨136, true, (240173/1000000)⟩, ⟨126, true, (36449/200000)⟩, ⟨478, false, (494959/1000000)⟩, ⟨168, false, (181833/500000)⟩, ⟨69, false, (734551/1000000)⟩, ⟨468, true, (103919/1000000)⟩, ⟨179, true, (989/8000)⟩, ⟨123, true, (123429/1000000)⟩, ⟨149, true, (5097/31250)⟩, ⟨146, true, (71351/250000)⟩, ⟨69, true, (292081/1000000)⟩, ⟨138, true, (119731/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨138, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 18, 20, 21, 23, 27, 28, 32, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 37, [39, 14, 37], ⟨169, true, (2477/8000)⟩⟩, ⟨.polynomial 3, [16, 50, 54, 52, 22], ⟨234, true, (12343/100000)⟩⟩, ⟨.polynomial 7, [65, 53, 62, 17, 30], ⟨13, true, (4517/40000)⟩⟩, ⟨.polynomial 8, [0, 46, 63, 22, 29], ⟨18, true, (31881/250000)⟩⟩, ⟨.polynomial 9, [19, 47, 56, 23, 30], ⟨128, true, (77853/500000)⟩⟩, ⟨.polynomial 11, [49, 12, 48, 44, 5], ⟨178, true, (2579/15625)⟩⟩, ⟨.polynomial 12, [23, 44, 19, 45, 17], ⟨467, true, (99561/1000000)⟩⟩, ⟨.polynomial 14, [60, 50, 2, 56, 34], ⟨138, true, (119733/1000000)⟩⟩]
def state35 : List Endpoint := [⟨138, true, (119733/1000000)⟩, ⟨467, true, (99561/1000000)⟩, ⟨178, true, (2579/15625)⟩, ⟨128, true, (77853/500000)⟩, ⟨18, true, (31881/250000)⟩, ⟨13, true, (4517/40000)⟩, ⟨234, true, (12343/100000)⟩, ⟨169, true, (2477/8000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 15, [51, 46, 21, 2, 18], ⟨168, true, (41263/250000)⟩⟩, ⟨.polynomial 40, [50, 67, 25, 66, 54, 65, 29], ⟨79, true, (1061/10000)⟩⟩, ⟨.polynomial 41, [46, 14, 11, 60, 28, 59, 35], ⟨68, true, (109671/1000000)⟩⟩, ⟨.polynomial 44, [65, 1, 48], ⟨69, true, (2921/10000)⟩⟩, ⟨.polynomial 25, [56, 5, 51], ⟨146, true, (285561/1000000)⟩⟩, ⟨.polynomial 26, [36, 26, 4], ⟨146, false, (242009/500000)⟩⟩, ⟨.polynomial 27, [7, 27, 52], ⟨478, true, (1853/6250)⟩⟩, ⟨.polynomial 45, [9, 29, 50], ⟨189, true, (381681/1000000)⟩⟩]
def state36 : List Endpoint := [⟨189, true, (381681/1000000)⟩, ⟨478, true, (1853/6250)⟩, ⟨146, false, (242009/500000)⟩, ⟨146, true, (285561/1000000)⟩, ⟨69, true, (2921/10000)⟩, ⟨68, true, (109671/1000000)⟩, ⟨79, true, (1061/10000)⟩, ⟨168, true, (41263/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 29, [15, 2], ⟨149, true, (16313/100000)⟩⟩, ⟨.polynomial 30, [2, 41], ⟨578, true, (38517/250000)⟩⟩, ⟨.polynomial 31, [16], ⟨123, true, (12343/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [50, 1, 24, 76, 74, 60, 3], ⟨179, true, (12363/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [32, 57, 10, 74, 23, 67, 65], ⟨457, true, (59981/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [47, 8, 29, 71, 70, 64], ⟨468, true, (20787/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [8, 61, 15, 66, 74, 31], ⟨127, true, (23313/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 62, 16, 67, 74, 31], ⟨137, true, (179493/1000000)⟩⟩]
def state37 : List Endpoint := [⟨137, true, (179493/1000000)⟩, ⟨127, true, (23313/200000)⟩, ⟨468, true, (20787/200000)⟩, ⟨457, true, (59981/500000)⟩, ⟨179, true, (12363/100000)⟩, ⟨123, true, (12343/100000)⟩, ⟨578, true, (38517/250000)⟩, ⟨149, true, (16313/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [10, 63, 17, 68, 67, 15], ⟨178, true, (165059/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [48, 16, 3, 12, 57, 80, 55], ⟨69, false, (734529/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 5,1, true⟩, [49, 17, 4, 13, 46, 48], ⟨156, false, (303287/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 1,8, true⟩, [50, 18, 5, 14, 50], ⟨168, false, (363493/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [51, 3, 13, 72, 51], ⟨478, false, (49493/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 67, 7, 22, 33, 35, 90], ⟨36, true, (77601/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,1, true⟩, [1, 68, 8, 23, 82, 7, 25], ⟨126, true, (36457/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 69, 9, 24, 82, 7, 23], ⟨136, true, (24019/100000)⟩⟩]
def state38 : List Endpoint := [⟨136, true, (24019/100000)⟩, ⟨126, true, (36457/200000)⟩, ⟨36, true, (77601/500000)⟩, ⟨478, false, (49493/100000)⟩, ⟨168, false, (363493/1000000)⟩, ⟨156, false, (303287/500000)⟩, ⟨69, false, (734529/1000000)⟩, ⟨178, true, (165059/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [3, 70, 10, 25, 75, 7], ⟨168, true, (41267/250000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [6, 72, 73, 75, 95, 30, 3], ⟨37, true, (33433/200000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,8, false⟩, [7, 73, 74, 76, 36, 30, 23], ⟨78, true, (78801/500000)⟩⟩, ⟨.polynomial 33, [5, 94, 85], ⟨34, true, (170601/500000)⟩⟩, ⟨.polynomial 34, [94, 93, 15], ⟨45, true, (152981/500000)⟩⟩, ⟨.polynomial 46, [94, 2, 19], ⟨58, true, (40467/100000)⟩⟩, ⟨.polynomial 35, [3, 28, 73], ⟨89, true, (178351/500000)⟩⟩, ⟨.polynomial 1, [62, 17, 6], ⟨146, false, (241993/500000)⟩⟩]
def state39 : List Endpoint := [⟨146, false, (241993/500000)⟩, ⟨89, true, (178351/500000)⟩, ⟨58, true, (40467/100000)⟩, ⟨45, true, (152981/500000)⟩, ⟨34, true, (170601/500000)⟩, ⟨78, true, (78801/500000)⟩, ⟨37, true, (33433/200000)⟩, ⟨168, true, (41267/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨146, false, (241993/500000)⟩, ⟨89, true, (178351/500000)⟩, ⟨58, true, (40467/100000)⟩, ⟨45, true, (152981/500000)⟩, ⟨34, true, (170601/500000)⟩, ⟨78, true, (78801/500000)⟩, ⟨37, true, (33433/200000)⟩, ⟨168, true, (41267/250000)⟩, ⟨136, true, (24019/100000)⟩, ⟨126, true, (36457/200000)⟩, ⟨478, false, (49493/100000)⟩, ⟨168, false, (363493/1000000)⟩, ⟨69, false, (734529/1000000)⟩, ⟨468, true, (20787/200000)⟩, ⟨179, true, (12363/100000)⟩, ⟨123, true, (12343/100000)⟩, ⟨149, true, (16313/100000)⟩, ⟨146, true, (285561/1000000)⟩, ⟨69, true, (2921/10000)⟩, ⟨138, true, (119733/1000000)⟩, ⟨234, true, (12343/100000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 18, 20, 21, 23, 27, 28, 32, 38, 60, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 37, [38, 14, 36], ⟨169, true, (30963/100000)⟩⟩, ⟨.polynomial 7, [63, 51, 60, 16, 28], ⟨13, true, (56463/500000)⟩⟩, ⟨.polynomial 8, [0, 44, 61, 21, 28], ⟨18, true, (63763/500000)⟩⟩, ⟨.polynomial 9, [18, 45, 54, 22, 29], ⟨128, true, (38927/250000)⟩⟩, ⟨.polynomial 11, [47, 11, 46, 42, 4], ⟨178, true, (165073/1000000)⟩⟩, ⟨.polynomial 12, [22, 42, 18, 43, 16], ⟨467, true, (24913/250000)⟩⟩, ⟨.polynomial 15, [48, 43, 19, 1, 16], ⟨168, true, (165071/1000000)⟩⟩, ⟨.polynomial 40, [47, 64, 23, 63, 51, 62, 28], ⟨79, true, (26527/250000)⟩⟩]
def state40 : List Endpoint := [⟨79, true, (26527/250000)⟩, ⟨168, true, (165071/1000000)⟩, ⟨467, true, (24913/250000)⟩, ⟨178, true, (165073/1000000)⟩, ⟨128, true, (38927/250000)⟩, ⟨18, true, (63763/500000)⟩, ⟨13, true, (56463/500000)⟩, ⟨169, true, (30963/100000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 41, [43, 12, 9, 57, 26, 56, 33], ⟨68, true, (21939/200000)⟩⟩, ⟨.polynomial 44, [62, 1, 45], ⟨69, true, (73027/250000)⟩⟩, ⟨.polynomial 25, [53, 4, 48], ⟨146, true, (71413/250000)⟩⟩, ⟨.polynomial 26, [34, 24, 4], ⟨146, false, (483983/1000000)⟩⟩, ⟨.polynomial 27, [6, 25, 49], ⟨478, true, (296587/1000000)⟩⟩, ⟨.polynomial 45, [8, 27, 47], ⟨189, true, (381703/1000000)⟩⟩, ⟨.polynomial 29, [13, 2], ⟨149, true, (163143/1000000)⟩⟩, ⟨.polynomial 30, [2, 39], ⟨578, true, (154123/1000000)⟩⟩]
def state41 : List Endpoint := [⟨578, true, (154123/1000000)⟩, ⟨149, true, (163143/1000000)⟩, ⟨189, true, (381703/1000000)⟩, ⟨478, true, (296587/1000000)⟩, ⟨146, false, (483983/1000000)⟩, ⟨146, true, (71413/250000)⟩, ⟨69, true, (73027/250000)⟩, ⟨68, true, (21939/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [46, 0, 21, 72, 70, 56, 2], ⟨179, true, (7727/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [29, 53, 9, 70, 20, 63, 61], ⟨457, true, (119963/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [44, 7, 26, 67, 66, 60], ⟨468, true, (20789/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [7, 57, 13, 62, 70, 28], ⟨127, true, (116581/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 58, 14, 63, 70, 28], ⟨137, true, (179509/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [9, 59, 15, 64, 63, 14], ⟨178, true, (6603/40000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [45, 15, 3, 11, 53, 76, 51], ⟨69, false, (146903/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 5,1, true⟩, [46, 16, 4, 12, 44, 45], ⟨156, false, (606549/1000000)⟩⟩]
def state42 : List Endpoint := [⟨156, false, (606549/1000000)⟩, ⟨69, false, (146903/200000)⟩, ⟨178, true, (6603/40000)⟩, ⟨137, true, (179509/1000000)⟩, ⟨127, true, (116581/1000000)⟩, ⟨468, true, (20789/200000)⟩, ⟨457, true, (119963/1000000)⟩, ⟨179, true, (7727/62500)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,1,8), 6, 1,8, true⟩, [47, 17, 5, 13, 47], ⟨168, false, (5678/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [48, 3, 12, 68, 48], ⟨478, false, (247457/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 63, 7, 20, 30, 32, 86], ⟨36, true, (9701/62500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,1, true⟩, [1, 64, 8, 21, 78, 7, 23], ⟨126, true, (36461/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 65, 9, 22, 78, 7, 47], ⟨136, true, (120099/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [3, 66, 10, 23, 71, 7], ⟨168, true, (4127/25000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,3, false⟩, [6, 68, 69, 71, 91, 28, 3], ⟨37, true, (16717/100000)⟩⟩, ⟨.barycentric ⟨(5,1,6), 7, 0,8, false⟩, [7, 69, 70, 72, 33, 28, 22], ⟨78, true, (19707/125000)⟩⟩]
def state43 : List Endpoint := [⟨78, true, (19707/125000)⟩, ⟨37, true, (16717/100000)⟩, ⟨168, true, (4127/25000)⟩, ⟨136, true, (120099/500000)⟩, ⟨126, true, (36461/200000)⟩, ⟨36, true, (9701/62500)⟩, ⟨478, false, (247457/500000)⟩, ⟨168, false, (5678/15625)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨78, true, (19707/125000)⟩, ⟨37, true, (16717/100000)⟩, ⟨168, true, (4127/25000)⟩, ⟨136, true, (120099/500000)⟩, ⟨126, true, (36461/200000)⟩, ⟨36, true, (9701/62500)⟩, ⟨478, false, (247457/500000)⟩, ⟨168, false, (5678/15625)⟩, ⟨69, false, (146903/200000)⟩, ⟨468, true, (20789/200000)⟩, ⟨457, true, (119963/1000000)⟩, ⟨179, true, (7727/62500)⟩, ⟨578, true, (154123/1000000)⟩, ⟨149, true, (163143/1000000)⟩, ⟨146, true, (71413/250000)⟩, ⟨69, true, (73027/250000)⟩, ⟨79, true, (26527/250000)⟩, ⟨128, true, (38927/250000)⟩, ⟨18, true, (63763/500000)⟩, ⟨123, true, (12343/100000)⟩, ⟨138, true, (119733/1000000)⟩, ⟨234, true, (12343/100000)⟩, ⟨145, false, (153/500)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 9, 13, 14, 15, 16, 17, 21, 22, 24, 28, 29, 47, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 33, [5, 57, 48], ⟨34, true, (10663/31250)⟩⟩, ⟨.polynomial 34, [57, 56, 11], ⟨45, true, (305963/1000000)⟩⟩, ⟨.polynomial 46, [57, 2, 14], ⟨58, true, (404779/1000000)⟩⟩, ⟨.polynomial 35, [3, 19, 36], ⟨89, true, (89191/250000)⟩⟩, ⟨.polynomial 1, [28, 13, 6], ⟨146, false, (120991/250000)⟩⟩, ⟨.polynomial 37, [42, 16, 40], ⟨169, true, (4838/15625)⟩⟩, ⟨.polynomial 11, [48, 8, 47, 43, 1], ⟨178, true, (165083/1000000)⟩⟩, ⟨.polynomial 12, [21, 43, 16, 44, 14], ⟨467, true, (49853/500000)⟩⟩]
def state44 : List Endpoint := [⟨467, true, (49853/500000)⟩, ⟨178, true, (165083/1000000)⟩, ⟨169, true, (4838/15625)⟩, ⟨146, false, (120991/250000)⟩, ⟨89, true, (89191/250000)⟩, ⟨58, true, (404779/1000000)⟩, ⟨45, true, (305963/1000000)⟩, ⟨34, true, (10663/31250)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 15, [49, 44, 17, 1, 14], ⟨168, true, (82541/500000)⟩⟩, ⟨.polynomial 40, [48, 65, 22, 64, 52, 63, 31], ⟨79, true, (1658/15625)⟩⟩, ⟨.polynomial 41, [44, 9, 6, 58, 25, 57, 36], ⟨68, true, (13713/125000)⟩⟩, ⟨.polynomial 44, [63, 1, 46], ⟨69, true, (18257/62500)⟩⟩, ⟨.polynomial 25, [54, 4, 49], ⟨146, true, (142853/500000)⟩⟩, ⟨.polynomial 26, [37, 22, 4], ⟨146, false, (241981/500000)⟩⟩, ⟨.polynomial 27, [6, 23, 50], ⟨478, true, (296651/1000000)⟩⟩, ⟨.polynomial 45, [8, 26, 48], ⟨189, true, (76343/200000)⟩⟩]
def state45 : List Endpoint := [⟨189, true, (76343/200000)⟩, ⟨478, true, (296651/1000000)⟩, ⟨146, false, (241981/500000)⟩, ⟨146, true, (142853/500000)⟩, ⟨69, true, (18257/62500)⟩, ⟨68, true, (13713/125000)⟩, ⟨79, true, (1658/15625)⟩, ⟨168, true, (82541/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 29, [10, 2], ⟨149, true, (3263/20000)⟩⟩, ⟨.polynomial 30, [2, 42], ⟨578, true, (154157/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 1,9, true⟩, [48, 0, 18, 73, 71, 57, 2], ⟨179, true, (123633/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [27, 54, 9, 71, 17, 64, 62], ⟨457, true, (29991/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [47, 7, 23, 68, 67, 61], ⟨468, true, (103951/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [7, 58, 13, 63, 71, 25], ⟨127, true, (11659/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [8, 59, 14, 64, 71, 25], ⟨137, true, (179519/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [9, 60, 15, 65, 64, 14], ⟨178, true, (41271/250000)⟩⟩]
def state46 : List Endpoint := [⟨178, true, (41271/250000)⟩, ⟨137, true, (179519/1000000)⟩, ⟨127, true, (11659/100000)⟩, ⟨468, true, (103951/1000000)⟩, ⟨457, true, (29991/250000)⟩, ⟨179, true, (123633/1000000)⟩, ⟨578, true, (154157/1000000)⟩, ⟨149, true, (3263/20000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [48, 15, 3, 11, 45, 43, 75], ⟨236, true, (1623/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 5,1, true⟩, [49, 16, 4, 12, 47, 48], ⟨156, false, (121307/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 1,8, true⟩, [50, 17, 5, 13, 50], ⟨168, false, (90833/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [51, 3, 12, 69, 51], ⟨478, false, (98981/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 64, 7, 20, 27, 29, 87], ⟨36, true, (77611/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,1, true⟩, [1, 65, 8, 21, 79, 7, 46], ⟨126, true, (45579/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 66, 9, 22, 79, 7, 50], ⟨136, true, (240203/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [3, 67, 10, 23, 72, 7], ⟨168, true, (165087/1000000)⟩⟩]
def state47 : List Endpoint := [⟨168, true, (165087/1000000)⟩, ⟨136, true, (240203/1000000)⟩, ⟨126, true, (45579/250000)⟩, ⟨36, true, (77611/500000)⟩, ⟨478, false, (98981/200000)⟩, ⟨168, false, (90833/250000)⟩, ⟨156, false, (121307/200000)⟩, ⟨236, true, (1623/15625)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨168, true, (165087/1000000)⟩, ⟨136, true, (240203/1000000)⟩, ⟨126, true, (45579/250000)⟩, ⟨36, true, (77611/500000)⟩, ⟨478, false, (98981/200000)⟩, ⟨168, false, (90833/250000)⟩, ⟨156, false, (121307/200000)⟩, ⟨236, true, (1623/15625)⟩, ⟨178, true, (41271/250000)⟩, ⟨468, true, (103951/1000000)⟩, ⟨457, true, (29991/250000)⟩, ⟨179, true, (123633/1000000)⟩, ⟨149, true, (3263/20000)⟩, ⟨146, true, (142853/500000)⟩, ⟨69, true, (18257/62500)⟩, ⟨68, true, (13713/125000)⟩, ⟨79, true, (1658/15625)⟩, ⟨58, true, (404779/1000000)⟩, ⟨128, true, (38927/250000)⟩, ⟨18, true, (63763/500000)⟩, ⟨123, true, (12343/100000)⟩, ⟨138, true, (119733/1000000)⟩, ⟨234, true, (12343/100000)⟩, ⟨148, false, (189/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 19, 20, 21, 22, 29, 49, 50, 51, 52, 53, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 86, 87, 88, 89, 90, 92, 93] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(5,1,6), 7, 0,8, false⟩, [6, 34, 35, 37, 17, 19, 15], ⟨78, true, (1971/12500)⟩⟩, ⟨.polynomial 33, [4, 52, 45], ⟨34, true, (170611/500000)⟩⟩, ⟨.polynomial 34, [52, 51, 12], ⟨45, true, (76491/250000)⟩⟩, ⟨.polynomial 35, [2, 19, 33], ⟨89, true, (44599/125000)⟩⟩, ⟨.polynomial 1, [27, 13, 4], ⟨146, false, (483951/1000000)⟩⟩, ⟨.polynomial 37, [39, 16, 37], ⟨169, true, (309633/1000000)⟩⟩, ⟨.polynomial 47, [14, 17, 36], ⟨189, true, (381717/1000000)⟩⟩, ⟨.polynomial 38, [53, 41, 9, 46, 2], ⟨127, true, (23319/200000)⟩⟩]
def state48 : List Endpoint := [⟨127, true, (23319/200000)⟩, ⟨189, true, (381717/1000000)⟩, ⟨169, true, (309633/1000000)⟩, ⟨146, false, (483951/1000000)⟩, ⟨89, true, (44599/125000)⟩, ⟨45, true, (76491/250000)⟩, ⟨34, true, (170611/500000)⟩, ⟨78, true, (1971/12500)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 10, [53, 42, 9, 47, 3], ⟨137, true, (44881/250000)⟩⟩, ⟨.polynomial 11, [48, 9, 47, 43, 4], ⟨178, true, (165089/1000000)⟩⟩, ⟨.polynomial 12, [23, 43, 19, 44, 15], ⟨467, true, (49869/500000)⟩⟩, ⟨.polynomial 13, [24, 42, 20, 5, 16], ⟨469, true, (161717/1000000)⟩⟩, ⟨.polynomial 48, [33, 43, 54, 5, 17], ⟨389, true, (128353/1000000)⟩⟩, ⟨.polynomial 15, [51, 46, 22, 3, 17], ⟨168, true, (5159/31250)⟩⟩, ⟨.polynomial 41, [45, 12, 10, 58, 28, 57, 38], ⟨68, true, (27427/250000)⟩⟩, ⟨.polynomial 49, [57, 27, 46, 60, 2, 28, 38], ⟨369, true, (30913/200000)⟩⟩]
def state49 : List Endpoint := [⟨369, true, (30913/200000)⟩, ⟨68, true, (27427/250000)⟩, ⟨168, true, (5159/31250)⟩, ⟨389, true, (128353/1000000)⟩, ⟨469, true, (161717/1000000)⟩, ⟨467, true, (49869/500000)⟩, ⟨178, true, (165089/1000000)⟩, ⟨137, true, (44881/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 50, [67, 1, 25], ⟨48, true, (306659/1000000)⟩⟩, ⟨.polynomial 25, [56, 6, 51], ⟨146, true, (142869/500000)⟩⟩, ⟨.polynomial 26, [41, 27, 4], ⟨146, false, (9679/20000)⟩⟩, ⟨.polynomial 51, [58, 42, 9], ⟨478, false, (4949/10000)⟩⟩, ⟨.polynomial 27, [9, 29, 53], ⟨478, true, (296689/1000000)⟩⟩, ⟨.polynomial 28, [30, 9, 52], ⟨489, true, (89667/250000)⟩⟩, ⟨.polynomial 45, [12, 33, 52], ⟨189, true, (190861/500000)⟩⟩, ⟨.polynomial 29, [17, 4], ⟨149, true, (32631/200000)⟩⟩]
def state50 : List Endpoint := [⟨149, true, (32631/200000)⟩, ⟨189, true, (190861/500000)⟩, ⟨489, true, (89667/250000)⟩, ⟨478, true, (296689/1000000)⟩, ⟨478, false, (4949/10000)⟩, ⟨146, false, (9679/20000)⟩, ⟨146, true, (142869/500000)⟩, ⟨48, true, (306659/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨149, true, (32631/200000)⟩, ⟨189, true, (190861/500000)⟩, ⟨489, true, (89667/250000)⟩, ⟨478, true, (296689/1000000)⟩, ⟨478, false, (4949/10000)⟩, ⟨146, false, (9679/20000)⟩, ⟨146, true, (142869/500000)⟩, ⟨48, true, (306659/1000000)⟩, ⟨369, true, (30913/200000)⟩, ⟨467, true, (49869/500000)⟩, ⟨178, true, (165089/1000000)⟩, ⟨137, true, (44881/250000)⟩, ⟨127, true, (23319/200000)⟩, ⟨169, true, (309633/1000000)⟩, ⟨45, true, (76491/250000)⟩, ⟨136, true, (240203/1000000)⟩, ⟨236, true, (1623/15625)⟩, ⟨128, true, (38927/250000)⟩, ⟨18, true, (63763/500000)⟩, ⟨123, true, (12343/100000)⟩, ⟨138, true, (119733/1000000)⟩, ⟨234, true, (12343/100000)⟩, ⟨134, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 15, 16, 18, 21, 25, 31, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 55, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,1, false⟩, [22, 6, 15, 37, 24, 23], ⟨126, false, (356457/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [23, 7, 16, 38, 37, 32], ⟨468, true, (51977/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 31, 11, 34, 23, 21, 18], ⟨237, true, (111661/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,1, true⟩, [7, 31, 1, 12, 47, 44, 21], ⟨16, true, (13491/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,1, true⟩, [8, 32, 2, 13, 43, 16, 21], ⟨126, true, (91161/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [9, 33, 3, 14, 43, 16, 25], ⟨136, true, (120103/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [10, 34, 4, 15, 37, 16], ⟨168, true, (165091/1000000)⟩⟩]
def state51 : List Endpoint := [⟨168, true, (165091/1000000)⟩, ⟨136, true, (120103/500000)⟩, ⟨126, true, (91161/500000)⟩, ⟨16, true, (13491/100000)⟩, ⟨237, true, (111661/1000000)⟩, ⟨468, true, (51977/500000)⟩, ⟨126, false, (356457/500000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-306659/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor3 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-89667/250000),[])]
def factor4 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-347/500),[])]
def factor5 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-190861/500000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-1623/15625),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-13491/100000),[])]
def factor8 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-111661/1000000),[])]
def factor9 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-296689/1000000),[])]
def factor10 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-49869/500000),[])]
def factor11 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-165089/1000000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-142869/500000),[])]
def factor15 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-91161/500000),[])]
def factor16 : Polynomial := [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-30913/200000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def rel : Relation := Relation.quad (3,4,9,1) [6, 7] false
end CoordinateRelation22
def factor22 : Polynomial := [(1,[13]), (-1,[3, 12]), (1,[2, 3]), (1,[5, 12]), (-1,[2, 5]), ((-93/125),[])]
namespace CoordinateRelation23
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation23
def factor23 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation24
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation24
def factor24 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
namespace CoordinateRelation25
def rel : Relation := Relation.quad (4,9,1,8) [6, 7] false
end CoordinateRelation25
def factor25 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[3, 10]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-93/125),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (1,8,6,9) [7] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[6, 11]), (1,[7, 10]), (-1,[5, 10]), (1,[6, 13]), (-1,[7, 12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation27
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation27
def factor27 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation28
def terms : SignedPoly := earSupportTerms (3,8,4,5,0) true (135233641/100000000)
end CoordinateRelation28
def factor28 : Polynomial := [((220/251),[2, 11]), ((11943643891/25100000000),[0, 2]), ((-11943643891/25100000000),[0, 10]), ((-135233641/100000000),[4, 11]), ((135233641/100000000),[10]), ((-135233641/100000000),[2])]
namespace CoordinateRelation29
def terms : SignedPoly := earSupportTerms (0,4,5,9,1) true (135233641/100000000)
end CoordinateRelation29
def factor29 : Polynomial := [((189/251),[5, 12]), ((15043643891/25100000000),[0, 12]), ((-135233641/100000000),[5]), ((135233641/100000000),[13]), ((-135233641/100000000),[3, 12])]
namespace CoordinateRelation30
def terms : SignedPoly := earSupportTerms (2,3,8,6,1) true (103245921/100000000)
end CoordinateRelation30
def factor30 : Polynomial := [((-31954521/100000000),[2, 5]), ((31954521/100000000),[1, 5]), ((103245921/100000000),[2, 7]), ((-103245921/100000000),[1, 7])]
def factor31 : Polynomial := [((173509/250000),[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])]
def factor32 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-32631/200000),[])]
def factor33 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-51977/500000),[])]
def factor36 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-309633/1000000),[])]
def factor37 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-120103/500000),[])]
def factor38 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor39 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((4949/10000),[])]
def factor40 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-44881/250000),[])]
def factor41 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor42 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
def factor43 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-165091/1000000),[])]
def factor44 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor47 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation48
def rel : Relation := Relation.quad (4,5,7,8) [6] false
end CoordinateRelation48
def factor48 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[8]), ((551/1000),[]), (1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10])]
def factor49 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor50 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor51 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor52 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (306659/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((306659/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (89667/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((89667/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (190861/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((190861/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (1623/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((1623/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (13491/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((13491/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (111661/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((111661/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (296689/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((296689/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (49869/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((49869/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (165089/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((165089/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (142869/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((142869/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (91161/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((91161/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (30913/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((30913/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,4,9,1) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation23.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation23.rel.index facts true).getD [] = (CoordinateRelation23.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.rel.terms) hs (by decide +kernel) hr
    unfold factor23
    norm_num [CoordinateRelation23.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation24.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation24.rel.index facts true).getD [] = (CoordinateRelation24.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation24.rel.terms) hs (by decide +kernel) hr
    unfold factor24
    norm_num [CoordinateRelation24.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,1,8) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (1,8,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := signed_clause hs CoordinateRelation27.terms (by simpa [CoordinateRelation27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation27.terms) hs (by decide +kernel) hr
    unfold factor27
    norm_num [CoordinateRelation27.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 5 0 true (3049/10000) (3049/10000) (5531/10000) (135233641/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,0) true (5531/10000) (76491/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (76491/250000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    have hU := hb (⟨35, false, (220/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,5)) ≤ (((220/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 0 4 5 9 1 true (5531/10000) (3049/10000) (3049/10000) (135233641/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (0,4,5) true (5531/10000) (76491/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (76491/250000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.terms) hs (by decide +kernel) hr
    have hU := hb (⟨14, false, (189/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((189/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (0,1,9)) :=
      Bracket.read_sound (b := (0,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (0,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor29
    norm_num [CoordinateRelation29.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 2 3 8 6 1 true (3049/10000) (3049/10000) (4063/10000) (103245921/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,8) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨238, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,6) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,6,1) true (4063/10000) (165091/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨168, true, (165091/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.terms) hs (by decide +kernel) hr
    have hU := hb (⟨126, false, (356457/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,1,6)) ≤ (((356457/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,1)) :=
      Bracket.read_sound (b := (2,3,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor30
    norm_num [CoordinateRelation30.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨45, true, (76491/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,5) true hs (by decide) (by decide +kernel)
    change (((76491/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,5)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (32631/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((32631/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (51977/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((51977/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (309633/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((309633/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (120103/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((120103/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, false, (4949/10000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((4949/10000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (44881/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((44881/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor42
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (165091/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((165091/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,7,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation48.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation48.rel.index facts true).getD [] = (CoordinateRelation48.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation48.rel.terms) hs (by decide +kernel) hr
    unfold factor48
    norm_num [CoordinateRelation48.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((62501/500000),(45331/250000)), ((25633/200000),(150059/500000)), ((406209/500000),(212979/250000)), ((51093/62500),(825423/1000000)), ((406209/500000),(827787/1000000)), ((406209/500000),(82947/100000)), ((718969/1000000),(416109/500000)), ((429727/1000000),(25449/50000)), ((21203/62500),(138717/250000)), ((535501/1000000),(367663/500000)), ((970791/1000000),1), ((125029/1000000),(26519/200000)), ((282431/1000000),(83001/250000)), ((494383/500000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((780049/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((31/251),(220/251)), ((68973/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((31647/50000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(142459/250000)⟩, ⟨1,10,true,(611627/1000000)⟩, ⟨2,3,true,(446507/1000000)⟩, ⟨3,11,false,(130503/250000)⟩, ⟨4,3,true,(780049/1000000)⟩, ⟨4,11,false,(36499/200000)⟩, ⟨5,13,true,(31647/50000)⟩, ⟨6,7,true,(68973/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((780049/1000000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((89583/500000),(220/251)), ((68973/500000),(590757/1000000)), ((31/251),(121197/200000)), ((396199/1000000),(156699/200000)), ((611627/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((31647/50000),1)]
def cutGroup1 : List Cut := [⟨7,6,true,(89583/500000)⟩, ⟨8,9,true,(14829/100000)⟩, ⟨9,8,false,(121197/200000)⟩, ⟨10,7,false,(762703/1000000)⟩, ⟨11,9,true,(396199/1000000)⟩, ⟨12,9,false,(156699/200000)⟩, ⟨13,7,false,(74633/100000)⟩, ⟨14,7,false,(590757/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((780049/1000000),(220/251)), ((546327/1000000),(220/251)), ((780049/1000000),(220/251)), ((193881/500000),(220/251)), ((68973/500000),(590757/1000000)), ((31/251),(121197/200000)), ((396199/1000000),(156699/200000)), ((611627/1000000),1), ((31/251),(36499/200000)), ((31/251),(453673/1000000)), ((31647/50000),1)]
def cutGroup2 : List Cut := [⟨15,6,true,(203997/1000000)⟩, ⟨16,6,true,(346479/1000000)⟩, ⟨17,6,true,(193881/500000)⟩, ⟨18,5,true,(780049/1000000)⟩, ⟨19,1,false,(91723/250000)⟩, ⟨19,2,true,(158277/250000)⟩, ⟨20,4,true,(546327/1000000)⟩, ⟨20,12,false,(453673/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((780049/1000000),(220/251)), ((780049/1000000),(220/251)), ((780049/1000000),(220/251)), ((780049/1000000),(220/251)), ((109341/200000),(220/251)), ((68973/500000),(294477/500000)), ((31/251),(121197/200000)), ((396199/1000000),(156699/200000)), ((12742/15625),1), ((31/251),(36499/200000)), ((31/251),(453673/1000000)), ((195743/250000),1)]
def cutGroup3 : List Cut := [⟨21,4,true,(780049/1000000)⟩, ⟨22,13,true,(335689/500000)⟩, ⟨23,6,true,(96593/200000)⟩, ⟨24,7,false,(294477/500000)⟩, ⟨25,13,true,(195743/250000)⟩, ⟨26,6,true,(109341/200000)⟩, ⟨27,2,true,(780049/1000000)⟩, ⟨28,10,true,(12742/15625)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(194497/500000)), ((31/251),(91723/250000)), ((780049/1000000),(54553/62500)), ((406209/500000),(854909/1000000)), ((780049/1000000),(13578/15625)), ((780049/1000000),(220/251)), ((109341/200000),(220/251)), ((15089/62500),(294477/500000)), ((31/251),(121197/200000)), ((396199/1000000),(156699/200000)), ((28769/31250),1), ((31/251),(36499/200000)), ((31/251),(453673/1000000)), ((19781/25000),1)]
def cutGroup4 : List Cut := [⟨29,13,true,(19781/25000)⟩, ⟨30,7,true,(15089/62500)⟩, ⟨31,0,false,(194497/500000)⟩, ⟨31,3,false,(854909/1000000)⟩, ⟨31,4,false,(13578/15625)⟩, ⟨1,2,false,(54553/62500)⟩, ⟨1,10,true,(28769/31250)⟩, ⟨4,3,true,(406209/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(194497/500000)), ((31/251),(91723/250000)), ((780049/1000000),(54553/62500)), ((406209/500000),(854909/1000000)), ((780049/1000000),(13578/15625)), ((780049/1000000),(1361/1600)), ((109341/200000),(220/251)), ((31287/125000),(294477/500000)), ((31/251),(121197/200000)), ((396199/1000000),(156699/200000)), ((28769/31250),1), ((31/251),(162623/1000000)), ((123199/500000),(446171/1000000)), ((951179/1000000),1)]
def cutGroup5 : List Cut := [⟨4,11,false,(162623/1000000)⟩, ⟨5,12,true,(123199/500000)⟩, ⟨5,13,true,(172783/200000)⟩, ⟨32,5,false,(85713/100000)⟩, ⟨32,13,true,(951179/1000000)⟩, ⟨33,5,false,(1361/1600)⟩, ⟨33,12,false,(446171/1000000)⟩, ⟨34,7,true,(31287/125000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(194497/500000)), ((31/251),(91723/250000)), ((780049/1000000),(54553/62500)), ((406209/500000),(854909/1000000)), ((780049/1000000),(13578/15625)), ((780049/1000000),(1361/1600)), ((289503/500000),(419883/500000)), ((31287/125000),(25449/50000)), ((14143/62500),(594357/1000000)), ((103959/250000),(156699/200000)), ((28769/31250),1), ((31/251),(162623/1000000)), ((123199/500000),(446171/1000000)), ((951179/1000000),1)]
def cutGroup6 : List Cut := [⟨35,6,false,(857871/1000000)⟩, ⟨36,7,false,(25449/50000)⟩, ⟨37,6,true,(289503/500000)⟩, ⟨38,6,false,(419883/500000)⟩, ⟨9,8,false,(594357/1000000)⟩, ⟨39,8,true,(187521/1000000)⟩, ⟨40,8,true,(14143/62500)⟩, ⟨40,9,true,(103959/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31/251),(194497/500000)), ((31/251),(91723/250000)), ((780049/1000000),(54553/62500)), ((406209/500000),(854909/1000000)), ((780049/1000000),(13578/15625)), ((780049/1000000),(1361/1600)), ((631549/1000000),(419883/500000)), ((360487/1000000),(25449/50000)), ((21203/62500),(594357/1000000)), ((535501/1000000),(190043/250000)), ((28769/31250),1), ((31/251),(162623/1000000)), ((123199/500000),(446171/1000000)), ((951179/1000000),1)]
def cutGroup7 : List Cut := [⟨41,7,true,(145743/500000)⟩, ⟨42,9,true,(437281/1000000)⟩, ⟨43,6,true,(631549/1000000)⟩, ⟨43,7,true,(360487/1000000)⟩, ⟨11,8,true,(246203/1000000)⟩, ⟨11,9,true,(535501/1000000)⟩, ⟨12,9,false,(190043/250000)⟩, ⟨44,8,true,(21203/62500)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31027/250000),(194497/500000)), ((31/251),(150487/500000)), ((780049/1000000),(54553/62500)), ((406209/500000),(1361/1600)), ((780049/1000000),(13578/15625)), ((406209/500000),(1361/1600)), ((718969/1000000),(419883/500000)), ((22543/62500),(25449/50000)), ((21203/62500),(594357/1000000)), ((535501/1000000),(367663/500000)), ((28769/31250),1), ((31027/250000),(162623/1000000)), ((123199/500000),(446171/1000000)), ((951179/1000000),1)]
def cutGroup8 : List Cut := [⟨44,9,false,(367663/500000)⟩, ⟨16,6,true,(718969/1000000)⟩, ⟨16,7,true,(22543/62500)⟩, ⟨18,3,false,(1361/1600)⟩, ⟨18,5,true,(406209/500000)⟩, ⟨45,0,true,(31027/250000)⟩, ⟨19,1,false,(150487/500000)⟩, ⟨19,11,true,(31027/250000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((62501/500000),(194497/500000)), ((25633/200000),(150487/500000)), ((406209/500000),(108999/125000)), ((406209/500000),(1361/1600)), ((406209/500000),(13578/15625)), ((406209/500000),(1361/1600)), ((718969/1000000),(419883/500000)), ((22543/62500),(25449/50000)), ((21203/62500),(138717/250000)), ((535501/1000000),(367663/500000)), ((28769/31250),1), ((31027/250000),(162623/1000000)), ((123199/500000),(373209/1000000)), ((951179/1000000),1)]
def cutGroup9 : List Cut := [⟨46,2,false,(108999/125000)⟩, ⟨20,12,false,(373209/1000000)⟩, ⟨47,1,true,(16001/125000)⟩, ⟨21,4,true,(406209/500000)⟩, ⟨48,8,false,(138717/250000)⟩, ⟨27,2,true,(406209/500000)⟩, ⟨49,0,true,(62501/500000)⟩, ⟨50,1,true,(25633/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((62501/500000),(45331/250000)), ((25633/200000),(150059/500000)), ((406209/500000),(433609/500000)), ((51093/62500),(825423/1000000)), ((406209/500000),(827787/1000000)), ((406209/500000),(1361/1600)), ((718969/1000000),(419883/500000)), ((22543/62500),(25449/50000)), ((21203/62500),(138717/250000)), ((535501/1000000),(367663/500000)), ((953501/1000000),1), ((125029/1000000),(162623/1000000)), ((123199/500000),(373209/1000000)), ((951179/1000000),1)]
def cutGroup10 : List Cut := [⟨31,0,false,(45331/250000)⟩, ⟨31,3,false,(825423/1000000)⟩, ⟨31,4,false,(827787/1000000)⟩, ⟨51,1,false,(150059/500000)⟩, ⟨51,11,true,(125029/1000000)⟩, ⟨1,2,false,(433609/500000)⟩, ⟨1,10,true,(953501/1000000)⟩, ⟨4,3,true,(51093/62500)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((62501/500000),(45331/250000)), ((25633/200000),(150059/500000)), ((406209/500000),(433609/500000)), ((51093/62500),(825423/1000000)), ((406209/500000),(827787/1000000)), ((406209/500000),(82947/100000)), ((718969/1000000),(419883/500000)), ((22543/62500),(25449/50000)), ((21203/62500),(138717/250000)), ((535501/1000000),(367663/500000)), ((953501/1000000),1), ((125029/1000000),(26519/200000)), ((282431/1000000),(83001/250000)), ((494383/500000),1)]
def cutGroup11 : List Cut := [⟨4,11,false,(26519/200000)⟩, ⟨5,12,true,(282431/1000000)⟩, ⟨52,12,false,(182149/500000)⟩, ⟨32,5,false,(423969/500000)⟩, ⟨32,13,true,(244251/250000)⟩, ⟨33,5,false,(82947/100000)⟩, ⟨33,12,false,(83001/250000)⟩, ⟨33,13,true,(494383/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨34,2,false,(212979/250000)⟩, ⟨34,6,false,(416109/500000)⟩, ⟨34,7,true,(429727/1000000)⟩, ⟨34,10,true,(970791/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor36.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor36 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7))) : False := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hAEP hAEQ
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
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  exact coordinate_false p hs hstate51

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rpmmmp
