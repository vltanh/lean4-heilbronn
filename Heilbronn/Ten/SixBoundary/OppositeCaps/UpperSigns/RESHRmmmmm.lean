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

/-! The scalar contradiction of the RE/SH route rmmmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmmm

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

def facts : List SFact := [Bracket.fact (7,5,8) false, Bracket.fact (6,3,9) false, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (7,2,4) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (6,0,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,2,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  let tb17 := (Bracket.fact (7,9,2) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht16 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb18 := (Bracket.fact (8,9,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb19 := (Bracket.fact (8,9,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  let tb21 := (Bracket.fact (7,5,8) false) :: (Bracket.fact (6,3,9) false) :: tb19
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyTrace_sound (steps := [(⟨6,0,3,8,9⟩, Bracket.fact (6,3,9) false), (⟨7,0,5,8,9⟩, Bracket.fact (7,5,8) false)]) ht19 (by decide +kernel)
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (279/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((31657/55000))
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
    cap_seed hs (4,5,1) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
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
    cap_seed hs (2,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((220/251))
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
    cap_seed hs (2,5,8) false (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((2908323117/3465055000))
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
    cap_seed hs (2,3,8) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((5983173/13805000))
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
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cap_seed hs (0,2,3) true (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((5983173/13805000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 5 0 4 7 8
def clause : Clause := [[(-1,[47, 258]), (-1,[478, 25]), (1,[78, 245]), (-1,[48, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 2 5 3 4 1 7
def clause : Clause := [[(-1,[134, 257]), (-1,[147, 235]), (1,[137, 245]), (-1,[347, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 2 5 4 1 7 8
def clause : Clause := [[(-1,[147, 258]), (1,[178, 245]), (-1,[478, 125]), (-1,[148, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 3 6 2 4 1 7
def clause : Clause := [[(-1,[124, 367]), (-1,[147, 236]), (-1,[127, 346]), (1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 4 1 2 6 7 9
def clause : Clause := [[(1,[267, 149]), (-1,[679, 124]), (-1,[279, 146]), (-1,[269, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 2 7 8 9
def clause : Clause := [[(1,[278, 149]), (-1,[789, 124]), (-1,[289, 147]), (-1,[279, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 8 2 4 1 7
def clause : Clause := [[(-1,[124, 678]), (-1,[147, 268]), (-1,[127, 468]), (1,[247, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,7,8,9)
def clause : Clause := [[(-1,[278]), (1,[289]), (-1,[279]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.quad (2,3,4,5) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C23

namespace C24
def rel : Relation := Relation.supportPent (8,2,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C24

namespace C25
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C26

namespace C27
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C27

namespace C28
def terms : SignedPoly := earSupportTerms (2,1,4,8,3) false (2199289/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,6,9) 7
def clause : Clause := [[(1,[269]), (-1,[267]), (-1,[679]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,8,9) 7
def clause : Clause := [[(1,[289]), (-1,[278]), (-1,[789]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨8,2,3,6,9⟩
def clause : Clause := [[(-1,[238, 689]), (1,[268, 389]), (-1,[289, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 2 4 3 6 8 9
def clause : Clause := [[(-1,[368, 249]), (-1,[689, 234]), (-1,[389, 246]), (1,[369, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 2 5 4 7 8 9
def clause : Clause := [[(-1,[478, 259]), (-1,[789, 245]), (-1,[489, 257]), (1,[479, 258])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 7 8 2 3 4 1
def clause : Clause := [[(-1,[234, 178]), (1,[134, 278]), (-1,[124, 378]), (-1,[123, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (39204/15625)
def clause : Clause := [(terms.index facts).getD []]
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨2,3,5,1,7⟩
def clause : Clause := [[(1,[235, 127]), (-1,[123, 257]), (-1,[237, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨9,0,2,1,8⟩
def clause : Clause := [[(-1,[29, 189]), (-1,[19, 289]), (1,[89, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 4 3 6 7 8
def clause : Clause := [[(1,[367, 248]), (-1,[678, 234]), (-1,[378, 246]), (-1,[368, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 4 7 2 3 1 9
def clause : Clause := [[(-1,[123, 479]), (1,[139, 247]), (-1,[129, 347]), (-1,[239, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,3,5,1,8⟩
def clause : Clause := [[(1,[235, 128]), (-1,[123, 258]), (-1,[238, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,2,4,1,9⟩
def clause : Clause := [[(-1,[234, 139]), (-1,[123, 349]), (1,[239, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (2,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.six 5 7 2 1 8 9
def clause : Clause := [[(-1,[128, 579]), (-1,[189, 257]), (1,[289, 157]), (-1,[129, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.supportPent (3,7,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨2,3,5,1,6⟩
def clause : Clause := [[(1,[235, 126]), (-1,[123, 256]), (-1,[236, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 8 9 2 3 1 6
def clause : Clause := [[(-1,[123, 689]), (1,[136, 289]), (-1,[126, 389]), (-1,[236, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨9,4,5,1,8⟩
def clause : Clause := [[(-1,[459, 189]), (1,[149, 589]), (-1,[489, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨1,0,4,8,9⟩
def clause : Clause := [[(1,[14, 189]), (-1,[18, 149]), (-1,[19, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (-1,[278, 579]), (1,[279, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (-1,[78, 346]), (1,[68, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (2,3,4,5) [6, 7] true (by decide +kernel),
    support_pent_clause p.domain hs (8,2,0,1,9) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C26.terms (by simpa [C26.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C27.terms (by
      have h := p.upper_area.1
      norm_num [C27.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 1 4 8 3 false (651/1000) (66/125) (38/125) (2199289/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,1,4) false (651/1000) (23343/55000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,1,4) false (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 4 true
              [(-1,[1, 3]), (-1,[5]), (1,[1, 5])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (66/125) (66/125) (39204/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,9,1) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (3,7,1,0,2) true (by decide +kernel) (by decide +kernel),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 62, 42], ⟨247, false, (63/125)⟩⟩, ⟨.polynomial 1, [92, 56, 87, 70, 24], ⟨235, true, (38691/250000)⟩⟩, ⟨.polynomial 2, [68, 55, 67, 56, 20], ⟨146, true, (11961/100000)⟩⟩, ⟨.polynomial 3, [69, 38, 67, 43, 5], ⟨247, true, (38343/200000)⟩⟩, ⟨.polynomial 3, [70, 39, 68, 44, 3], ⟨148, true, (286427/1000000)⟩⟩, ⟨.polynomial 4, [94, 44, 79, 71, 14], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 5, [72, 39, 69, 46, 10], ⟨127, true, (54583/500000)⟩⟩, ⟨.polynomial 6, [87, 68, 42, 97, 86, 69, 21], ⟨78, true, (5607/40000)⟩⟩]
def state0 : List Endpoint := [⟨78, true, (5607/40000)⟩, ⟨127, true, (54583/500000)⟩, ⟨14, true, (22731/200000)⟩, ⟨148, true, (286427/1000000)⟩, ⟨247, true, (38343/200000)⟩, ⟨146, true, (11961/100000)⟩, ⟨235, true, (38691/250000)⟩, ⟨247, false, (63/125)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [62, 70, 48, 6, 60, 71, 22], ⟨137, true, (179643/1000000)⟩⟩, ⟨.polynomial 8, [49, 70, 44, 72, 4, 71, 23], ⟨178, true, (177789/1000000)⟩⟩, ⟨.polynomial 9, [76, 58, 50, 78, 3, 63, 9], ⟨136, true, (115619/1000000)⟩⟩, ⟨.polynomial 10, [73, 50, 41, 77, 71, 51, 15], ⟨279, true, (128681/1000000)⟩⟩, ⟨.polynomial 11, [39, 78, 0, 9, 69, 52, 13], ⟨267, true, (35099/250000)⟩⟩, ⟨.polynomial 12, [38, 79, 69, 53, 1, 8, 14], ⟨278, true, (17769/100000)⟩⟩, ⟨.polynomial 13, [61, 53, 40, 68, 59, 11, 16], ⟨369, true, (2033/20000)⟩⟩, ⟨.polynomial 14, [81, 43, 55, 73, 8, 52, 14], ⟨168, true, (115619/1000000)⟩⟩]
def state1 : List Endpoint := [⟨168, true, (115619/1000000)⟩, ⟨369, true, (2033/20000)⟩, ⟨278, true, (17769/100000)⟩, ⟨267, true, (35099/250000)⟩, ⟨279, true, (128681/1000000)⟩, ⟨136, true, (115619/1000000)⟩, ⟨178, true, (177789/1000000)⟩, ⟨137, true, (179643/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [8, 86, 41], ⟨89, true, (13047/40000)⟩⟩, ⟨.polynomial 16, [13, 79, 59], ⟨245, true, (75543/200000)⟩⟩, ⟨.polynomial 17, [14, 6, 52], ⟨249, true, (103349/250000)⟩⟩, ⟨.polynomial 18, [81, 6, 50], ⟨256, true, (81599/250000)⟩⟩, ⟨.polynomial 19, [6, 8, 45], ⟨289, true, (399371/1000000)⟩⟩, ⟨.polynomial 20, [74, 6, 57], ⟨349, true, (5753/20000)⟩⟩, ⟨.polynomial 21, [19, 59, 6], ⟨148, true, (328229/1000000)⟩⟩, ⟨.polynomial 22, [13, 52, 48], ⟨189, true, (363789/1000000)⟩⟩]
def state2 : List Endpoint := [⟨189, true, (363789/1000000)⟩, ⟨148, true, (328229/1000000)⟩, ⟨349, true, (5753/20000)⟩, ⟨289, true, (399371/1000000)⟩, ⟨256, true, (81599/250000)⟩, ⟨249, true, (103349/250000)⟩, ⟨245, true, (75543/200000)⟩, ⟨89, true, (13047/40000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [31], ⟨235, true, (84209/500000)⟩⟩, ⟨.polynomial 24, [4, 25], ⟨128, true, (13/100)⟩⟩, ⟨.polynomial 25, [61, 29], ⟨578, true, (18123/125000)⟩⟩, ⟨.polynomial 26, [96], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 27, [72], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,9, false⟩, [52, 82, 110, 113, 51, 49], ⟨69, false, (74633/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [51, 67, 102, 111, 121, 99, 97], ⟨236, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [1, 58, 101, 104, 113, 74, 72], ⟨457, true, (116177/1000000)⟩⟩]
def state3 : List Endpoint := [⟨457, true, (116177/1000000)⟩, ⟨236, true, (28993/250000)⟩, ⟨69, false, (74633/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨128, true, (13/100)⟩, ⟨235, true, (84209/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 2,5, false⟩, [50, 85, 97, 1, 49, 46], ⟨256, false, (79477/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,8, true⟩, [51, 86, 98, 2, 100, 45], ⟨268, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,9, false⟩, [52, 87, 99, 3, 49, 45], ⟨269, false, (735583/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [53, 88, 100, 4, 16, 13], ⟨469, true, (19757/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 2,1, true⟩, [50, 4, 98, 32, 102, 99], ⟨127, true, (31751/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [51, 5, 99, 33, 55, 44], ⟨347, false, (273791/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 4,8, false⟩, [52, 6, 100, 34, 50, 41], ⟨478, false, (52419/100000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,7, true⟩, [51, 76, 97, 104, 2, 79, 29], ⟨167, true, (109739/1000000)⟩⟩]
def state4 : List Endpoint := [⟨167, true, (109739/1000000)⟩, ⟨478, false, (52419/100000)⟩, ⟨347, false, (273791/500000)⟩, ⟨127, true, (31751/250000)⟩, ⟨469, true, (19757/200000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨256, false, (79477/125000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨167, true, (109739/1000000)⟩, ⟨478, false, (52419/100000)⟩, ⟨347, false, (273791/500000)⟩, ⟨127, true, (31751/250000)⟩, ⟨469, true, (19757/200000)⟩, ⟨269, false, (735583/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨256, false, (79477/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨128, true, (13/100)⟩, ⟨235, true, (84209/500000)⟩, ⟨189, true, (363789/1000000)⟩, ⟨148, true, (328229/1000000)⟩, ⟨289, true, (399371/1000000)⟩, ⟨256, true, (81599/250000)⟩, ⟨249, true, (103349/250000)⟩, ⟨245, true, (75543/200000)⟩, ⟨89, true, (13047/40000)⟩, ⟨369, true, (2033/20000)⟩, ⟨278, true, (17769/100000)⟩, ⟨267, true, (35099/250000)⟩, ⟨279, true, (128681/1000000)⟩, ⟨136, true, (115619/1000000)⟩, ⟨178, true, (177789/1000000)⟩, ⟨137, true, (179643/1000000)⟩, ⟨14, true, (22731/200000)⟩, ⟨247, true, (38343/200000)⟩, ⟨146, true, (11961/100000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 34, 36, 37, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 83, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 103, 104, 105, 106, 107, 109, 111, 114, 115, 116, 117, 118, 119, 121, 123, 125, 126, 127, 128, 129, 131] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [40, 58, 23, 28, 96, 27, 84], ⟨17, true, (3001/31250)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [8, 56, 23, 77, 96, 87, 84], ⟨79, true, (24041/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [41, 12, 23, 78, 45, 80], ⟨247, false, (115861/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [42, 13, 24, 79, 78, 59, 16], ⟨179, true, (30751/250000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [9, 56, 27, 26, 22, 68, 67], ⟨457, true, (32249/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [13, 34, 29, 77, 51, 48, 82], ⟨256, false, (306679/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [14, 35, 30, 78, 50, 46, 81], ⟨269, false, (730953/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [9, 68, 74, 79, 99, 34, 6], ⟨16, true, (48511/500000)⟩⟩]
def state5 : List Endpoint := [⟨16, true, (48511/500000)⟩, ⟨269, false, (730953/1000000)⟩, ⟨256, false, (306679/500000)⟩, ⟨457, true, (32249/250000)⟩, ⟨179, true, (30751/250000)⟩, ⟨247, false, (115861/250000)⟩, ⟨79, true, (24041/200000)⟩, ⟨17, true, (3001/31250)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [10, 69, 75, 80, 17, 88, 11], ⟨126, true, (20333/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [42, 66, 71, 4, 103, 102, 101], ⟨37, true, (88301/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [43, 67, 72, 5, 100, 98, 2], ⟨67, true, (61977/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [44, 68, 73, 6, 93, 23, 20], ⟨237, true, (52767/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,6, false⟩, [45, 69, 74, 7, 91, 28, 3], ⟨267, true, (155437/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [44, 9, 71, 75, 102, 98, 32], ⟨78, true, (21303/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [45, 10, 72, 76, 92, 25, 29], ⟨278, true, (41073/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [16, 68, 75, 76, 109, 5, 106], ⟨36, true, (140831/1000000)⟩⟩]
def state6 : List Endpoint := [⟨36, true, (140831/1000000)⟩, ⟨278, true, (41073/200000)⟩, ⟨78, true, (21303/125000)⟩, ⟨267, true, (155437/1000000)⟩, ⟨237, true, (52767/250000)⟩, ⟨67, true, (61977/500000)⟩, ⟨37, true, (88301/500000)⟩, ⟨126, true, (20333/100000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [17, 69, 76, 77, 98, 4, 97], ⟨236, true, (73473/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [18, 70, 77, 78, 90, 43, 85], ⟨136, true, (16717/100000)⟩⟩, ⟨.polynomial 28, [27, 63], ⟨128, true, (112009/500000)⟩⟩, ⟨.polynomial 29, [3, 109, 91], ⟨34, true, (326831/1000000)⟩⟩, ⟨.polynomial 30, [9, 18, 72], ⟨69, true, (337159/1000000)⟩⟩, ⟨.polynomial 31, [7, 19, 71], ⟨89, true, (383629/1000000)⟩⟩, ⟨.polynomial 32, [5, 101, 94], ⟨234, true, (166473/500000)⟩⟩, ⟨.polynomial 0, [51, 99, 18], ⟨245, true, (413711/1000000)⟩⟩]
def state7 : List Endpoint := [⟨245, true, (413711/1000000)⟩, ⟨234, true, (166473/500000)⟩, ⟨89, true, (383629/1000000)⟩, ⟨69, true, (337159/1000000)⟩, ⟨34, true, (326831/1000000)⟩, ⟨128, true, (112009/500000)⟩, ⟨136, true, (16717/100000)⟩, ⟨236, true, (73473/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨245, true, (413711/1000000)⟩, ⟨234, true, (166473/500000)⟩, ⟨89, true, (383629/1000000)⟩, ⟨69, true, (337159/1000000)⟩, ⟨34, true, (326831/1000000)⟩, ⟨128, true, (112009/500000)⟩, ⟨136, true, (16717/100000)⟩, ⟨236, true, (73473/500000)⟩, ⟨278, true, (41073/200000)⟩, ⟨267, true, (155437/1000000)⟩, ⟨269, false, (730953/1000000)⟩, ⟨256, false, (306679/500000)⟩, ⟨457, true, (32249/250000)⟩, ⟨179, true, (30751/250000)⟩, ⟨247, false, (115861/250000)⟩, ⟨167, true, (109739/1000000)⟩, ⟨127, true, (31751/250000)⟩, ⟨469, true, (19757/200000)⟩, ⟨268, false, (92177/200000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨148, true, (328229/1000000)⟩, ⟨249, true, (103349/250000)⟩, ⟨369, true, (2033/20000)⟩, ⟨279, true, (128681/1000000)⟩, ⟨178, true, (177789/1000000)⟩, ⟨146, true, (11961/100000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 18, 19, 20, 21, 24, 27, 28, 30, 32, 33, 34, 38, 41, 44, 47, 49, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 108, 110, 111, 114, 115, 116, 117, 119, 120, 121] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 33, [73, 8, 21], ⟨258, true, (443349/1000000)⟩⟩, ⟨.polynomial 34, [10, 26, 51], ⟨269, true, (188559/500000)⟩⟩, ⟨.polynomial 35, [10, 27, 50], ⟨289, true, (213523/500000)⟩⟩, ⟨.polynomial 36, [72, 27, 20], ⟨349, true, (58687/200000)⟩⟩, ⟨.polynomial 37, [16, 64, 59], ⟨145, true, (78749/250000)⟩⟩, ⟨.polynomial 38, [65, 61, 18], ⟨149, true, (77251/250000)⟩⟩, ⟨.polynomial 39, [64, 23, 55], ⟨489, true, (56957/200000)⟩⟩, ⟨.polynomial 40, [22, 20, 57], ⟨169, true, (325743/1000000)⟩⟩]
def state8 : List Endpoint := [⟨169, true, (325743/1000000)⟩, ⟨489, true, (56957/200000)⟩, ⟨149, true, (77251/250000)⟩, ⟨145, true, (78749/250000)⟩, ⟨349, true, (58687/200000)⟩, ⟨289, true, (213523/500000)⟩, ⟨269, true, (188559/500000)⟩, ⟨258, true, (443349/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 41, [34, 21, 56], ⟨189, true, (393793/1000000)⟩⟩, ⟨.polynomial 42, [10, 75, 29, 80, 28], ⟨235, true, (243781/1000000)⟩⟩, ⟨.polynomial 43, [30, 77, 87, 80, 55], ⟨138, true, (99119/1000000)⟩⟩, ⟨.polynomial 44, [12, 71, 87, 79, 30], ⟨247, true, (207179/1000000)⟩⟩, ⟨.polynomial 45, [87, 8, 35, 81, 57], ⟨469, true, (249/2500)⟩⟩, ⟨.polynomial 46, [13, 67, 87, 74, 44], ⟨259, true, (26859/250000)⟩⟩, ⟨.polynomial 4, [100, 8, 92, 90, 50], ⟨14, true, (118503/1000000)⟩⟩, ⟨.polynomial 47, [101, 6, 93, 20, 51], ⟨18, true, (99823/1000000)⟩⟩]
def state9 : List Endpoint := [⟨18, true, (99823/1000000)⟩, ⟨14, true, (118503/1000000)⟩, ⟨259, true, (26859/250000)⟩, ⟨469, true, (249/2500)⟩, ⟨247, true, (207179/1000000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨235, true, (243781/1000000)⟩, ⟨189, true, (393793/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 48, [93, 65, 13, 80, 34], ⟨389, true, (104937/1000000)⟩⟩, ⟨.polynomial 49, [81, 40, 66, 18, 0, 92, 56], ⟨369, true, (59977/500000)⟩⟩, ⟨.polynomial 7, [88, 91, 78, 8, 86, 92, 59], ⟨137, true, (191641/1000000)⟩⟩, ⟨.polynomial 8, [79, 18, 76, 93, 41, 92, 60], ⟨178, true, (102787/500000)⟩⟩, ⟨.polynomial 50, [77, 6, 68, 20, 13, 93, 57], ⟨479, true, (113107/1000000)⟩⟩, ⟨.polynomial 51, [70, 25, 23, 90, 24, 88, 54], ⟨68, true, (116079/1000000)⟩⟩, ⟨.polynomial 52, [71, 92, 13, 91, 14, 89, 55], ⟨168, true, (126753/1000000)⟩⟩, ⟨.polynomial 10, [96, 17, 75, 99, 9, 83, 54], ⟨279, true, (67931/500000)⟩⟩]
def state10 : List Endpoint := [⟨279, true, (67931/500000)⟩, ⟨168, true, (126753/1000000)⟩, ⟨68, true, (116079/1000000)⟩, ⟨479, true, (113107/1000000)⟩, ⟨178, true, (102787/500000)⟩, ⟨137, true, (191641/1000000)⟩, ⟨369, true, (59977/500000)⟩, ⟨389, true, (104937/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 11, [74, 100, 0, 51, 22, 84, 53], ⟨267, true, (157741/1000000)⟩⟩, ⟨.polynomial 53, [26, 2, 101, 89, 45, 83, 44], ⟨268, true, (9329/62500)⟩⟩, ⟨.polynomial 14, [102, 77, 86, 0, 42, 84, 40], ⟨168, true, (140607/1000000)⟩⟩, ⟨.polynomial 54, [28, 7, 103, 90, 47, 84, 46], ⟨278, true, (257637/1000000)⟩⟩, ⟨.polynomial 55, [109, 6, 86], ⟨48, true, (302079/1000000)⟩⟩, ⟨.polynomial 16, [17, 102, 41], ⟨245, true, (17167/40000)⟩⟩, ⟨.polynomial 56, [105, 4, 88], ⟨248, true, (10477/31250)⟩⟩, ⟨.polynomial 17, [19, 7, 10], ⟨249, true, (114037/250000)⟩⟩]
def state11 : List Endpoint := [⟨249, true, (114037/250000)⟩, ⟨248, true, (10477/31250)⟩, ⟨245, true, (17167/40000)⟩, ⟨48, true, (302079/1000000)⟩, ⟨278, true, (257637/1000000)⟩, ⟨168, true, (140607/1000000)⟩, ⟨268, true, (9329/62500)⟩, ⟨267, true, (157741/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 57, [7, 8, 82], ⟨269, true, (386603/1000000)⟩⟩, ⟨.polynomial 19, [5, 9, 81], ⟨289, true, (486499/1000000)⟩⟩, ⟨.polynomial 20, [103, 16, 21], ⟨349, true, (156277/500000)⟩⟩, ⟨.polynomial 21, [62, 93, 8], ⟨148, true, (353217/1000000)⟩⟩, ⟨.polynomial 22, [16, 49, 84], ⟨189, true, (210789/500000)⟩⟩, ⟨.polynomial 26, [38], ⟨123, true, (166473/500000)⟩⟩, ⟨.polynomial 27, [33], ⟨134, false, (171251/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [84, 108, 114, 46, 7, 4], ⟨469, true, (54159/500000)⟩⟩]
def state12 : List Endpoint := [⟨469, true, (54159/500000)⟩, ⟨134, false, (171251/250000)⟩, ⟨123, true, (166473/500000)⟩, ⟨189, true, (210789/500000)⟩, ⟨148, true, (353217/1000000)⟩, ⟨349, true, (156277/500000)⟩, ⟨289, true, (486499/1000000)⟩, ⟨269, true, (386603/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨469, true, (54159/500000)⟩, ⟨134, false, (171251/250000)⟩, ⟨123, true, (166473/500000)⟩, ⟨189, true, (210789/500000)⟩, ⟨148, true, (353217/1000000)⟩, ⟨289, true, (486499/1000000)⟩, ⟨269, true, (386603/1000000)⟩, ⟨249, true, (114037/250000)⟩, ⟨248, true, (10477/31250)⟩, ⟨245, true, (17167/40000)⟩, ⟨48, true, (302079/1000000)⟩, ⟨278, true, (257637/1000000)⟩, ⟨168, true, (140607/1000000)⟩, ⟨268, true, (9329/62500)⟩, ⟨267, true, (157741/1000000)⟩, ⟨279, true, (67931/500000)⟩, ⟨479, true, (113107/1000000)⟩, ⟨178, true, (102787/500000)⟩, ⟨137, true, (191641/1000000)⟩, ⟨369, true, (59977/500000)⟩, ⟨389, true, (104937/1000000)⟩, ⟨18, true, (99823/1000000)⟩, ⟨14, true, (118503/1000000)⟩, ⟨247, true, (207179/1000000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨235, true, (243781/1000000)⟩, ⟨234, true, (166473/500000)⟩, ⟨89, true, (383629/1000000)⟩, ⟨69, true, (337159/1000000)⟩, ⟨34, true, (326831/1000000)⟩, ⟨128, true, (112009/500000)⟩, ⟨136, true, (16717/100000)⟩, ⟨269, false, (730953/1000000)⟩, ⟨256, false, (306679/500000)⟩, ⟨457, true, (32249/250000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨146, true, (11961/100000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨129, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 41, 42, 43, 44, 45, 46, 50, 51, 52, 58, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 2,1, true⟩, [51, 34, 81, 23, 84, 82], ⟨127, true, (66317/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 3,4, true⟩, [52, 35, 82, 24, 56, 45], ⟨347, false, (545691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 4,8, false⟩, [53, 36, 83, 25, 51, 42], ⟨478, false, (520411/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [52, 70, 16, 86, 97, 25, 24], ⟨16, true, (99729/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,7, true⟩, [53, 71, 17, 87, 3, 73, 21], ⟨167, true, (114447/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [38, 68, 19, 86, 98, 92, 33], ⟨79, true, (6501/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [53, 42, 17, 87, 57, 14], ⟨247, false, (457209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [54, 43, 18, 88, 87, 71, 10], ⟨179, true, (129407/1000000)⟩⟩]
def state13 : List Endpoint := [⟨179, true, (129407/1000000)⟩, ⟨247, false, (457209/1000000)⟩, ⟨79, true, (6501/50000)⟩, ⟨167, true, (114447/1000000)⟩, ⟨16, true, (99729/1000000)⟩, ⟨478, false, (520411/1000000)⟩, ⟨347, false, (545691/1000000)⟩, ⟨127, true, (66317/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [40, 68, 23, 22, 17, 79, 78], ⟨457, true, (135771/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [10, 46, 40, 86, 63, 60, 91], ⟨256, false, (1879/3125)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [11, 47, 41, 87, 62, 58, 90], ⟨269, false, (144661/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 48, 42, 88, 53, 50], ⟨169, false, (568399/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 2,1, true⟩, [10, 80, 85, 89, 14, 96, 11], ⟨126, true, (433/2000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [54, 78, 82, 4, 42, 105, 104], ⟨37, true, (18433/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 79, 83, 5, 40, 39, 16], ⟨237, true, (13961/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [54, 7, 31, 84, 104, 11, 43], ⟨67, true, (33443/250000)⟩⟩]
def state14 : List Endpoint := [⟨67, true, (33443/250000)⟩, ⟨237, true, (13961/50000)⟩, ⟨37, true, (18433/100000)⟩, ⟨126, true, (433/2000)⟩, ⟨169, false, (568399/1000000)⟩, ⟨269, false, (144661/200000)⟩, ⟨256, false, (1879/3125)⟩, ⟨457, true, (135771/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [55, 8, 32, 85, 26, 37, 43], ⟨78, true, (191151/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [56, 9, 33, 86, 100, 4, 23], ⟨267, true, (164707/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [57, 10, 34, 87, 26, 48, 23], ⟨278, true, (291439/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [16, 80, 86, 87, 48, 5, 109], ⟨36, true, (151107/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [17, 81, 87, 88, 46, 5, 105], ⟨236, true, (169157/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [18, 82, 88, 89, 99, 39, 45], ⟨136, true, (34757/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [10, 82, 14, 17, 46, 94, 42], ⟨378, true, (24101/250000)⟩⟩, ⟨.polynomial 28, [25, 76], ⟨128, true, (267333/1000000)⟩⟩]
def state15 : List Endpoint := [⟨128, true, (267333/1000000)⟩, ⟨378, true, (24101/250000)⟩, ⟨136, true, (34757/200000)⟩, ⟨236, true, (169157/1000000)⟩, ⟨36, true, (151107/1000000)⟩, ⟨278, true, (291439/1000000)⟩, ⟨267, true, (164707/1000000)⟩, ⟨78, true, (191151/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨128, true, (267333/1000000)⟩, ⟨378, true, (24101/250000)⟩, ⟨136, true, (34757/200000)⟩, ⟨236, true, (169157/1000000)⟩, ⟨36, true, (151107/1000000)⟩, ⟨278, true, (291439/1000000)⟩, ⟨267, true, (164707/1000000)⟩, ⟨78, true, (191151/1000000)⟩, ⟨67, true, (33443/250000)⟩, ⟨237, true, (13961/50000)⟩, ⟨269, false, (144661/200000)⟩, ⟨256, false, (1879/3125)⟩, ⟨457, true, (135771/1000000)⟩, ⟨179, true, (129407/1000000)⟩, ⟨247, false, (457209/1000000)⟩, ⟨79, true, (6501/50000)⟩, ⟨469, true, (54159/500000)⟩, ⟨134, false, (171251/250000)⟩, ⟨123, true, (166473/500000)⟩, ⟨148, true, (353217/1000000)⟩, ⟨249, true, (114037/250000)⟩, ⟨168, true, (140607/1000000)⟩, ⟨279, true, (67931/500000)⟩, ⟨479, true, (113107/1000000)⟩, ⟨178, true, (102787/500000)⟩, ⟨369, true, (59977/500000)⟩, ⟨247, true, (207179/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 24, 25, 26, 28, 31, 36, 39, 40, 41, 43, 47, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 58, [18, 37], ⟨239, true, (256567/1000000)⟩⟩, ⟨.polynomial 29, [5, 77, 66], ⟨34, true, (337107/1000000)⟩⟩, ⟨.polynomial 30, [10, 17, 52], ⟨69, true, (44599/125000)⟩⟩, ⟨.polynomial 31, [10, 18, 51], ⟨89, true, (414171/1000000)⟩⟩, ⟨.polynomial 32, [7, 74, 69], ⟨234, true, (355157/1000000)⟩⟩, ⟨.polynomial 0, [31, 73, 17], ⟨245, true, (8719/20000)⟩⟩, ⟨.polynomial 33, [74, 11, 34], ⟨258, true, (529423/1000000)⟩⟩, ⟨.polynomial 35, [12, 29, 55], ⟨289, true, (520301/1000000)⟩⟩]
def state16 : List Endpoint := [⟨289, true, (520301/1000000)⟩, ⟨258, true, (529423/1000000)⟩, ⟨245, true, (8719/20000)⟩, ⟨234, true, (355157/1000000)⟩, ⟨89, true, (414171/1000000)⟩, ⟨69, true, (44599/125000)⟩, ⟨34, true, (337107/1000000)⟩, ⟨239, true, (256567/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [73, 33, 24], ⟨349, true, (40159/125000)⟩⟩, ⟨.polynomial 38, [67, 32, 22], ⟨149, true, (167757/500000)⟩⟩, ⟨.polynomial 39, [66, 26, 59], ⟨489, true, (147159/500000)⟩⟩, ⟨.polynomial 41, [35, 24, 59], ⟨189, true, (427981/1000000)⟩⟩, ⟨.polynomial 59, [30, 80, 21, 81, 56], ⟨127, true, (134277/1000000)⟩⟩, ⟨.polynomial 42, [8, 75, 31, 80, 30], ⟨235, true, (280079/1000000)⟩⟩, ⟨.polynomial 43, [32, 77, 86, 80, 59], ⟨138, true, (106721/1000000)⟩⟩, ⟨.polynomial 44, [10, 73, 86, 79, 32], ⟨247, true, (110541/500000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (110541/500000)⟩, ⟨138, true, (106721/1000000)⟩, ⟨235, true, (280079/1000000)⟩, ⟨127, true, (134277/1000000)⟩, ⟨189, true, (427981/1000000)⟩, ⟨489, true, (147159/500000)⟩, ⟨149, true, (167757/500000)⟩, ⟨349, true, (40159/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 45, [86, 7, 36, 81, 61], ⟨469, true, (109547/1000000)⟩⟩, ⟨.polynomial 46, [11, 71, 86, 76, 49], ⟨259, true, (111029/1000000)⟩⟩, ⟨.polynomial 4, [99, 8, 91, 89, 55], ⟨14, true, (61393/500000)⟩⟩, ⟨.polynomial 47, [100, 7, 92, 19, 56], ⟨18, true, (22469/200000)⟩⟩, ⟨.polynomial 48, [92, 69, 12, 81, 47], ⟨389, true, (24751/200000)⟩⟩, ⟨.polynomial 60, [101, 9, 94, 13, 67], ⟨129, true, (100617/1000000)⟩⟩, ⟨.polynomial 61, [73, 17, 23, 92, 83, 6, 62], ⟨367, true, (94783/1000000)⟩⟩, ⟨.polynomial 49, [84, 43, 72, 18, 2, 93, 63], ⟨369, true, (1647/12500)⟩⟩]
def state18 : List Endpoint := [⟨369, true, (1647/12500)⟩, ⟨367, true, (94783/1000000)⟩, ⟨129, true, (100617/1000000)⟩, ⟨389, true, (24751/200000)⟩, ⟨18, true, (22469/200000)⟩, ⟨14, true, (61393/500000)⟩, ⟨259, true, (111029/1000000)⟩, ⟨469, true, (109547/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 7, [90, 92, 82, 10, 88, 93, 66], ⟨137, true, (196533/1000000)⟩⟩, ⟨.polynomial 8, [83, 18, 80, 94, 44, 93, 67], ⟨178, true, (3446/15625)⟩⟩, ⟨.polynomial 50, [81, 8, 74, 20, 15, 94, 64], ⟨479, true, (58911/500000)⟩⟩, ⟨.polynomial 51, [76, 25, 23, 92, 24, 90, 61], ⟨68, true, (122777/1000000)⟩⟩, ⟨.polynomial 10, [96, 18, 80, 99, 10, 86, 60], ⟨279, true, (70363/500000)⟩⟩, ⟨.polynomial 62, [91, 99, 98, 94, 47, 89, 73], ⟨146, true, (124567/1000000)⟩⟩, ⟨.polynomial 63, [48, 3, 8, 94, 29, 88, 44], ⟨139, true, (99693/500000)⟩⟩, ⟨.polynomial 64, [102, 83, 21, 99, 9, 43, 70], ⟨157, true, (48109/500000)⟩⟩]
def state19 : List Endpoint := [⟨157, true, (48109/500000)⟩, ⟨139, true, (99693/500000)⟩, ⟨146, true, (124567/1000000)⟩, ⟨279, true, (70363/500000)⟩, ⟨68, true, (122777/1000000)⟩, ⟨479, true, (58911/500000)⟩, ⟨178, true, (3446/15625)⟩, ⟨137, true, (196533/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 53, [27, 53, 103, 93, 50, 88, 49], ⟨268, true, (7029/40000)⟩⟩, ⟨.polynomial 14, [104, 84, 91, 0, 20, 89, 47], ⟨168, true, (74693/500000)⟩⟩, ⟨.polynomial 54, [29, 8, 105, 35, 52, 89, 51], ⟨278, true, (77421/250000)⟩⟩, ⟨.polynomial 55, [111, 7, 91], ⟨48, true, (308777/1000000)⟩⟩, ⟨.polynomial 16, [20, 104, 48], ⟨245, true, (449853/1000000)⟩⟩, ⟨.polynomial 56, [107, 4, 93], ⟨248, true, (14469/40000)⟩⟩, ⟨.polynomial 17, [22, 9, 11], ⟨249, true, (47963/100000)⟩⟩, ⟨.polynomial 19, [4, 10, 87], ⟨289, true, (54341/100000)⟩⟩]
def state20 : List Endpoint := [⟨289, true, (54341/100000)⟩, ⟨249, true, (47963/100000)⟩, ⟨248, true, (14469/40000)⟩, ⟨245, true, (449853/1000000)⟩, ⟨48, true, (308777/1000000)⟩, ⟨278, true, (77421/250000)⟩, ⟨168, true, (74693/500000)⟩, ⟨268, true, (7029/40000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 65, [105, 17, 97], ⟨347, true, (280783/1000000)⟩⟩, ⟨.polynomial 20, [106, 17, 24], ⟨349, true, (334307/1000000)⟩⟩, ⟨.polynomial 66, [54, 100, 10], ⟨145, true, (324989/1000000)⟩⟩, ⟨.polynomial 21, [13, 99, 9], ⟨148, true, (366953/1000000)⟩⟩, ⟨.polynomial 22, [18, 57, 92], ⟨189, true, (442951/1000000)⟩⟩, ⟨.polynomial 26, [40], ⟨123, true, (355157/1000000)⟩⟩, ⟨.polynomial 27, [3], ⟨134, false, (675011/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [92, 112, 117, 50, 8, 5], ⟨469, true, (28673/250000)⟩⟩]
def state21 : List Endpoint := [⟨469, true, (28673/250000)⟩, ⟨134, false, (675011/1000000)⟩, ⟨123, true, (355157/1000000)⟩, ⟨189, true, (442951/1000000)⟩, ⟨148, true, (366953/1000000)⟩, ⟨145, true, (324989/1000000)⟩, ⟨349, true, (334307/1000000)⟩, ⟨347, true, (280783/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨469, true, (28673/250000)⟩, ⟨134, false, (675011/1000000)⟩, ⟨123, true, (355157/1000000)⟩, ⟨189, true, (442951/1000000)⟩, ⟨148, true, (366953/1000000)⟩, ⟨347, true, (280783/1000000)⟩, ⟨289, true, (54341/100000)⟩, ⟨249, true, (47963/100000)⟩, ⟨248, true, (14469/40000)⟩, ⟨245, true, (449853/1000000)⟩, ⟨48, true, (308777/1000000)⟩, ⟨278, true, (77421/250000)⟩, ⟨168, true, (74693/500000)⟩, ⟨268, true, (7029/40000)⟩, ⟨157, true, (48109/500000)⟩, ⟨139, true, (99693/500000)⟩, ⟨146, true, (124567/1000000)⟩, ⟨279, true, (70363/500000)⟩, ⟨479, true, (58911/500000)⟩, ⟨178, true, (3446/15625)⟩, ⟨137, true, (196533/1000000)⟩, ⟨369, true, (1647/12500)⟩, ⟨129, true, (100617/1000000)⟩, ⟨389, true, (24751/200000)⟩, ⟨18, true, (22469/200000)⟩, ⟨14, true, (61393/500000)⟩, ⟨247, true, (110541/500000)⟩, ⟨138, true, (106721/1000000)⟩, ⟨235, true, (280079/1000000)⟩, ⟨234, true, (355157/1000000)⟩, ⟨89, true, (414171/1000000)⟩, ⟨69, true, (44599/125000)⟩, ⟨34, true, (337107/1000000)⟩, ⟨128, true, (267333/1000000)⟩, ⟨136, true, (34757/200000)⟩, ⟨267, true, (164707/1000000)⟩, ⟨269, false, (144661/200000)⟩, ⟨256, false, (1879/3125)⟩, ⟨457, true, (135771/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 29, 32, 33, 34, 43, 44, 45, 46, 48, 50, 54, 58, 59, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 2,1, true⟩, [54, 38, 79, 26, 82, 80], ⟨127, true, (4303/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 4,8, false⟩, [55, 39, 80, 27, 53, 44], ⟨478, false, (258507/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [54, 70, 15, 83, 94, 27, 26], ⟨16, true, (12957/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,7, true⟩, [55, 71, 16, 84, 2, 73, 22], ⟨167, true, (11727/100000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [41, 69, 39, 83, 95, 89, 35], ⟨79, true, (669/5000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [55, 45, 16, 84, 59, 13], ⟨247, false, (454277/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,6, true⟩, [56, 46, 17, 85, 43, 19], ⟨267, false, (205661/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [57, 47, 18, 86, 29, 73, 10], ⟨179, true, (133091/1000000)⟩⟩]
def state22 : List Endpoint := [⟨179, true, (133091/1000000)⟩, ⟨267, false, (205661/500000)⟩, ⟨247, false, (454277/1000000)⟩, ⟨79, true, (669/5000)⟩, ⟨167, true, (11727/100000)⟩, ⟨16, true, (12957/125000)⟩, ⟨478, false, (258507/500000)⟩, ⟨127, true, (4303/31250)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [44, 70, 25, 43, 17, 80, 79], ⟨457, true, (69441/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [10, 25, 43, 85, 65, 63, 89], ⟨256, false, (598417/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [11, 26, 44, 86, 65, 61, 32], ⟨269, false, (719081/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 27, 45, 87, 56, 53], ⟨169, false, (282739/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 26, 82, 3, 44, 102, 101], ⟨37, true, (37471/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [57, 27, 83, 4, 42, 41, 15], ⟨237, true, (62149/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [56, 6, 32, 84, 101, 11, 45], ⟨67, true, (137803/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [57, 7, 33, 85, 25, 39, 45], ⟨78, true, (206533/1000000)⟩⟩]
def state23 : List Endpoint := [⟨78, true, (206533/1000000)⟩, ⟨67, true, (137803/1000000)⟩, ⟨237, true, (62149/200000)⟩, ⟨37, true, (37471/200000)⟩, ⟨169, false, (282739/500000)⟩, ⟨269, false, (719081/1000000)⟩, ⟨256, false, (598417/1000000)⟩, ⟨457, true, (69441/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [58, 8, 34, 86, 24, 49, 22], ⟨278, true, (166883/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [15, 80, 85, 86, 49, 4, 105], ⟨36, true, (76941/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [16, 81, 86, 87, 47, 4, 101], ⟨236, true, (44831/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [17, 82, 87, 88, 96, 39, 46], ⟨136, true, (180023/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [8, 82, 12, 16, 47, 93, 43], ⟨378, true, (50817/500000)⟩⟩, ⟨.polynomial 29, [3, 108, 97], ⟨34, true, (169941/500000)⟩⟩, ⟨.polynomial 30, [7, 17, 84], ⟨69, true, (364603/1000000)⟩⟩, ⟨.polynomial 31, [7, 18, 83], ⟨89, true, (433333/1000000)⟩⟩]
def state24 : List Endpoint := [⟨89, true, (433333/1000000)⟩, ⟨69, true, (364603/1000000)⟩, ⟨34, true, (169941/500000)⟩, ⟨378, true, (50817/500000)⟩, ⟨136, true, (180023/1000000)⟩, ⟨236, true, (44831/250000)⟩, ⟨36, true, (76941/500000)⟩, ⟨278, true, (166883/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨89, true, (433333/1000000)⟩, ⟨69, true, (364603/1000000)⟩, ⟨34, true, (169941/500000)⟩, ⟨378, true, (50817/500000)⟩, ⟨136, true, (180023/1000000)⟩, ⟨236, true, (44831/250000)⟩, ⟨278, true, (166883/500000)⟩, ⟨237, true, (62149/200000)⟩, ⟨269, false, (719081/1000000)⟩, ⟨256, false, (598417/1000000)⟩, ⟨457, true, (69441/500000)⟩, ⟨179, true, (133091/1000000)⟩, ⟨267, false, (205661/500000)⟩, ⟨247, false, (454277/1000000)⟩, ⟨167, true, (11727/100000)⟩, ⟨469, true, (28673/250000)⟩, ⟨134, false, (675011/1000000)⟩, ⟨123, true, (355157/1000000)⟩, ⟨148, true, (366953/1000000)⟩, ⟨347, true, (280783/1000000)⟩, ⟨249, true, (47963/100000)⟩, ⟨168, true, (74693/500000)⟩, ⟨139, true, (99693/500000)⟩, ⟨279, true, (70363/500000)⟩, ⟨479, true, (58911/500000)⟩, ⟨178, true, (3446/15625)⟩, ⟨369, true, (1647/12500)⟩, ⟨14, true, (61393/500000)⟩, ⟨247, true, (110541/500000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 7, 10, 13, 14, 15, 16, 17, 18, 20, 24, 25, 26, 28, 29, 31, 36, 39, 41, 42, 43, 45, 49, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 32, [5, 71, 66], ⟨234, true, (91331/250000)⟩⟩, ⟨.polynomial 0, [29, 70, 11], ⟨245, true, (113241/250000)⟩⟩, ⟨.polynomial 33, [71, 8, 32], ⟨258, true, (2287/4000)⟩⟩, ⟨.polynomial 35, [9, 26, 53], ⟨289, true, (141873/250000)⟩⟩, ⟨.polynomial 36, [70, 30, 19], ⟨349, true, (84863/250000)⟩⟩, ⟨.polynomial 38, [65, 29, 16], ⟨149, true, (343913/1000000)⟩⟩, ⟨.polynomial 39, [64, 21, 57], ⟨489, true, (75173/250000)⟩⟩, ⟨.polynomial 41, [32, 18, 57], ⟨189, true, (89327/200000)⟩⟩]
def state25 : List Endpoint := [⟨189, true, (89327/200000)⟩, ⟨489, true, (75173/250000)⟩, ⟨149, true, (343913/1000000)⟩, ⟨349, true, (84863/250000)⟩, ⟨289, true, (141873/250000)⟩, ⟨258, true, (2287/4000)⟩, ⟨245, true, (113241/250000)⟩, ⟨234, true, (91331/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 59, [25, 77, 15, 78, 54], ⟨127, true, (73769/500000)⟩⟩, ⟨.polynomial 67, [26, 6, 82, 79, 55], ⟨128, true, (300701/1000000)⟩⟩, ⟨.polynomial 42, [9, 74, 27, 78, 26], ⟨235, true, (147341/500000)⟩⟩, ⟨.polynomial 43, [28, 76, 84, 78, 58], ⟨138, true, (2197/20000)⟩⟩, ⟨.polynomial 68, [11, 34, 29, 7, 28], ⟨239, true, (17907/62500)⟩⟩, ⟨.polynomial 44, [12, 73, 85, 32, 29], ⟨247, true, (226877/1000000)⟩⟩, ⟨.polynomial 45, [85, 9, 34, 80, 61], ⟨469, true, (115417/1000000)⟩⟩, ⟨.polynomial 46, [13, 71, 85, 76, 49], ⟨259, true, (56889/500000)⟩⟩]
def state26 : List Endpoint := [⟨259, true, (56889/500000)⟩, ⟨469, true, (115417/1000000)⟩, ⟨247, true, (226877/1000000)⟩, ⟨239, true, (17907/62500)⟩, ⟨138, true, (2197/20000)⟩, ⟨235, true, (147341/500000)⟩, ⟨128, true, (300701/1000000)⟩, ⟨127, true, (73769/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 69, [97, 83, 43, 33, 59], ⟨13, true, (18957/200000)⟩⟩, ⟨.polynomial 4, [98, 11, 91, 89, 56], ⟨14, true, (124143/1000000)⟩⟩, ⟨.polynomial 47, [99, 10, 92, 8, 57], ⟨18, true, (120751/1000000)⟩⟩, ⟨.polynomial 48, [92, 70, 15, 82, 48], ⟨389, true, (133277/1000000)⟩⟩, ⟨.polynomial 60, [100, 12, 94, 16, 68], ⟨129, true, (107603/1000000)⟩⟩, ⟨.polynomial 61, [74, 20, 24, 92, 84, 7, 63], ⟨367, true, (97769/1000000)⟩⟩, ⟨.polynomial 49, [85, 42, 73, 21, 2, 93, 64], ⟨369, true, (137843/1000000)⟩⟩, ⟨.polynomial 7, [90, 92, 83, 12, 42, 93, 67], ⟨137, true, (199151/1000000)⟩⟩]
def state27 : List Endpoint := [⟨137, true, (199151/1000000)⟩, ⟨369, true, (137843/1000000)⟩, ⟨367, true, (97769/1000000)⟩, ⟨129, true, (107603/1000000)⟩, ⟨389, true, (133277/1000000)⟩, ⟨18, true, (120751/1000000)⟩, ⟨14, true, (124143/1000000)⟩, ⟨13, true, (18957/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 8, [84, 21, 81, 94, 42, 93, 68], ⟨178, true, (2281/10000)⟩⟩, ⟨.polynomial 50, [82, 9, 75, 23, 18, 94, 65], ⟨479, true, (121327/1000000)⟩⟩, ⟨.polynomial 51, [77, 28, 26, 92, 27, 91, 62], ⟨68, true, (126073/1000000)⟩⟩, ⟨.polynomial 10, [96, 21, 81, 99, 11, 87, 61], ⟨279, true, (142527/1000000)⟩⟩, ⟨.polynomial 62, [92, 99, 98, 94, 45, 90, 74], ⟨146, true, (127311/1000000)⟩⟩, ⟨.polynomial 63, [46, 3, 8, 48, 16, 89, 42], ⟨139, true, (220017/1000000)⟩⟩, ⟨.polynomial 64, [102, 84, 24, 99, 9, 40, 71], ⟨157, true, (98573/1000000)⟩⟩, ⟨.polynomial 70, [30, 45, 103, 9, 48, 90, 47], ⟨267, true, (10867/62500)⟩⟩]
def state28 : List Endpoint := [⟨267, true, (10867/62500)⟩, ⟨157, true, (98573/1000000)⟩, ⟨139, true, (220017/1000000)⟩, ⟨146, true, (127311/1000000)⟩, ⟨279, true, (142527/1000000)⟩, ⟨68, true, (126073/1000000)⟩, ⟨479, true, (121327/1000000)⟩, ⟨178, true, (2281/10000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 53, [31, 53, 104, 95, 49, 90, 48], ⟨268, true, (37651/200000)⟩⟩, ⟨.polynomial 14, [105, 86, 93, 0, 24, 91, 46], ⟨168, true, (155631/1000000)⟩⟩, ⟨.polynomial 54, [33, 9, 106, 37, 51, 91, 50], ⟨278, true, (334149/1000000)⟩⟩, ⟨.polynomial 55, [112, 8, 93], ⟨48, true, (312073/1000000)⟩⟩, ⟨.polynomial 16, [22, 105, 46], ⟨245, true, (458759/1000000)⟩⟩, ⟨.polynomial 56, [108, 4, 95], ⟨248, true, (74851/200000)⟩⟩, ⟨.polynomial 17, [24, 10, 12], ⟨249, true, (490731/1000000)⟩⟩, ⟨.polynomial 19, [4, 11, 89], ⟨289, true, (142419/250000)⟩⟩]
def state29 : List Endpoint := [⟨289, true, (142419/250000)⟩, ⟨249, true, (490731/1000000)⟩, ⟨248, true, (74851/200000)⟩, ⟨245, true, (458759/1000000)⟩, ⟨48, true, (312073/1000000)⟩, ⟨278, true, (334149/1000000)⟩, ⟨168, true, (155631/1000000)⟩, ⟨268, true, (37651/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 65, [106, 18, 99], ⟨347, true, (283769/1000000)⟩⟩, ⟨.polynomial 20, [107, 18, 26], ⟨349, true, (17313/50000)⟩⟩, ⟨.polynomial 66, [52, 102, 11], ⟨145, true, (66091/200000)⟩⟩, ⟨.polynomial 21, [14, 101, 9], ⟨148, true, (187971/500000)⟩⟩, ⟨.polynomial 22, [19, 55, 94], ⟨189, true, (454191/1000000)⟩⟩, ⟨.polynomial 71, [52, 57], ⟨236, true, (92901/500000)⟩⟩, ⟨.polynomial 26, [45], ⟨123, true, (91331/250000)⟩⟩, ⟨.polynomial 27, [4], ⟨134, false, (133909/200000)⟩⟩]
def state30 : List Endpoint := [⟨134, false, (133909/200000)⟩, ⟨123, true, (91331/250000)⟩, ⟨236, true, (92901/500000)⟩, ⟨189, true, (454191/1000000)⟩, ⟨148, true, (187971/500000)⟩, ⟨145, true, (66091/200000)⟩, ⟨349, true, (17313/50000)⟩, ⟨347, true, (283769/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨134, false, (133909/200000)⟩, ⟨123, true, (91331/250000)⟩, ⟨236, true, (92901/500000)⟩, ⟨189, true, (454191/1000000)⟩, ⟨148, true, (187971/500000)⟩, ⟨349, true, (17313/50000)⟩, ⟨347, true, (283769/1000000)⟩, ⟨289, true, (142419/250000)⟩, ⟨249, true, (490731/1000000)⟩, ⟨248, true, (74851/200000)⟩, ⟨245, true, (458759/1000000)⟩, ⟨48, true, (312073/1000000)⟩, ⟨278, true, (334149/1000000)⟩, ⟨168, true, (155631/1000000)⟩, ⟨268, true, (37651/200000)⟩, ⟨267, true, (10867/62500)⟩, ⟨157, true, (98573/1000000)⟩, ⟨139, true, (220017/1000000)⟩, ⟨146, true, (127311/1000000)⟩, ⟨279, true, (142527/1000000)⟩, ⟨479, true, (121327/1000000)⟩, ⟨178, true, (2281/10000)⟩, ⟨137, true, (199151/1000000)⟩, ⟨369, true, (137843/1000000)⟩, ⟨129, true, (107603/1000000)⟩, ⟨389, true, (133277/1000000)⟩, ⟨18, true, (120751/1000000)⟩, ⟨14, true, (124143/1000000)⟩, ⟨13, true, (18957/200000)⟩, ⟨247, true, (226877/1000000)⟩, ⟨138, true, (2197/20000)⟩, ⟨235, true, (147341/500000)⟩, ⟨128, true, (300701/1000000)⟩, ⟨127, true, (73769/500000)⟩, ⟨234, true, (91331/250000)⟩, ⟨89, true, (433333/1000000)⟩, ⟨69, true, (364603/1000000)⟩, ⟨34, true, (169941/500000)⟩, ⟨136, true, (180023/1000000)⟩, ⟨269, false, (719081/1000000)⟩, ⟨256, false, (598417/1000000)⟩, ⟨457, true, (69441/500000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 31, 34, 36, 37, 38, 39, 47, 48, 49, 50, 52, 56, 57, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [60, 79, 84, 2, 8, 5], ⟨469, true, (117941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 4,8, false⟩, [58, 42, 83, 30, 56, 47], ⟨478, false, (257799/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [57, 73, 16, 86, 96, 29, 28], ⟨16, true, (105793/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,7, true⟩, [58, 74, 17, 87, 36, 76, 24], ⟨167, true, (59861/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [44, 72, 19, 86, 97, 92, 40], ⟨79, true, (135209/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [58, 48, 17, 87, 62, 14], ⟨247, false, (452889/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,6, true⟩, [59, 49, 18, 88, 46, 20], ⟨267, false, (407883/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [60, 50, 19, 89, 31, 76, 10], ⟨179, true, (135543/1000000)⟩⟩]
def state31 : List Endpoint := [⟨179, true, (135543/1000000)⟩, ⟨267, false, (407883/1000000)⟩, ⟨247, false, (452889/1000000)⟩, ⟨79, true, (135209/1000000)⟩, ⟨167, true, (59861/500000)⟩, ⟨16, true, (105793/1000000)⟩, ⟨478, false, (257799/500000)⟩, ⟨469, true, (117941/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [47, 73, 27, 23, 18, 83, 82], ⟨457, true, (8769/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [9, 27, 47, 88, 68, 66, 92], ⟨256, false, (74571/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [10, 28, 48, 89, 68, 64, 34], ⟨269, false, (716319/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [11, 29, 49, 90, 59, 56], ⟨169, false, (112679/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 28, 85, 3, 49, 104, 40], ⟨37, true, (9501/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [60, 29, 86, 4, 47, 44, 14], ⟨237, true, (323999/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [59, 6, 34, 87, 104, 11, 50], ⟨67, true, (139581/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [60, 7, 35, 88, 26, 41, 50], ⟨78, true, (21631/100000)⟩⟩]
def state32 : List Endpoint := [⟨78, true, (21631/100000)⟩, ⟨67, true, (139581/1000000)⟩, ⟨237, true, (323999/1000000)⟩, ⟨37, true, (9501/50000)⟩, ⟨169, false, (112679/200000)⟩, ⟨269, false, (716319/1000000)⟩, ⟨256, false, (74571/125000)⟩, ⟨457, true, (8769/62500)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [61, 8, 36, 89, 25, 48, 23], ⟨278, true, (361481/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [15, 83, 88, 89, 54, 4, 108], ⟨36, true, (15503/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [16, 84, 89, 90, 98, 40, 48], ⟨136, true, (182697/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [7, 84, 11, 15, 49, 95, 44], ⟨378, true, (5217/50000)⟩⟩, ⟨.polynomial 29, [2, 110, 99], ⟨34, true, (34103/100000)⟩⟩, ⟨.polynomial 30, [6, 16, 86], ⟨69, true, (36779/100000)⟩⟩, ⟨.polynomial 31, [6, 17, 85], ⟨89, true, (444519/1000000)⟩⟩, ⟨.polynomial 32, [25, 107, 102], ⟨234, true, (185901/500000)⟩⟩]
def state33 : List Endpoint := [⟨234, true, (185901/500000)⟩, ⟨89, true, (444519/1000000)⟩, ⟨69, true, (36779/100000)⟩, ⟨34, true, (34103/100000)⟩, ⟨378, true, (5217/50000)⟩, ⟨136, true, (182697/1000000)⟩, ⟨36, true, (15503/100000)⟩, ⟨278, true, (361481/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨234, true, (185901/500000)⟩, ⟨89, true, (444519/1000000)⟩, ⟨69, true, (36779/100000)⟩, ⟨34, true, (34103/100000)⟩, ⟨378, true, (5217/50000)⟩, ⟨136, true, (182697/1000000)⟩, ⟨278, true, (361481/1000000)⟩, ⟨237, true, (323999/1000000)⟩, ⟨269, false, (716319/1000000)⟩, ⟨256, false, (74571/125000)⟩, ⟨457, true, (8769/62500)⟩, ⟨179, true, (135543/1000000)⟩, ⟨267, false, (407883/1000000)⟩, ⟨247, false, (452889/1000000)⟩, ⟨167, true, (59861/500000)⟩, ⟨469, true, (117941/1000000)⟩, ⟨134, false, (133909/200000)⟩, ⟨123, true, (91331/250000)⟩, ⟨148, true, (187971/500000)⟩, ⟨347, true, (283769/1000000)⟩, ⟨249, true, (490731/1000000)⟩, ⟨168, true, (155631/1000000)⟩, ⟨139, true, (220017/1000000)⟩, ⟨279, true, (142527/1000000)⟩, ⟨479, true, (121327/1000000)⟩, ⟨178, true, (2281/10000)⟩, ⟨369, true, (137843/1000000)⟩, ⟨14, true, (124143/1000000)⟩, ⟨247, true, (226877/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 7, 10, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 28, 30, 32, 37, 41, 43, 44, 45, 47, 51, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 0, [28, 69, 10], ⟨245, true, (460181/1000000)⟩⟩, ⟨.polynomial 33, [70, 7, 31], ⟨258, true, (119893/200000)⟩⟩, ⟨.polynomial 35, [8, 25, 52], ⟨289, true, (37313/62500)⟩⟩, ⟨.polynomial 36, [69, 29, 18], ⟨349, true, (21799/62500)⟩⟩, ⟨.polynomial 38, [64, 28, 15], ⟨149, true, (34987/100000)⟩⟩, ⟨.polynomial 39, [63, 20, 56], ⟨489, true, (303941/1000000)⟩⟩, ⟨.polynomial 41, [31, 17, 56], ⟨189, true, (456643/1000000)⟩⟩, ⟨.polynomial 59, [24, 76, 14, 77, 53], ⟨127, true, (30643/200000)⟩⟩]
def state34 : List Endpoint := [⟨127, true, (30643/200000)⟩, ⟨189, true, (456643/1000000)⟩, ⟨489, true, (303941/1000000)⟩, ⟨149, true, (34987/100000)⟩, ⟨349, true, (21799/62500)⟩, ⟨289, true, (37313/62500)⟩, ⟨258, true, (119893/200000)⟩, ⟨245, true, (460181/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 67, [25, 6, 81, 78, 54], ⟨128, true, (321867/1000000)⟩⟩, ⟨.polynomial 42, [9, 73, 26, 77, 25], ⟨235, true, (30307/100000)⟩⟩, ⟨.polynomial 43, [27, 75, 83, 77, 57], ⟨138, true, (111283/1000000)⟩⟩, ⟨.polynomial 68, [11, 33, 28, 7, 27], ⟨239, true, (312483/1000000)⟩⟩, ⟨.polynomial 44, [12, 72, 84, 31, 28], ⟨247, true, (231521/1000000)⟩⟩, ⟨.polynomial 45, [84, 9, 33, 79, 60], ⟨469, true, (118297/1000000)⟩⟩, ⟨.polynomial 46, [13, 70, 84, 75, 48], ⟨259, true, (1796/15625)⟩⟩, ⟨.polynomial 69, [96, 82, 42, 32, 58], ⟨13, true, (3871/40000)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (3871/40000)⟩, ⟨259, true, (1796/15625)⟩, ⟨469, true, (118297/1000000)⟩, ⟨247, true, (231521/1000000)⟩, ⟨239, true, (312483/1000000)⟩, ⟨138, true, (111283/1000000)⟩, ⟨235, true, (30307/100000)⟩, ⟨128, true, (321867/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 4, [97, 11, 90, 88, 55], ⟨14, true, (62553/500000)⟩⟩, ⟨.polynomial 47, [98, 10, 91, 8, 56], ⟨18, true, (31447/250000)⟩⟩, ⟨.polynomial 48, [91, 69, 15, 81, 47], ⟨389, true, (139233/1000000)⟩⟩, ⟨.polynomial 60, [99, 12, 93, 16, 67], ⟨129, true, (111797/1000000)⟩⟩, ⟨.polynomial 61, [73, 20, 24, 91, 83, 7, 62], ⟨367, true, (99717/1000000)⟩⟩, ⟨.polynomial 49, [84, 41, 72, 21, 2, 92, 63], ⟨369, true, (3529/25000)⟩⟩, ⟨.polynomial 7, [89, 91, 82, 12, 41, 92, 66], ⟨137, true, (25171/125000)⟩⟩, ⟨.polynomial 8, [83, 21, 80, 93, 41, 92, 67], ⟨178, true, (233047/1000000)⟩⟩]
def state36 : List Endpoint := [⟨178, true, (233047/1000000)⟩, ⟨137, true, (25171/125000)⟩, ⟨369, true, (3529/25000)⟩, ⟨367, true, (99717/1000000)⟩, ⟨129, true, (111797/1000000)⟩, ⟨389, true, (139233/1000000)⟩, ⟨18, true, (31447/250000)⟩, ⟨14, true, (62553/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 50, [81, 9, 74, 23, 18, 93, 64], ⟨479, true, (983/8000)⟩⟩, ⟨.polynomial 51, [76, 28, 26, 91, 27, 90, 61], ⟨68, true, (127793/1000000)⟩⟩, ⟨.polynomial 10, [95, 21, 80, 98, 11, 86, 60], ⟨279, true, (71839/500000)⟩⟩, ⟨.polynomial 62, [91, 98, 97, 93, 44, 89, 73], ⟨146, true, (64283/500000)⟩⟩, ⟨.polynomial 63, [45, 3, 8, 47, 16, 88, 41], ⟨139, true, (116667/500000)⟩⟩, ⟨.polynomial 72, [20, 83, 22, 98, 9, 59, 67], ⟨157, true, (12637/125000)⟩⟩, ⟨.polynomial 70, [30, 44, 102, 9, 47, 89, 46], ⟨267, true, (36087/200000)⟩⟩, ⟨.polynomial 53, [31, 52, 103, 94, 48, 89, 47], ⟨268, true, (98059/500000)⟩⟩]
def state37 : List Endpoint := [⟨268, true, (98059/500000)⟩, ⟨267, true, (36087/200000)⟩, ⟨157, true, (12637/125000)⟩, ⟨139, true, (116667/500000)⟩, ⟨146, true, (64283/500000)⟩, ⟨279, true, (71839/500000)⟩, ⟨68, true, (127793/1000000)⟩, ⟨479, true, (983/8000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 14, [104, 85, 92, 0, 24, 90, 45], ⟨168, true, (19861/125000)⟩⟩, ⟨.polynomial 55, [110, 7, 91], ⟨48, true, (313793/1000000)⟩⟩, ⟨.polynomial 16, [21, 103, 44], ⟨245, true, (18593/40000)⟩⟩, ⟨.polynomial 56, [106, 3, 93], ⟨248, true, (191059/500000)⟩⟩, ⟨.polynomial 17, [23, 9, 11], ⟨249, true, (249037/500000)⟩⟩, ⟨.polynomial 19, [43, 10, 87], ⟨289, true, (598159/1000000)⟩⟩, ⟨.polynomial 65, [104, 17, 97], ⟨347, true, (285717/1000000)⟩⟩, ⟨.polynomial 20, [105, 17, 25], ⟨349, true, (352457/1000000)⟩⟩]
def state38 : List Endpoint := [⟨349, true, (352457/1000000)⟩, ⟨347, true, (285717/1000000)⟩, ⟨289, true, (598159/1000000)⟩, ⟨249, true, (249037/500000)⟩, ⟨248, true, (191059/500000)⟩, ⟨245, true, (18593/40000)⟩, ⟨48, true, (313793/1000000)⟩, ⟨168, true, (19861/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 66, [50, 100, 10], ⟨145, true, (209/625)⟩⟩, ⟨.polynomial 21, [13, 99, 8], ⟨148, true, (190227/500000)⟩⟩, ⟨.polynomial 22, [18, 53, 92], ⟨189, true, (46159/100000)⟩⟩, ⟨.polynomial 71, [50, 55], ⟨236, true, (3044/15625)⟩⟩, ⟨.polynomial 26, [44], ⟨123, true, (185901/500000)⟩⟩, ⟨.polynomial 27, [4], ⟨134, false, (416/625)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [93, 112, 117, 2, 9, 6], ⟨469, true, (119849/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [89, 105, 15, 118, 128, 30, 29], ⟨16, true, (2679/25000)⟩⟩]
def state39 : List Endpoint := [⟨16, true, (2679/25000)⟩, ⟨469, true, (119849/1000000)⟩, ⟨134, false, (416/625)⟩, ⟨123, true, (185901/500000)⟩, ⟨236, true, (3044/15625)⟩, ⟨189, true, (46159/100000)⟩, ⟨148, true, (190227/500000)⟩, ⟨145, true, (209/625)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨16, true, (2679/25000)⟩, ⟨469, true, (119849/1000000)⟩, ⟨134, false, (416/625)⟩, ⟨123, true, (185901/500000)⟩, ⟨236, true, (3044/15625)⟩, ⟨189, true, (46159/100000)⟩, ⟨148, true, (190227/500000)⟩, ⟨347, true, (285717/1000000)⟩, ⟨289, true, (598159/1000000)⟩, ⟨249, true, (249037/500000)⟩, ⟨248, true, (191059/500000)⟩, ⟨245, true, (18593/40000)⟩, ⟨48, true, (313793/1000000)⟩, ⟨168, true, (19861/125000)⟩, ⟨268, true, (98059/500000)⟩, ⟨267, true, (36087/200000)⟩, ⟨157, true, (12637/125000)⟩, ⟨139, true, (116667/500000)⟩, ⟨146, true, (64283/500000)⟩, ⟨279, true, (71839/500000)⟩, ⟨479, true, (983/8000)⟩, ⟨178, true, (233047/1000000)⟩, ⟨137, true, (25171/125000)⟩, ⟨369, true, (3529/25000)⟩, ⟨129, true, (111797/1000000)⟩, ⟨389, true, (139233/1000000)⟩, ⟨18, true, (31447/250000)⟩, ⟨14, true, (62553/500000)⟩, ⟨13, true, (3871/40000)⟩, ⟨247, true, (231521/1000000)⟩, ⟨239, true, (312483/1000000)⟩, ⟨138, true, (111283/1000000)⟩, ⟨128, true, (321867/1000000)⟩, ⟨127, true, (30643/200000)⟩, ⟨234, true, (185901/500000)⟩, ⟨89, true, (444519/1000000)⟩, ⟨69, true, (36779/100000)⟩, ⟨34, true, (34103/100000)⟩, ⟨136, true, (182697/1000000)⟩, ⟨278, true, (361481/1000000)⟩, ⟨269, false, (716319/1000000)⟩, ⟨256, false, (74571/125000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 32, 35, 36, 37, 39, 40, 48, 49, 50, 51, 53, 54, 56, 57, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 1,7, true⟩, [55, 70, 14, 82, 33, 72, 21], ⟨167, true, (121219/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [42, 68, 16, 81, 92, 87, 37], ⟨79, true, (135837/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [55, 45, 41, 82, 58, 12], ⟨247, false, (226009/500000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,6, true⟩, [56, 46, 42, 83, 44, 17], ⟨267, false, (405687/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 4,8, false⟩, [57, 47, 43, 84, 59, 50], ⟨478, false, (514249/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [58, 48, 44, 85, 29, 73, 10], ⟨179, true, (137087/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [46, 70, 25, 21, 17, 80, 79], ⟨457, true, (70637/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [58, 69, 26, 46, 99, 33, 92], ⟨17, true, (49187/500000)⟩⟩]
def state40 : List Endpoint := [⟨17, true, (49187/500000)⟩, ⟨457, true, (70637/500000)⟩, ⟨179, true, (137087/1000000)⟩, ⟨478, false, (514249/1000000)⟩, ⟨267, false, (405687/1000000)⟩, ⟨247, false, (226009/500000)⟩, ⟨79, true, (135837/1000000)⟩, ⟨167, true, (121219/1000000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [10, 26, 46, 86, 66, 64, 89], ⟨256, false, (148847/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [11, 27, 47, 87, 66, 63, 33], ⟨269, false, (714551/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 28, 48, 88, 58, 55], ⟨169, false, (112437/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 27, 83, 4, 48, 101, 39], ⟨37, true, (38523/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [57, 6, 32, 84, 100, 12, 48], ⟨67, true, (70211/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [58, 7, 33, 85, 25, 39, 48], ⟨78, true, (13879/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [59, 8, 34, 86, 48, 17, 44], ⟨237, true, (169637/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [60, 9, 35, 87, 25, 47, 23], ⟨278, true, (380859/1000000)⟩⟩]
def state41 : List Endpoint := [⟨278, true, (380859/1000000)⟩, ⟨237, true, (169637/500000)⟩, ⟨78, true, (13879/62500)⟩, ⟨67, true, (70211/500000)⟩, ⟨37, true, (38523/200000)⟩, ⟨169, false, (112437/200000)⟩, ⟨269, false, (714551/1000000)⟩, ⟨256, false, (148847/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [11, 81, 86, 87, 53, 4, 105], ⟨36, true, (15587/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,1, true⟩, [12, 82, 87, 88, 44, 9, 43], ⟨16, true, (54083/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [13, 83, 88, 89, 97, 40, 49], ⟨136, true, (184203/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [8, 83, 13, 18, 50, 94, 44], ⟨378, true, (105993/1000000)⟩⟩, ⟨.polynomial 29, [3, 108, 98], ⟨34, true, (34187/100000)⟩⟩, ⟨.polynomial 30, [8, 19, 85], ⟨69, true, (369259/1000000)⟩⟩, ⟨.polynomial 31, [8, 20, 84], ⟨89, true, (450901/1000000)⟩⟩, ⟨.polynomial 32, [27, 105, 101], ⟨234, true, (23801/62500)⟩⟩]
def state42 : List Endpoint := [⟨234, true, (23801/62500)⟩, ⟨89, true, (450901/1000000)⟩, ⟨69, true, (369259/1000000)⟩, ⟨34, true, (34187/100000)⟩, ⟨378, true, (105993/1000000)⟩, ⟨136, true, (184203/1000000)⟩, ⟨16, true, (54083/500000)⟩, ⟨36, true, (15587/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨234, true, (23801/62500)⟩, ⟨89, true, (450901/1000000)⟩, ⟨69, true, (369259/1000000)⟩, ⟨34, true, (34187/100000)⟩, ⟨378, true, (105993/1000000)⟩, ⟨136, true, (184203/1000000)⟩, ⟨16, true, (54083/500000)⟩, ⟨278, true, (380859/1000000)⟩, ⟨237, true, (169637/500000)⟩, ⟨269, false, (714551/1000000)⟩, ⟨256, false, (148847/250000)⟩, ⟨457, true, (70637/500000)⟩, ⟨179, true, (137087/1000000)⟩, ⟨267, false, (405687/1000000)⟩, ⟨247, false, (226009/500000)⟩, ⟨167, true, (121219/1000000)⟩, ⟨469, true, (119849/1000000)⟩, ⟨134, false, (416/625)⟩, ⟨123, true, (185901/500000)⟩, ⟨148, true, (190227/500000)⟩, ⟨347, true, (285717/1000000)⟩, ⟨249, true, (249037/500000)⟩, ⟨168, true, (19861/125000)⟩, ⟨139, true, (116667/500000)⟩, ⟨279, true, (71839/500000)⟩, ⟨479, true, (983/8000)⟩, ⟨178, true, (233047/1000000)⟩, ⟨369, true, (3529/25000)⟩, ⟨247, true, (231521/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 8, 9, 14, 15, 17, 18, 20, 21, 23, 25, 26, 27, 30, 31, 33, 37, 41, 43, 44, 45, 47, 53, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 0, [28, 67, 11], ⟨245, true, (93159/200000)⟩⟩, ⟨.polynomial 33, [68, 8, 31], ⟨258, true, (618843/1000000)⟩⟩, ⟨.polynomial 35, [9, 26, 51], ⟨289, true, (617537/1000000)⟩⟩, ⟨.polynomial 36, [68, 30, 19], ⟨349, true, (354009/1000000)⟩⟩, ⟨.polynomial 38, [63, 29, 16], ⟨149, true, (176481/500000)⟩⟩, ⟨.polynomial 39, [62, 21, 55], ⟨489, true, (305849/1000000)⟩⟩, ⟨.polynomial 41, [32, 18, 55], ⟨189, true, (231567/500000)⟩⟩, ⟨.polynomial 59, [25, 74, 15, 75, 52], ⟨127, true, (19889/125000)⟩⟩]
def state43 : List Endpoint := [⟨127, true, (19889/125000)⟩, ⟨189, true, (231567/500000)⟩, ⟨489, true, (305849/1000000)⟩, ⟨149, true, (176481/500000)⟩, ⟨349, true, (354009/1000000)⟩, ⟨289, true, (617537/1000000)⟩, ⟨258, true, (618843/1000000)⟩, ⟨245, true, (93159/200000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 67, [26, 6, 79, 76, 53], ⟨128, true, (21037/62500)⟩⟩, ⟨.polynomial 43, [27, 73, 80, 75, 55], ⟨138, true, (28049/250000)⟩⟩, ⟨.polynomial 68, [10, 33, 28, 6, 27], ⟨239, true, (331247/1000000)⟩⟩, ⟨.polynomial 44, [11, 70, 81, 31, 28], ⟨247, true, (47079/200000)⟩⟩, ⟨.polynomial 45, [81, 8, 33, 77, 58], ⟨469, true, (30017/250000)⟩⟩, ⟨.polynomial 46, [12, 68, 81, 73, 47], ⟨259, true, (115851/1000000)⟩⟩, ⟨.polynomial 4, [92, 9, 86, 84, 53], ⟨14, true, (25121/200000)⟩⟩, ⟨.polynomial 47, [93, 8, 87, 6, 54], ⟨18, true, (2019/15625)⟩⟩]
def state44 : List Endpoint := [⟨18, true, (2019/15625)⟩, ⟨14, true, (25121/200000)⟩, ⟨259, true, (115851/1000000)⟩, ⟨469, true, (30017/250000)⟩, ⟨247, true, (47079/200000)⟩, ⟨239, true, (331247/1000000)⟩, ⟨138, true, (28049/250000)⟩, ⟨128, true, (21037/62500)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 48, [87, 66, 13, 78, 45], ⟨389, true, (8961/62500)⟩⟩, ⟨.polynomial 60, [94, 10, 89, 14, 64], ⟨129, true, (14333/125000)⟩⟩, ⟨.polynomial 61, [70, 18, 22, 87, 80, 6, 60], ⟨367, true, (50883/500000)⟩⟩, ⟨.polynomial 49, [81, 40, 69, 19, 2, 88, 61], ⟨369, true, (9003/62500)⟩⟩, ⟨.polynomial 8, [79, 18, 76, 88, 39, 87, 63], ⟨178, true, (236267/1000000)⟩⟩, ⟨.polynomial 50, [77, 7, 70, 20, 15, 88, 61], ⟨479, true, (12401/100000)⟩⟩, ⟨.polynomial 51, [72, 25, 23, 87, 24, 86, 58], ⟨68, true, (32189/250000)⟩⟩, ⟨.polynomial 10, [90, 18, 76, 93, 9, 82, 57], ⟨279, true, (36081/250000)⟩⟩]
def state45 : List Endpoint := [⟨279, true, (36081/250000)⟩, ⟨68, true, (32189/250000)⟩, ⟨479, true, (12401/100000)⟩, ⟨178, true, (236267/1000000)⟩, ⟨369, true, (9003/62500)⟩, ⟨367, true, (50883/500000)⟩, ⟨129, true, (14333/125000)⟩, ⟨389, true, (8961/62500)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 62, [87, 93, 92, 89, 42, 85, 69], ⟨146, true, (129367/1000000)⟩⟩, ⟨.polynomial 63, [43, 3, 7, 45, 14, 84, 39], ⟨139, true, (242633/1000000)⟩⟩, ⟨.polynomial 72, [17, 79, 19, 93, 8, 56, 64], ⟨157, true, (103821/1000000)⟩⟩, ⟨.polynomial 70, [27, 42, 97, 8, 45, 85, 44], ⟨267, true, (93097/500000)⟩⟩, ⟨.polynomial 53, [28, 50, 98, 90, 46, 85, 45], ⟨268, true, (50539/250000)⟩⟩, ⟨.polynomial 14, [99, 81, 88, 0, 21, 86, 43], ⟨168, true, (3233/20000)⟩⟩, ⟨.polynomial 55, [105, 7, 87], ⟨48, true, (78689/250000)⟩⟩, ⟨.polynomial 16, [19, 98, 42], ⟨245, true, (469669/1000000)⟩⟩]
def state46 : List Endpoint := [⟨245, true, (469669/1000000)⟩, ⟨48, true, (78689/250000)⟩, ⟨168, true, (3233/20000)⟩, ⟨268, true, (50539/250000)⟩, ⟨267, true, (93097/500000)⟩, ⟨157, true, (103821/1000000)⟩, ⟨139, true, (242633/1000000)⟩, ⟨146, true, (129367/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [101, 3, 89], ⟨248, true, (97039/250000)⟩⟩, ⟨.polynomial 17, [21, 9, 11], ⟨249, true, (503729/1000000)⟩⟩, ⟨.polynomial 18, [101, 6, 88], ⟨256, true, (186097/500000)⟩⟩, ⟨.polynomial 19, [42, 11, 84], ⟨289, true, (618183/1000000)⟩⟩, ⟨.polynomial 65, [101, 17, 94], ⟨347, true, (143883/500000)⟩⟩, ⟨.polynomial 20, [102, 17, 24], ⟨349, true, (89279/250000)⟩⟩, ⟨.polynomial 66, [49, 97, 11], ⟨145, true, (67619/200000)⟩⟩, ⟨.polynomial 21, [14, 96, 9], ⟨148, true, (384017/1000000)⟩⟩]
def state47 : List Endpoint := [⟨148, true, (384017/1000000)⟩, ⟨145, true, (67619/200000)⟩, ⟨349, true, (89279/250000)⟩, ⟨347, true, (143883/500000)⟩, ⟨289, true, (618183/1000000)⟩, ⟨256, true, (186097/500000)⟩, ⟨249, true, (503729/1000000)⟩, ⟨248, true, (97039/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 22, [19, 52, 89], ⟨189, true, (233177/500000)⟩⟩, ⟨.polynomial 73, [49, 89], ⟨37, true, (12221/62500)⟩⟩, ⟨.polynomial 71, [50, 55], ⟨236, true, (204729/1000000)⟩⟩, ⟨.polynomial 26, [43], ⟨123, true, (23801/62500)⟩⟩, ⟨.polynomial 27, [5], ⟨134, false, (132381/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [91, 110, 114, 2, 1, 0], ⟨136, false, (52713/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [92, 111, 115, 3, 12, 8], ⟨469, true, (60651/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,7, true⟩, [89, 104, 18, 116, 39, 106, 26], ⟨167, true, (122503/1000000)⟩⟩]
def state48 : List Endpoint := [⟨167, true, (122503/1000000)⟩, ⟨469, true, (60651/500000)⟩, ⟨136, false, (52713/125000)⟩, ⟨134, false, (132381/200000)⟩, ⟨123, true, (23801/62500)⟩, ⟨236, true, (204729/1000000)⟩, ⟨37, true, (12221/62500)⟩, ⟨189, true, (233177/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨167, true, (122503/1000000)⟩, ⟨469, true, (60651/500000)⟩, ⟨136, false, (52713/125000)⟩, ⟨134, false, (132381/200000)⟩, ⟨123, true, (23801/62500)⟩, ⟨236, true, (204729/1000000)⟩, ⟨37, true, (12221/62500)⟩, ⟨189, true, (233177/500000)⟩, ⟨148, true, (384017/1000000)⟩, ⟨347, true, (143883/500000)⟩, ⟨289, true, (618183/1000000)⟩, ⟨256, true, (186097/500000)⟩, ⟨249, true, (503729/1000000)⟩, ⟨248, true, (97039/250000)⟩, ⟨245, true, (469669/1000000)⟩, ⟨48, true, (78689/250000)⟩, ⟨168, true, (3233/20000)⟩, ⟨268, true, (50539/250000)⟩, ⟨267, true, (93097/500000)⟩, ⟨139, true, (242633/1000000)⟩, ⟨146, true, (129367/1000000)⟩, ⟨279, true, (36081/250000)⟩, ⟨479, true, (12401/100000)⟩, ⟨178, true, (236267/1000000)⟩, ⟨369, true, (9003/62500)⟩, ⟨129, true, (14333/125000)⟩, ⟨389, true, (8961/62500)⟩, ⟨18, true, (2019/15625)⟩, ⟨14, true, (25121/200000)⟩, ⟨247, true, (47079/200000)⟩, ⟨239, true, (331247/1000000)⟩, ⟨138, true, (28049/250000)⟩, ⟨128, true, (21037/62500)⟩, ⟨234, true, (23801/62500)⟩, ⟨89, true, (450901/1000000)⟩, ⟨69, true, (369259/1000000)⟩, ⟨34, true, (34187/100000)⟩, ⟨136, true, (184203/1000000)⟩, ⟨16, true, (54083/500000)⟩, ⟨278, true, (380859/1000000)⟩, ⟨269, false, (714551/1000000)⟩, ⟨256, false, (148847/250000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 36, 37, 38, 39, 48, 49, 50, 51, 53, 54, 55, 57, 58, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [41, 67, 18, 80, 90, 86, 35], ⟨79, true, (136151/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [54, 44, 40, 81, 57, 14], ⟨247, false, (451349/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,6, true⟩, [55, 45, 41, 82, 43, 19], ⟨267, false, (101043/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 4,8, false⟩, [56, 46, 42, 83, 58, 49], ⟨478, false, (127589/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [57, 47, 43, 84, 29, 72, 11], ⟨179, true, (13811/100000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [45, 69, 26, 23, 19, 79, 78], ⟨457, true, (17753/125000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [57, 68, 27, 45, 97, 33, 91], ⟨17, true, (98963/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [10, 27, 44, 85, 65, 63, 88], ⟨256, false, (118873/200000)⟩⟩]
def state49 : List Endpoint := [⟨256, false, (118873/200000)⟩, ⟨17, true, (98963/1000000)⟩, ⟨457, true, (17753/125000)⟩, ⟨179, true, (13811/100000)⟩, ⟨478, false, (127589/250000)⟩, ⟨267, false, (101043/250000)⟩, ⟨247, false, (451349/1000000)⟩, ⟨79, true, (136151/1000000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [11, 28, 45, 86, 65, 62, 33], ⟨269, false, (356547/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 29, 46, 87, 57, 54], ⟨169, false, (561211/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [55, 5, 32, 82, 98, 48, 45], ⟨67, true, (17613/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [56, 6, 33, 83, 26, 38, 45], ⟨78, true, (14107/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [57, 7, 34, 84, 45, 16, 42], ⟨237, true, (17691/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [58, 8, 35, 85, 26, 45, 23], ⟨278, true, (197231/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [10, 79, 84, 85, 50, 20, 103], ⟨36, true, (31407/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,1, true⟩, [11, 80, 85, 86, 43, 8, 42], ⟨16, true, (10933/100000)⟩⟩]
def state50 : List Endpoint := [⟨16, true, (10933/100000)⟩, ⟨36, true, (31407/200000)⟩, ⟨278, true, (197231/500000)⟩, ⟨237, true, (17691/50000)⟩, ⟨78, true, (14107/62500)⟩, ⟨67, true, (17613/125000)⟩, ⟨169, false, (561211/1000000)⟩, ⟨269, false, (356547/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [6, 80, 11, 16, 47, 91, 42], ⟨378, true, (107177/1000000)⟩⟩, ⟨.polynomial 29, [2, 105, 95], ⟨34, true, (68607/200000)⟩⟩, ⟨.polynomial 30, [7, 17, 82], ⟨69, true, (74011/200000)⟩⟩, ⟨.polynomial 31, [7, 18, 81], ⟨89, true, (454863/1000000)⟩⟩, ⟨.polynomial 32, [25, 102, 98], ⟨234, true, (390729/1000000)⟩⟩, ⟨.polynomial 0, [50, 101, 15], ⟨245, true, (470419/1000000)⟩⟩, ⟨.polynomial 33, [102, 8, 65], ⟨258, true, (316223/500000)⟩⟩, ⟨.polynomial 35, [9, 44, 85], ⟨289, true, (315893/500000)⟩⟩]
def state51 : List Endpoint := [⟨289, true, (315893/500000)⟩, ⟨258, true, (316223/500000)⟩, ⟨245, true, (470419/1000000)⟩, ⟨234, true, (390729/1000000)⟩, ⟨89, true, (454863/1000000)⟩, ⟨69, true, (74011/200000)⟩, ⟨34, true, (68607/200000)⟩, ⟨378, true, (107177/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨289, true, (315893/500000)⟩, ⟨258, true, (316223/500000)⟩, ⟨245, true, (470419/1000000)⟩, ⟨234, true, (390729/1000000)⟩, ⟨89, true, (454863/1000000)⟩, ⟨69, true, (74011/200000)⟩, ⟨34, true, (68607/200000)⟩, ⟨378, true, (107177/1000000)⟩, ⟨16, true, (10933/100000)⟩, ⟨278, true, (197231/500000)⟩, ⟨237, true, (17691/50000)⟩, ⟨269, false, (356547/500000)⟩, ⟨256, false, (118873/200000)⟩, ⟨457, true, (17753/125000)⟩, ⟨179, true, (13811/100000)⟩, ⟨267, false, (101043/250000)⟩, ⟨247, false, (451349/1000000)⟩, ⟨167, true, (122503/1000000)⟩, ⟨469, true, (60651/500000)⟩, ⟨136, false, (52713/125000)⟩, ⟨134, false, (132381/200000)⟩, ⟨123, true, (23801/62500)⟩, ⟨236, true, (204729/1000000)⟩, ⟨148, true, (384017/1000000)⟩, ⟨347, true, (143883/500000)⟩, ⟨256, true, (186097/500000)⟩, ⟨249, true, (503729/1000000)⟩, ⟨168, true, (3233/20000)⟩, ⟨139, true, (242633/1000000)⟩, ⟨146, true, (129367/1000000)⟩, ⟨479, true, (12401/100000)⟩, ⟨178, true, (236267/1000000)⟩, ⟨369, true, (9003/62500)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 16, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 32, 33, 35, 36, 40, 43, 44, 46, 47, 48, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [69, 32, 18], ⟨349, true, (7167/20000)⟩⟩, ⟨.polynomial 38, [64, 31, 15], ⟨149, true, (4439/12500)⟩⟩, ⟨.polynomial 39, [63, 20, 56], ⟨489, true, (153651/500000)⟩⟩, ⟨.polynomial 40, [20, 17, 58], ⟨169, true, (353613/1000000)⟩⟩, ⟨.polynomial 41, [35, 18, 57], ⟨189, true, (467377/1000000)⟩⟩, ⟨.polynomial 74, [26, 30, 27, 77, 54], ⟨126, true, (32067/125000)⟩⟩, ⟨.polynomial 59, [27, 77, 16, 78, 55], ⟨127, true, (82539/500000)⟩⟩, ⟨.polynomial 67, [28, 8, 82, 79, 56], ⟨128, true, (2193/6250)⟩⟩]
def state52 : List Endpoint := [⟨128, true, (2193/6250)⟩, ⟨127, true, (82539/500000)⟩, ⟨126, true, (32067/125000)⟩, ⟨189, true, (467377/1000000)⟩, ⟨169, true, (353613/1000000)⟩, ⟨489, true, (153651/500000)⟩, ⟨149, true, (4439/12500)⟩, ⟨349, true, (7167/20000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 43, [29, 76, 83, 78, 58], ⟨138, true, (56733/500000)⟩⟩, ⟨.polynomial 68, [12, 37, 30, 8, 29], ⟨239, true, (349399/1000000)⟩⟩, ⟨.polynomial 44, [13, 73, 84, 34, 30], ⟨247, true, (29927/125000)⟩⟩, ⟨.polynomial 46, [13, 70, 83, 75, 49], ⟨259, true, (116599/1000000)⟩⟩, ⟨.polynomial 4, [94, 10, 88, 86, 55], ⟨14, true, (62977/500000)⟩⟩, ⟨.polynomial 47, [95, 8, 89, 5, 56], ⟨18, true, (13221/100000)⟩⟩, ⟨.polynomial 75, [83, 10, 46, 43, 33], ⟨469, true, (122173/1000000)⟩⟩, ⟨.polynomial 48, [90, 69, 15, 81, 48], ⟨389, true, (146251/1000000)⟩⟩]
def state53 : List Endpoint := [⟨389, true, (146251/1000000)⟩, ⟨469, true, (122173/1000000)⟩, ⟨18, true, (13221/100000)⟩, ⟨14, true, (62977/500000)⟩, ⟨259, true, (116599/1000000)⟩, ⟨247, true, (29927/125000)⟩, ⟨239, true, (349399/1000000)⟩, ⟨138, true, (56733/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 60, [97, 11, 92, 16, 67], ⟨129, true, (58313/500000)⟩⟩, ⟨.polynomial 61, [73, 20, 24, 90, 83, 6, 63], ⟨367, true, (103897/1000000)⟩⟩, ⟨.polynomial 49, [84, 44, 72, 21, 2, 91, 64], ⟨369, true, (146647/1000000)⟩⟩, ⟨.polynomial 8, [82, 20, 79, 91, 42, 90, 66], ⟨178, true, (238581/1000000)⟩⟩, ⟨.polynomial 50, [80, 8, 73, 22, 17, 91, 64], ⟨479, true, (31233/250000)⟩⟩, ⟨.polynomial 51, [75, 27, 25, 90, 26, 89, 61], ⟨68, true, (32353/250000)⟩⟩, ⟨.polynomial 10, [93, 20, 79, 96, 10, 85, 60], ⟨279, true, (144793/1000000)⟩⟩, ⟨.polynomial 62, [90, 96, 95, 92, 44, 88, 72], ⟨146, true, (1631/12500)⟩⟩]
def state54 : List Endpoint := [⟨146, true, (1631/12500)⟩, ⟨279, true, (144793/1000000)⟩, ⟨68, true, (32353/250000)⟩, ⟨479, true, (31233/250000)⟩, ⟨178, true, (238581/1000000)⟩, ⟨369, true, (146647/1000000)⟩, ⟨367, true, (103897/1000000)⟩, ⟨129, true, (58313/500000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 63, [45, 3, 7, 48, 14, 87, 40], ⟨139, true, (251759/1000000)⟩⟩, ⟨.polynomial 72, [17, 82, 20, 96, 8, 59, 67], ⟨157, true, (1658/15625)⟩⟩, ⟨.polynomial 70, [29, 43, 100, 8, 47, 88, 46], ⟨267, true, (4811/25000)⟩⟩, ⟨.polynomial 53, [30, 54, 101, 93, 48, 88, 47], ⟨268, true, (208561/1000000)⟩⟩, ⟨.polynomial 14, [102, 84, 91, 0, 21, 89, 44], ⟨168, true, (82219/500000)⟩⟩, ⟨.polynomial 76, [50, 83, 23, 13, 51, 24, 71], ⟨136, true, (9619/50000)⟩⟩, ⟨.polynomial 55, [109, 8, 91], ⟨48, true, (78853/250000)⟩⟩, ⟨.polynomial 16, [20, 102, 44], ⟨245, true, (11861/25000)⟩⟩]
def state55 : List Endpoint := [⟨245, true, (11861/25000)⟩, ⟨48, true, (78853/250000)⟩, ⟨136, true, (9619/50000)⟩, ⟨168, true, (82219/500000)⟩, ⟨268, true, (208561/1000000)⟩, ⟨267, true, (4811/25000)⟩, ⟨157, true, (1658/15625)⟩, ⟨139, true, (251759/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 56, [105, 4, 93], ⟨248, true, (394561/1000000)⟩⟩, ⟨.polynomial 17, [22, 10, 12], ⟨249, true, (509141/1000000)⟩⟩, ⟨.polynomial 18, [105, 7, 92], ⟨256, true, (9461/25000)⟩⟩, ⟨.polynomial 19, [44, 12, 88], ⟨289, true, (126451/200000)⟩⟩, ⟨.polynomial 65, [105, 18, 98], ⟨347, true, (289897/1000000)⟩⟩, ⟨.polynomial 20, [106, 18, 22], ⟨349, true, (18091/50000)⟩⟩, ⟨.polynomial 66, [51, 101, 12], ⟨145, true, (21321/62500)⟩⟩, ⟨.polynomial 21, [15, 100, 10], ⟨148, true, (193959/500000)⟩⟩]
def state56 : List Endpoint := [⟨148, true, (193959/500000)⟩, ⟨145, true, (21321/62500)⟩, ⟨349, true, (18091/50000)⟩, ⟨347, true, (289897/1000000)⟩, ⟨289, true, (126451/200000)⟩, ⟨256, true, (9461/25000)⟩, ⟨249, true, (509141/1000000)⟩, ⟨248, true, (394561/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨148, true, (193959/500000)⟩, ⟨145, true, (21321/62500)⟩, ⟨349, true, (18091/50000)⟩, ⟨347, true, (289897/1000000)⟩, ⟨289, true, (126451/200000)⟩, ⟨256, true, (9461/25000)⟩, ⟨249, true, (509141/1000000)⟩, ⟨248, true, (394561/1000000)⟩, ⟨245, true, (11861/25000)⟩, ⟨48, true, (78853/250000)⟩, ⟨136, true, (9619/50000)⟩, ⟨168, true, (82219/500000)⟩, ⟨268, true, (208561/1000000)⟩, ⟨267, true, (4811/25000)⟩, ⟨139, true, (251759/1000000)⟩, ⟨146, true, (1631/12500)⟩, ⟨279, true, (144793/1000000)⟩, ⟨479, true, (31233/250000)⟩, ⟨178, true, (238581/1000000)⟩, ⟨369, true, (146647/1000000)⟩, ⟨129, true, (58313/500000)⟩, ⟨389, true, (146251/1000000)⟩, ⟨18, true, (13221/100000)⟩, ⟨14, true, (62977/500000)⟩, ⟨247, true, (29927/125000)⟩, ⟨239, true, (349399/1000000)⟩, ⟨138, true, (56733/500000)⟩, ⟨128, true, (2193/6250)⟩, ⟨127, true, (82539/500000)⟩, ⟨234, true, (390729/1000000)⟩, ⟨89, true, (454863/1000000)⟩, ⟨69, true, (74011/200000)⟩, ⟨34, true, (68607/200000)⟩, ⟨16, true, (10933/100000)⟩, ⟨278, true, (197231/500000)⟩, ⟨237, true, (17691/50000)⟩, ⟨269, false, (356547/500000)⟩, ⟨256, false, (118873/200000)⟩, ⟨179, true, (13811/100000)⟩, ⟨267, false, (101043/250000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 29, 30, 31, 32, 33, 43, 44, 45, 46, 48, 49, 50, 51, 52, 54, 55, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 22, [18, 38, 60], ⟨189, true, (469691/1000000)⟩⟩, ⟨.polynomial 73, [36, 60], ⟨37, true, (203919/1000000)⟩⟩, ⟨.polynomial 71, [37, 41], ⟨236, true, (214031/1000000)⟩⟩, ⟨.polynomial 26, [32], ⟨123, true, (390729/1000000)⟩⟩, ⟨.polynomial 27, [5], ⟨134, false, (41179/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [62, 81, 85, 2, 1, 0], ⟨136, false, (104531/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,9, false⟩, [63, 82, 86, 3, 12, 8], ⟨469, true, (15341/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,7, true⟩, [60, 75, 19, 87, 35, 77, 25], ⟨167, true, (12367/100000)⟩⟩]
def state57 : List Endpoint := [⟨167, true, (12367/100000)⟩, ⟨469, true, (15341/125000)⟩, ⟨136, false, (104531/250000)⟩, ⟨134, false, (41179/62500)⟩, ⟨123, true, (390729/1000000)⟩, ⟨236, true, (214031/1000000)⟩, ⟨37, true, (203919/1000000)⟩, ⟨189, true, (469691/1000000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [45, 73, 21, 86, 96, 92, 39], ⟨79, true, (2727/20000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [60, 50, 43, 87, 63, 16], ⟨247, false, (450639/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,6, true⟩, [61, 51, 44, 88, 47, 22], ⟨267, false, (40273/100000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 4,8, false⟩, [62, 52, 45, 89, 64, 55], ⟨478, false, (63453/125000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [63, 53, 46, 90, 32, 78, 11], ⟨179, true, (138819/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [49, 75, 29, 26, 21, 85, 84], ⟨457, true, (71373/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [63, 74, 30, 48, 103, 36, 97], ⟨17, true, (99477/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [10, 30, 25, 91, 71, 69, 94], ⟨256, false, (592851/1000000)⟩⟩]
def state58 : List Endpoint := [⟨256, false, (592851/1000000)⟩, ⟨17, true, (99477/1000000)⟩, ⟨457, true, (71373/500000)⟩, ⟨179, true, (138819/1000000)⟩, ⟨478, false, (63453/125000)⟩, ⟨267, false, (40273/100000)⟩, ⟨247, false, (450639/1000000)⟩, ⟨79, true, (2727/20000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [11, 31, 26, 92, 71, 68, 36], ⟨269, false, (142371/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [12, 32, 27, 93, 63, 60], ⟨169, false, (559197/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [61, 5, 35, 88, 104, 51, 49], ⟨67, true, (141309/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [62, 6, 36, 89, 28, 41, 49], ⟨78, true, (228527/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [63, 7, 37, 90, 49, 16, 45], ⟨237, true, (368337/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [64, 8, 38, 91, 28, 48, 25], ⟨278, true, (203439/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [10, 85, 90, 91, 54, 20, 109], ⟨36, true, (159129/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,1, true⟩, [11, 86, 91, 92, 46, 8, 45], ⟨16, true, (27581/250000)⟩⟩]
def state59 : List Endpoint := [⟨16, true, (27581/250000)⟩, ⟨36, true, (159129/1000000)⟩, ⟨278, true, (203439/500000)⟩, ⟨237, true, (368337/1000000)⟩, ⟨78, true, (228527/1000000)⟩, ⟨67, true, (141309/1000000)⟩, ⟨169, false, (559197/1000000)⟩, ⟨269, false, (142371/200000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [6, 86, 11, 16, 50, 97, 45], ⟨378, true, (5409/50000)⟩⟩, ⟨.polynomial 29, [2, 111, 101], ⟨34, true, (345129/1000000)⟩⟩, ⟨.polynomial 30, [7, 17, 88], ⟨69, true, (370659/1000000)⟩⟩, ⟨.polynomial 31, [7, 18, 87], ⟨89, true, (457877/1000000)⟩⟩, ⟨.polynomial 32, [25, 108, 104], ⟨234, true, (400031/1000000)⟩⟩, ⟨.polynomial 0, [53, 107, 15], ⟨245, true, (237581/500000)⟩⟩, ⟨.polynomial 33, [108, 8, 71], ⟨258, true, (322431/500000)⟩⟩, ⟨.polynomial 35, [9, 47, 91], ⟨289, true, (644671/1000000)⟩⟩]
def state60 : List Endpoint := [⟨289, true, (644671/1000000)⟩, ⟨258, true, (322431/500000)⟩, ⟨245, true, (237581/500000)⟩, ⟨234, true, (400031/1000000)⟩, ⟨89, true, (457877/1000000)⟩, ⟨69, true, (370659/1000000)⟩, ⟨34, true, (345129/1000000)⟩, ⟨378, true, (5409/50000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨289, true, (644671/1000000)⟩, ⟨258, true, (322431/500000)⟩, ⟨245, true, (237581/500000)⟩, ⟨234, true, (400031/1000000)⟩, ⟨89, true, (457877/1000000)⟩, ⟨69, true, (370659/1000000)⟩, ⟨34, true, (345129/1000000)⟩, ⟨378, true, (5409/50000)⟩, ⟨16, true, (27581/250000)⟩, ⟨278, true, (203439/500000)⟩, ⟨237, true, (368337/1000000)⟩, ⟨269, false, (142371/200000)⟩, ⟨256, false, (592851/1000000)⟩, ⟨457, true, (71373/500000)⟩, ⟨179, true, (138819/1000000)⟩, ⟨267, false, (40273/100000)⟩, ⟨247, false, (450639/1000000)⟩, ⟨167, true, (12367/100000)⟩, ⟨469, true, (15341/125000)⟩, ⟨136, false, (104531/250000)⟩, ⟨134, false, (41179/62500)⟩, ⟨123, true, (390729/1000000)⟩, ⟨236, true, (214031/1000000)⟩, ⟨148, true, (193959/500000)⟩, ⟨347, true, (289897/1000000)⟩, ⟨256, true, (9461/25000)⟩, ⟨249, true, (509141/1000000)⟩, ⟨168, true, (82219/500000)⟩, ⟨139, true, (251759/1000000)⟩, ⟨146, true, (1631/12500)⟩, ⟨479, true, (31233/250000)⟩, ⟨178, true, (238581/1000000)⟩, ⟨369, true, (146647/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 15, 16, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 32, 35, 37, 38, 43, 46, 47, 49, 50, 51, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 36, [69, 32, 18], ⟨349, true, (2899/8000)⟩⟩, ⟨.polynomial 38, [64, 31, 15], ⟨149, true, (356751/1000000)⟩⟩, ⟨.polynomial 39, [63, 20, 56], ⟨489, true, (38591/125000)⟩⟩, ⟨.polynomial 40, [20, 17, 58], ⟨169, true, (355489/1000000)⟩⟩, ⟨.polynomial 41, [35, 18, 57], ⟨189, true, (294/625)⟩⟩, ⟨.polynomial 74, [26, 30, 27, 77, 54], ⟨126, true, (267781/1000000)⟩⟩, ⟨.polynomial 59, [27, 77, 16, 78, 55], ⟨127, true, (85573/500000)⟩⟩, ⟨.polynomial 67, [28, 8, 82, 79, 56], ⟨128, true, (365649/1000000)⟩⟩]
def state61 : List Endpoint := [⟨128, true, (365649/1000000)⟩, ⟨127, true, (85573/500000)⟩, ⟨126, true, (267781/1000000)⟩, ⟨189, true, (294/625)⟩, ⟨169, true, (355489/1000000)⟩, ⟨489, true, (38591/125000)⟩, ⟨149, true, (356751/1000000)⟩, ⟨349, true, (2899/8000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 43, [29, 76, 83, 78, 58], ⟨138, true, (114863/1000000)⟩⟩, ⟨.polynomial 68, [12, 37, 30, 8, 29], ⟨239, true, (91939/250000)⟩⟩, ⟨.polynomial 44, [13, 73, 84, 34, 30], ⟨247, true, (243207/1000000)⟩⟩, ⟨.polynomial 46, [13, 70, 83, 75, 49], ⟨259, true, (23473/200000)⟩⟩, ⟨.polynomial 4, [94, 10, 88, 86, 55], ⟨14, true, (126217/1000000)⟩⟩, ⟨.polynomial 47, [95, 8, 89, 5, 56], ⟨18, true, (27017/200000)⟩⟩, ⟨.polynomial 75, [83, 10, 46, 43, 33], ⟨469, true, (124831/1000000)⟩⟩, ⟨.polynomial 48, [90, 69, 15, 81, 48], ⟨389, true, (148851/1000000)⟩⟩]
def state62 : List Endpoint := [⟨389, true, (148851/1000000)⟩, ⟨469, true, (124831/1000000)⟩, ⟨18, true, (27017/200000)⟩, ⟨14, true, (126217/1000000)⟩, ⟨259, true, (23473/200000)⟩, ⟨247, true, (243207/1000000)⟩, ⟨239, true, (91939/250000)⟩, ⟨138, true, (114863/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 60, [97, 11, 92, 16, 67], ⟨129, true, (59157/500000)⟩⟩, ⟨.polynomial 77, [81, 12, 14, 76, 53], ⟨589, true, (1967/15625)⟩⟩, ⟨.polynomial 61, [74, 21, 25, 91, 84, 7, 64], ⟨367, true, (105883/1000000)⟩⟩, ⟨.polynomial 49, [85, 45, 73, 22, 3, 92, 65], ⟨369, true, (149087/1000000)⟩⟩, ⟨.polynomial 8, [83, 21, 80, 92, 43, 91, 67], ⟨178, true, (12039/50000)⟩⟩, ⟨.polynomial 50, [81, 9, 74, 23, 18, 92, 65], ⟨479, true, (12587/100000)⟩⟩, ⟨.polynomial 51, [76, 28, 26, 91, 27, 90, 62], ⟨68, true, (26009/200000)⟩⟩, ⟨.polynomial 10, [94, 21, 80, 97, 11, 86, 61], ⟨279, true, (145181/1000000)⟩⟩]
def state63 : List Endpoint := [⟨279, true, (145181/1000000)⟩, ⟨68, true, (26009/200000)⟩, ⟨479, true, (12587/100000)⟩, ⟨178, true, (12039/50000)⟩, ⟨369, true, (149087/1000000)⟩, ⟨367, true, (105883/1000000)⟩, ⟨589, true, (1967/15625)⟩, ⟨129, true, (59157/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 62, [91, 97, 96, 93, 45, 89, 73], ⟨146, true, (16463/125000)⟩⟩, ⟨.polynomial 63, [46, 3, 8, 49, 15, 88, 41], ⟨139, true, (261143/1000000)⟩⟩, ⟨.polynomial 72, [18, 83, 21, 97, 9, 60, 68], ⟨157, true, (108279/1000000)⟩⟩, ⟨.polynomial 70, [30, 44, 101, 8, 48, 89, 47], ⟨267, true, (39689/200000)⟩⟩, ⟨.polynomial 53, [31, 55, 102, 94, 49, 89, 48], ⟨268, true, (107449/500000)⟩⟩, ⟨.polynomial 14, [103, 85, 92, 0, 22, 90, 45], ⟨168, true, (83629/500000)⟩⟩, ⟨.polynomial 76, [51, 84, 24, 14, 52, 25, 72], ⟨136, true, (201801/1000000)⟩⟩, ⟨.polynomial 55, [110, 8, 92], ⟨48, true, (63209/200000)⟩⟩]
def state64 : List Endpoint := [⟨48, true, (63209/200000)⟩, ⟨136, true, (201801/1000000)⟩, ⟨168, true, (83629/500000)⟩, ⟨268, true, (107449/500000)⟩, ⟨267, true, (39689/200000)⟩, ⟨157, true, (108279/1000000)⟩, ⟨139, true, (261143/1000000)⟩, ⟨146, true, (16463/125000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 16, [21, 103, 45], ⟨245, true, (478953/1000000)⟩⟩, ⟨.polynomial 56, [106, 4, 94], ⟨248, true, (200449/500000)⟩⟩, ⟨.polynomial 17, [23, 10, 12], ⟨249, true, (257129/500000)⟩⟩, ⟨.polynomial 18, [106, 7, 93], ⟨256, true, (76889/200000)⟩⟩, ⟨.polynomial 19, [45, 12, 89], ⟨289, true, (645059/1000000)⟩⟩, ⟨.polynomial 78, [106, 6, 12], ⟨134, true, (85301/200000)⟩⟩, ⟨.polynomial 65, [107, 19, 100], ⟨347, true, (291883/1000000)⟩⟩, ⟨.polynomial 20, [108, 19, 24], ⟨349, true, (183459/500000)⟩⟩]
def state65 : List Endpoint := [⟨349, true, (183459/500000)⟩, ⟨347, true, (291883/1000000)⟩, ⟨134, true, (85301/200000)⟩, ⟨289, true, (645059/1000000)⟩, ⟨256, true, (76889/200000)⟩, ⟨249, true, (257129/500000)⟩, ⟨248, true, (200449/500000)⟩, ⟨245, true, (478953/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 66, [53, 103, 13], ⟨145, true, (13761/40000)⟩⟩, ⟨.polynomial 21, [16, 102, 11], ⟨148, true, (195981/500000)⟩⟩, ⟨.polynomial 79, [103, 27, 96], ⟨489, true, (310831/1000000)⟩⟩, ⟨.polynomial 22, [22, 57, 96], ⟨189, true, (472599/1000000)⟩⟩, ⟨.polynomial 73, [54, 96], ⟨37, true, (106143/500000)⟩⟩, ⟨.polynomial 71, [55, 60], ⟨236, true, (223331/1000000)⟩⟩, ⟨.polynomial 26, [49], ⟨123, true, (400031/1000000)⟩⟩, ⟨.polynomial 27, [6], ⟨134, false, (26239/40000)⟩⟩]
def state66 : List Endpoint := [⟨134, false, (26239/40000)⟩, ⟨123, true, (400031/1000000)⟩, ⟨236, true, (223331/1000000)⟩, ⟨37, true, (106143/500000)⟩, ⟨189, true, (472599/1000000)⟩, ⟨489, true, (310831/1000000)⟩, ⟨148, true, (195981/500000)⟩, ⟨145, true, (13761/40000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨134, false, (26239/40000)⟩, ⟨123, true, (400031/1000000)⟩, ⟨236, true, (223331/1000000)⟩, ⟨37, true, (106143/500000)⟩, ⟨189, true, (472599/1000000)⟩, ⟨489, true, (310831/1000000)⟩, ⟨148, true, (195981/500000)⟩, ⟨349, true, (183459/500000)⟩, ⟨347, true, (291883/1000000)⟩, ⟨134, true, (85301/200000)⟩, ⟨289, true, (645059/1000000)⟩, ⟨256, true, (76889/200000)⟩, ⟨249, true, (257129/500000)⟩, ⟨248, true, (200449/500000)⟩, ⟨245, true, (478953/1000000)⟩, ⟨48, true, (63209/200000)⟩, ⟨136, true, (201801/1000000)⟩, ⟨168, true, (83629/500000)⟩, ⟨268, true, (107449/500000)⟩, ⟨267, true, (39689/200000)⟩, ⟨157, true, (108279/1000000)⟩, ⟨139, true, (261143/1000000)⟩, ⟨146, true, (16463/125000)⟩, ⟨279, true, (145181/1000000)⟩, ⟨479, true, (12587/100000)⟩, ⟨178, true, (12039/50000)⟩, ⟨369, true, (149087/1000000)⟩, ⟨589, true, (1967/15625)⟩, ⟨129, true, (59157/500000)⟩, ⟨389, true, (148851/1000000)⟩, ⟨18, true, (27017/200000)⟩, ⟨14, true, (126217/1000000)⟩, ⟨259, true, (23473/200000)⟩, ⟨247, true, (243207/1000000)⟩, ⟨239, true, (91939/250000)⟩, ⟨138, true, (114863/1000000)⟩, ⟨128, true, (365649/1000000)⟩, ⟨127, true, (85573/500000)⟩, ⟨234, true, (400031/1000000)⟩, ⟨89, true, (457877/1000000)⟩, ⟨69, true, (370659/1000000)⟩, ⟨34, true, (345129/1000000)⟩, ⟨16, true, (27581/250000)⟩, ⟨278, true, (203439/500000)⟩, ⟨269, false, (142371/200000)⟩, ⟨256, false, (592851/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 51, 52, 53, 54, 56, 57, 59, 60, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 27, [9], ⟨145, false, (114699/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [63, 82, 85, 3, 2, 1], ⟨136, false, (207369/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,9, false⟩, [60, 75, 20, 86, 34, 78, 29], ⟨569, true, (101067/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,7, true⟩, [61, 76, 21, 87, 40, 78, 28], ⟨167, true, (24967/200000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [49, 74, 23, 86, 96, 92, 44], ⟨79, true, (34139/250000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [61, 52, 48, 87, 64, 18], ⟨247, false, (449937/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,6, true⟩, [62, 53, 49, 88, 51, 24], ⟨267, false, (400943/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 4,8, false⟩, [63, 54, 50, 89, 65, 57], ⟨478, false, (50513/100000)⟩⟩]
def state67 : List Endpoint := [⟨478, false, (50513/100000)⟩, ⟨267, false, (400943/1000000)⟩, ⟨247, false, (449937/1000000)⟩, ⟨79, true, (34139/250000)⟩, ⟨167, true, (24967/200000)⟩, ⟨569, true, (101067/1000000)⟩, ⟨136, false, (207369/500000)⟩, ⟨145, false, (114699/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [64, 55, 51, 90, 36, 79, 12], ⟨179, true, (139433/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [53, 76, 32, 28, 23, 86, 85], ⟨457, true, (71711/500000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [64, 75, 33, 53, 103, 40, 97], ⟨17, true, (9997/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [11, 33, 27, 92, 72, 70, 94], ⟨256, false, (591241/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,9, false⟩, [12, 34, 28, 93, 72, 69, 40], ⟨269, false, (35533/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [13, 35, 29, 94, 64, 62], ⟨169, false, (278489/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [63, 5, 38, 89, 104, 56, 54], ⟨67, true, (141651/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [64, 6, 39, 90, 30, 45, 54], ⟨78, true, (231077/1000000)⟩⟩]
def state68 : List Endpoint := [⟨78, true, (231077/1000000)⟩, ⟨67, true, (141651/1000000)⟩, ⟨169, false, (278489/500000)⟩, ⟨269, false, (35533/50000)⟩, ⟨256, false, (591241/1000000)⟩, ⟨17, true, (9997/100000)⟩, ⟨457, true, (71711/500000)⟩, ⟨179, true, (139433/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [65, 7, 40, 91, 54, 17, 50], ⟨237, true, (47829/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [66, 8, 41, 92, 30, 53, 27], ⟨278, true, (419333/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [10, 86, 91, 92, 59, 21, 109], ⟨36, true, (161381/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,1, true⟩, [11, 87, 92, 93, 50, 8, 49], ⟨16, true, (111267/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [6, 87, 11, 16, 55, 98, 49], ⟨378, true, (6823/62500)⟩⟩, ⟨.polynomial 29, [2, 111, 102], ⟨34, true, (347381/1000000)⟩⟩, ⟨.polynomial 30, [7, 17, 89], ⟨69, true, (371207/1000000)⟩⟩, ⟨.polynomial 31, [7, 18, 88], ⟨89, true, (460633/1000000)⟩⟩]
def state69 : List Endpoint := [⟨89, true, (460633/1000000)⟩, ⟨69, true, (371207/1000000)⟩, ⟨34, true, (347381/1000000)⟩, ⟨378, true, (6823/62500)⟩, ⟨16, true, (111267/1000000)⟩, ⟨36, true, (161381/1000000)⟩, ⟨278, true, (419333/1000000)⟩, ⟨237, true, (47829/125000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨89, true, (460633/1000000)⟩, ⟨69, true, (371207/1000000)⟩, ⟨34, true, (347381/1000000)⟩, ⟨378, true, (6823/62500)⟩, ⟨16, true, (111267/1000000)⟩, ⟨278, true, (419333/1000000)⟩, ⟨237, true, (47829/125000)⟩, ⟨269, false, (35533/50000)⟩, ⟨256, false, (591241/1000000)⟩, ⟨457, true, (71711/500000)⟩, ⟨179, true, (139433/1000000)⟩, ⟨267, false, (400943/1000000)⟩, ⟨247, false, (449937/1000000)⟩, ⟨167, true, (24967/200000)⟩, ⟨569, true, (101067/1000000)⟩, ⟨136, false, (207369/500000)⟩, ⟨145, false, (114699/200000)⟩, ⟨134, false, (26239/40000)⟩, ⟨123, true, (400031/1000000)⟩, ⟨236, true, (223331/1000000)⟩, ⟨489, true, (310831/1000000)⟩, ⟨148, true, (195981/500000)⟩, ⟨349, true, (183459/500000)⟩, ⟨347, true, (291883/1000000)⟩, ⟨256, true, (76889/200000)⟩, ⟨249, true, (257129/500000)⟩, ⟨168, true, (83629/500000)⟩, ⟨157, true, (108279/1000000)⟩, ⟨139, true, (261143/1000000)⟩, ⟨146, true, (16463/125000)⟩, ⟨279, true, (145181/1000000)⟩, ⟨479, true, (12587/100000)⟩, ⟨178, true, (12039/50000)⟩, ⟨369, true, (149087/1000000)⟩, ⟨247, true, (243207/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 6, 7, 11, 12, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 35, 36, 41, 44, 45, 46, 47, 48, 49, 50, 57, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 32, [19, 69, 66], ⟨234, true, (409331/1000000)⟩⟩, ⟨.polynomial 0, [35, 68, 10], ⟨245, true, (479629/1000000)⟩⟩, ⟨.polynomial 33, [69, 7, 38], ⟨258, true, (657317/1000000)⟩⟩, ⟨.polynomial 35, [8, 33, 54], ⟨289, true, (328757/500000)⟩⟩, ⟨.polynomial 37, [13, 64, 31], ⟨145, true, (344701/1000000)⟩⟩, ⟨.polynomial 38, [65, 36, 15], ⟨149, true, (358303/1000000)⟩⟩, ⟨.polynomial 40, [19, 16, 59], ⟨169, true, (89317/250000)⟩⟩, ⟨.polynomial 41, [39, 17, 58], ⟨189, true, (473213/1000000)⟩⟩]
def state70 : List Endpoint := [⟨189, true, (473213/1000000)⟩, ⟨169, true, (89317/250000)⟩, ⟨149, true, (358303/1000000)⟩, ⟨145, true, (344701/1000000)⟩, ⟨289, true, (328757/500000)⟩, ⟨258, true, (657317/1000000)⟩, ⟨245, true, (479629/1000000)⟩, ⟨234, true, (409331/1000000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 74, [26, 32, 27, 76, 55], ⟨126, true, (278749/1000000)⟩⟩, ⟨.polynomial 59, [27, 76, 15, 77, 56], ⟨127, true, (22133/125000)⟩⟩, ⟨.polynomial 67, [28, 7, 81, 78, 57], ⟨128, true, (47529/125000)⟩⟩, ⟨.polynomial 68, [10, 39, 29, 33, 28], ⟨239, true, (38671/100000)⟩⟩, ⟨.polynomial 44, [11, 72, 82, 35, 29], ⟨247, true, (246881/1000000)⟩⟩, ⟨.polynomial 46, [11, 69, 81, 74, 29], ⟨259, true, (29629/250000)⟩⟩, ⟨.polynomial 47, [92, 6, 86, 3, 57], ⟨18, true, (27579/200000)⟩⟩, ⟨.polynomial 75, [81, 8, 48, 44, 30], ⟨469, true, (127457/1000000)⟩⟩]
def state71 : List Endpoint := [⟨469, true, (127457/1000000)⟩, ⟨18, true, (27579/200000)⟩, ⟨259, true, (29629/250000)⟩, ⟨247, true, (246881/1000000)⟩, ⟨239, true, (38671/100000)⟩, ⟨128, true, (47529/125000)⟩, ⟨127, true, (22133/125000)⟩, ⟨126, true, (278749/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 48, [87, 68, 12, 79, 51], ⟨389, true, (75721/500000)⟩⟩, ⟨.polynomial 60, [94, 9, 89, 13, 66], ⟨129, true, (4799/40000)⟩⟩, ⟨.polynomial 77, [79, 10, 38, 74, 56], ⟨589, true, (63341/500000)⟩⟩, ⟨.polynomial 61, [73, 18, 22, 88, 82, 6, 64], ⟨367, true, (2157/20000)⟩⟩, ⟨.polynomial 49, [83, 45, 72, 19, 3, 89, 65], ⟨369, true, (37871/250000)⟩⟩, ⟨.polynomial 8, [81, 18, 78, 89, 42, 88, 67], ⟨178, true, (60751/250000)⟩⟩, ⟨.polynomial 50, [79, 8, 73, 20, 42, 89, 66], ⟨479, true, (6349/50000)⟩⟩, ⟨.polynomial 51, [75, 25, 23, 89, 24, 88, 63], ⟨68, true, (6533/50000)⟩⟩]
def state72 : List Endpoint := [⟨68, true, (6533/50000)⟩, ⟨479, true, (6349/50000)⟩, ⟨178, true, (60751/250000)⟩, ⟨369, true, (37871/250000)⟩, ⟨367, true, (2157/20000)⟩, ⟨589, true, (63341/500000)⟩, ⟨129, true, (4799/40000)⟩, ⟨389, true, (75721/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 10, [91, 18, 79, 94, 10, 84, 40], ⟨279, true, (146147/1000000)⟩⟩, ⟨.polynomial 80, [78, 20, 80, 54, 39, 85, 63], ⟨567, true, (18661/200000)⟩⟩, ⟨.polynomial 62, [90, 95, 94, 92, 44, 88, 73], ⟨146, true, (132853/1000000)⟩⟩, ⟨.polynomial 63, [45, 4, 9, 50, 15, 87, 39], ⟨139, true, (270657/1000000)⟩⟩, ⟨.polynomial 72, [17, 83, 20, 95, 10, 64, 70], ⟨157, true, (110399/1000000)⟩⟩, ⟨.polynomial 70, [28, 42, 99, 9, 47, 88, 46], ⟨267, true, (20439/100000)⟩⟩, ⟨.polynomial 53, [29, 56, 100, 93, 48, 88, 47], ⟨268, true, (110627/500000)⟩⟩, ⟨.polynomial 14, [101, 85, 91, 0, 21, 89, 43], ⟨168, true, (34011/200000)⟩⟩]
def state73 : List Endpoint := [⟨168, true, (34011/200000)⟩, ⟨268, true, (110627/500000)⟩, ⟨267, true, (20439/100000)⟩, ⟨157, true, (110399/1000000)⟩, ⟨139, true, (270657/1000000)⟩, ⟨146, true, (132853/1000000)⟩, ⟨567, true, (18661/200000)⟩, ⟨279, true, (146147/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 76, [50, 84, 23, 15, 51, 24, 74], ⟨136, true, (105591/500000)⟩⟩, ⟨.polynomial 55, [108, 9, 91], ⟨48, true, (15833/50000)⟩⟩, ⟨.polynomial 16, [21, 101, 43], ⟨245, true, (483303/1000000)⟩⟩, ⟨.polynomial 56, [104, 4, 93], ⟨248, true, (203627/500000)⟩⟩, ⟨.polynomial 19, [41, 11, 87], ⟨289, true, (8231/12500)⟩⟩, ⟨.polynomial 78, [103, 4, 10], ⟨134, true, (87407/200000)⟩⟩, ⟨.polynomial 65, [104, 18, 97], ⟨347, true, (5877/20000)⟩⟩, ⟨.polynomial 20, [105, 18, 23], ⟨349, true, (371941/1000000)⟩⟩]
def state74 : List Endpoint := [⟨349, true, (371941/1000000)⟩, ⟨347, true, (5877/20000)⟩, ⟨134, true, (87407/200000)⟩, ⟨289, true, (8231/12500)⟩, ⟨248, true, (203627/500000)⟩, ⟨245, true, (483303/1000000)⟩, ⟨48, true, (15833/50000)⟩, ⟨136, true, (105591/500000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨349, true, (371941/1000000)⟩, ⟨347, true, (5877/20000)⟩, ⟨134, true, (87407/200000)⟩, ⟨289, true, (8231/12500)⟩, ⟨248, true, (203627/500000)⟩, ⟨245, true, (483303/1000000)⟩, ⟨48, true, (15833/50000)⟩, ⟨168, true, (34011/200000)⟩, ⟨268, true, (110627/500000)⟩, ⟨267, true, (20439/100000)⟩, ⟨157, true, (110399/1000000)⟩, ⟨139, true, (270657/1000000)⟩, ⟨146, true, (132853/1000000)⟩, ⟨567, true, (18661/200000)⟩, ⟨279, true, (146147/1000000)⟩, ⟨479, true, (6349/50000)⟩, ⟨178, true, (60751/250000)⟩, ⟨369, true, (37871/250000)⟩, ⟨589, true, (63341/500000)⟩, ⟨129, true, (4799/40000)⟩, ⟨469, true, (127457/1000000)⟩, ⟨18, true, (27579/200000)⟩, ⟨259, true, (29629/250000)⟩, ⟨247, true, (246881/1000000)⟩, ⟨239, true, (38671/100000)⟩, ⟨128, true, (47529/125000)⟩, ⟨127, true, (22133/125000)⟩, ⟨234, true, (409331/1000000)⟩, ⟨89, true, (460633/1000000)⟩, ⟨69, true, (371207/1000000)⟩, ⟨34, true, (347381/1000000)⟩, ⟨16, true, (111267/1000000)⟩, ⟨278, true, (419333/1000000)⟩, ⟨237, true, (47829/125000)⟩, ⟨269, false, (35533/50000)⟩, ⟨256, false, (591241/1000000)⟩, ⟨457, true, (71711/500000)⟩, ⟨179, true, (139433/1000000)⟩, ⟨267, false, (400943/1000000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨345, false, (31657/55000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨23, false, (5983173/13805000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 22, 24, 25, 26, 27, 28, 29, 30, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 66, [36, 62, 10], ⟨145, true, (346821/1000000)⟩⟩, ⟨.polynomial 21, [13, 61, 8], ⟨148, true, (98977/250000)⟩⟩, ⟨.polynomial 79, [62, 22, 56], ⟨489, true, (313457/1000000)⟩⟩, ⟨.polynomial 22, [19, 40, 56], ⟨189, true, (475437/1000000)⟩⟩, ⟨.polynomial 73, [37, 56], ⟨37, true, (8821/40000)⟩⟩, ⟨.polynomial 71, [38, 43], ⟨236, true, (232667/1000000)⟩⟩, ⟨.polynomial 26, [33], ⟨123, true, (409331/1000000)⟩⟩, ⟨.polynomial 27, [6], ⟨134, false, (653179/1000000)⟩⟩]
def state75 : List Endpoint := [⟨134, false, (653179/1000000)⟩, ⟨123, true, (409331/1000000)⟩, ⟨236, true, (232667/1000000)⟩, ⟨37, true, (8821/40000)⟩, ⟨189, true, (475437/1000000)⟩, ⟨489, true, (313457/1000000)⟩, ⟨148, true, (98977/250000)⟩, ⟨145, true, (346821/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 27, [10], ⟨145, false, (112593/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [59, 77, 80, 3, 2, 1], ⟨136, false, (411419/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,9, false⟩, [57, 70, 18, 81, 32, 73, 28], ⟨569, true, (101341/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,7, true⟩, [58, 71, 19, 82, 37, 73, 27], ⟨167, true, (62991/500000)⟩⟩, ⟨.barycentric ⟨(2,6,5), 7, 0,9, true⟩, [47, 25, 21, 81, 91, 87, 41], ⟨79, true, (3419/25000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,4, true⟩, [59, 52, 45, 82, 61, 17], ⟨247, false, (449233/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 2,6, true⟩, [60, 53, 46, 83, 49, 22], ⟨267, false, (79817/200000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 4,8, false⟩, [61, 54, 47, 84, 62, 57], ⟨478, false, (125657/250000)⟩⟩]
def state76 : List Endpoint := [⟨478, false, (125657/250000)⟩, ⟨267, false, (79817/200000)⟩, ⟨247, false, (449233/1000000)⟩, ⟨79, true, (3419/25000)⟩, ⟨167, true, (62991/500000)⟩, ⟨569, true, (101341/1000000)⟩, ⟨136, false, (411419/1000000)⟩, ⟨145, false, (112593/200000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [62, 55, 48, 85, 35, 74, 12], ⟨179, true, (70017/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [51, 72, 31, 26, 22, 81, 80], ⟨457, true, (36019/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [9, 28, 80, 0, 61, 10], ⟨347, false, (51227/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [60, 2, 34, 81, 96, 50, 48], ⟨67, true, (141981/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 3, 35, 82, 26, 41, 48], ⟨78, true, (233533/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [62, 4, 36, 83, 48, 14, 45], ⟨237, true, (397203/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,8, false⟩, [63, 5, 37, 84, 26, 47, 25], ⟨278, true, (107941/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [7, 79, 83, 84, 53, 18, 101], ⟨36, true, (163663/1000000)⟩⟩]
def state77 : List Endpoint := [⟨36, true, (163663/1000000)⟩, ⟨278, true, (107941/250000)⟩, ⟨237, true, (397203/1000000)⟩, ⟨78, true, (233533/1000000)⟩, ⟨67, true, (141981/1000000)⟩, ⟨347, false, (51227/100000)⟩, ⟨457, true, (36019/250000)⟩, ⟨179, true, (70017/500000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨36, true, (163663/1000000)⟩, ⟨278, true, (107941/250000)⟩, ⟨237, true, (397203/1000000)⟩, ⟨78, true, (233533/1000000)⟩, ⟨67, true, (141981/1000000)⟩, ⟨347, false, (51227/100000)⟩, ⟨457, true, (36019/250000)⟩, ⟨179, true, (70017/500000)⟩, ⟨267, false, (79817/200000)⟩, ⟨247, false, (449233/1000000)⟩, ⟨79, true, (3419/25000)⟩, ⟨167, true, (62991/500000)⟩, ⟨569, true, (101341/1000000)⟩, ⟨136, false, (411419/1000000)⟩, ⟨145, false, (112593/200000)⟩, ⟨134, false, (653179/1000000)⟩, ⟨123, true, (409331/1000000)⟩, ⟨236, true, (232667/1000000)⟩, ⟨489, true, (313457/1000000)⟩, ⟨148, true, (98977/250000)⟩, ⟨349, true, (371941/1000000)⟩, ⟨347, true, (5877/20000)⟩, ⟨168, true, (34011/200000)⟩, ⟨157, true, (110399/1000000)⟩, ⟨139, true, (270657/1000000)⟩, ⟨146, true, (132853/1000000)⟩, ⟨279, true, (146147/1000000)⟩, ⟨479, true, (6349/50000)⟩, ⟨178, true, (60751/250000)⟩, ⟨369, true, (37871/250000)⟩, ⟨247, true, (246881/1000000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨289, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (190743992899/759275000000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 31, 34, 35, 36, 38, 39, 40, 41, 47, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 103, 104, 105] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 29, [0, 66, 58], ⟨34, true, (349663/1000000)⟩⟩, ⟨.polynomial 31, [4, 11, 44], ⟨89, true, (463293/1000000)⟩⟩, ⟨.polynomial 32, [19, 63, 60], ⟨234, true, (418667/1000000)⟩⟩, ⟨.polynomial 0, [33, 62, 9], ⟨245, true, (483957/1000000)⟩⟩, ⟨.polynomial 33, [63, 5, 35], ⟨258, true, (167437/250000)⟩⟩, ⟨.polynomial 33, [42, 64, 6], ⟨578, false, (157283/500000)⟩⟩, ⟨.polynomial 35, [7, 32, 49], ⟨289, true, (670911/1000000)⟩⟩, ⟨.polynomial 37, [13, 59, 30], ⟨145, true, (13899/40000)⟩⟩]
def state78 : List Endpoint := [⟨145, true, (13899/40000)⟩, ⟨289, true, (670911/1000000)⟩, ⟨578, false, (157283/500000)⟩, ⟨258, true, (167437/250000)⟩, ⟨245, true, (483957/1000000)⟩, ⟨234, true, (418667/1000000)⟩, ⟨89, true, (463293/1000000)⟩, ⟨34, true, (349663/1000000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 38, [60, 35, 15], ⟨149, true, (180007/500000)⟩⟩, ⟨.polynomial 40, [20, 16, 54], ⟨169, true, (44877/125000)⟩⟩, ⟨.polynomial 41, [38, 17, 53], ⟨189, true, (238019/500000)⟩⟩, ⟨.polynomial 59, [27, 70, 13, 71, 51], ⟨127, true, (91537/500000)⟩⟩, ⟨.polynomial 67, [28, 7, 75, 72, 52], ⟨128, true, (98777/250000)⟩⟩, ⟨.polynomial 68, [10, 37, 29, 33, 28], ⟨239, true, (50821/125000)⟩⟩, ⟨.polynomial 44, [11, 66, 76, 35, 29], ⟨247, true, (50109/200000)⟩⟩, ⟨.polynomial 46, [11, 63, 75, 68, 29], ⟨259, true, (15181/125000)⟩⟩]
def state79 : List Endpoint := [⟨259, true, (15181/125000)⟩, ⟨247, true, (50109/200000)⟩, ⟨239, true, (50821/125000)⟩, ⟨128, true, (98777/250000)⟩, ⟨127, true, (91537/500000)⟩, ⟨189, true, (238019/500000)⟩, ⟨169, true, (44877/125000)⟩, ⟨149, true, (180007/500000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 47, [84, 5, 80, 3, 52], ⟨18, true, (28151/200000)⟩⟩, ⟨.polynomial 81, [0, 8, 81, 36, 49], ⟨14, true, (126801/1000000)⟩⟩, ⟨.polynomial 75, [76, 8, 47, 43, 31], ⟨469, true, (13007/100000)⟩⟩, ⟨.polynomial 82, [78, 62, 20, 66, 13], ⟨279, true, (19393/125000)⟩⟩, ⟨.polynomial 60, [87, 9, 84, 13, 62], ⟨129, true, (3803/31250)⟩⟩, ⟨.polynomial 77, [74, 10, 39, 69, 54], ⟨589, true, (127563/1000000)⟩⟩, ⟨.polynomial 8, [74, 17, 71, 82, 41, 81, 61], ⟨178, true, (245211/1000000)⟩⟩, ⟨.polynomial 50, [72, 7, 66, 19, 41, 82, 60], ⟨479, true, (5149/40000)⟩⟩]
def state80 : List Endpoint := [⟨479, true, (5149/40000)⟩, ⟨178, true, (245211/1000000)⟩, ⟨589, true, (127563/1000000)⟩, ⟨129, true, (3803/31250)⟩, ⟨279, true, (19393/125000)⟩, ⟨469, true, (13007/100000)⟩, ⟨14, true, (126801/1000000)⟩, ⟨18, true, (28151/200000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 83, [28, 81, 70, 23, 27, 82, 29], ⟨68, true, (32913/250000)⟩⟩, ⟨.polynomial 80, [70, 17, 72, 50, 37, 77, 58], ⟨567, true, (93983/1000000)⟩⟩, ⟨.polynomial 62, [82, 87, 86, 84, 42, 80, 66], ⟨146, true, (67001/500000)⟩⟩, ⟨.polynomial 72, [14, 74, 16, 86, 6, 58, 62], ⟨157, true, (56281/500000)⟩⟩, ⟨.polynomial 53, [25, 50, 90, 83, 44, 78, 43], ⟨268, true, (227709/1000000)⟩⟩, ⟨.polynomial 14, [91, 75, 81, 0, 17, 79, 38], ⟨168, true, (86451/500000)⟩⟩, ⟨.polynomial 55, [96, 5, 80], ⟨48, true, (79413/250000)⟩⟩, ⟨.polynomial 16, [16, 90, 37], ⟨245, true, (487621/1000000)⟩⟩]
def state81 : List Endpoint := [⟨245, true, (487621/1000000)⟩, ⟨48, true, (79413/250000)⟩, ⟨168, true, (86451/500000)⟩, ⟨268, true, (227709/1000000)⟩, ⟨157, true, (56281/500000)⟩, ⟨146, true, (67001/500000)⟩, ⟨567, true, (93983/1000000)⟩, ⟨68, true, (32913/250000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def kept82 : List Endpoint := [⟨245, true, (487621/1000000)⟩, ⟨48, true, (79413/250000)⟩, ⟨168, true, (86451/500000)⟩, ⟨268, true, (227709/1000000)⟩, ⟨157, true, (56281/500000)⟩, ⟨146, true, (67001/500000)⟩, ⟨567, true, (93983/1000000)⟩, ⟨479, true, (5149/40000)⟩, ⟨178, true, (245211/1000000)⟩, ⟨589, true, (127563/1000000)⟩, ⟨129, true, (3803/31250)⟩, ⟨279, true, (19393/125000)⟩, ⟨469, true, (13007/100000)⟩, ⟨14, true, (126801/1000000)⟩, ⟨18, true, (28151/200000)⟩, ⟨259, true, (15181/125000)⟩, ⟨239, true, (50821/125000)⟩, ⟨127, true, (91537/500000)⟩, ⟨169, true, (44877/125000)⟩, ⟨258, true, (167437/250000)⟩, ⟨234, true, (418667/1000000)⟩, ⟨89, true, (463293/1000000)⟩, ⟨278, true, (107941/250000)⟩, ⟨237, true, (397203/1000000)⟩, ⟨457, true, (36019/250000)⟩, ⟨179, true, (70017/500000)⟩, ⟨267, false, (79817/200000)⟩, ⟨167, true, (62991/500000)⟩, ⟨578, true, (18123/125000)⟩, ⟨149, false, (31657/55000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨289, false, (220/251)⟩, ⟨258, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked82 : references state81 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 27, 29, 30, 33, 34, 38, 39, 40, 43, 63, 65, 66, 67, 69, 70, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 93, 95, 96, 97, 100, 101] = some kept82 := by decide +kernel

def steps82 : List Step := [⟨.polynomial 56, [49, 3, 41], ⟨248, true, (413709/1000000)⟩⟩, ⟨.polynomial 19, [23, 12, 36], ⟨289, true, (169977/250000)⟩⟩, ⟨.polynomial 66, [26, 45, 6], ⟨145, true, (174819/500000)⟩⟩, ⟨.polynomial 21, [8, 44, 5], ⟨148, true, (12497/31250)⟩⟩, ⟨.polynomial 84, [47, 11, 29], ⟨149, true, (361759/1000000)⟩⟩, ⟨.polynomial 79, [46, 17, 41], ⟨489, true, (31607/100000)⟩⟩, ⟨.polynomial 85, [10, 12, 33], ⟨156, true, (332527/1000000)⟩⟩, ⟨.polynomial 22, [15, 32, 42], ⟨189, true, (95649/200000)⟩⟩]
def state82 : List Endpoint := [⟨189, true, (95649/200000)⟩, ⟨156, true, (332527/1000000)⟩, ⟨489, true, (31607/100000)⟩, ⟨149, true, (361759/1000000)⟩, ⟨148, true, (12497/31250)⟩, ⟨145, true, (174819/500000)⟩, ⟨289, true, (169977/250000)⟩, ⟨248, true, (413709/1000000)⟩] ++ kept82
theorem checked82 : replayWithCorners facts clauses kept82 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 71, [31, 34], ⟨236, true, (242249/1000000)⟩⟩, ⟨.polynomial 26, [29], ⟨123, true, (418667/1000000)⟩⟩, ⟨.polynomial 27, [7], ⟨134, false, (325181/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [45, 58, 60, 2, 1, 0], ⟨136, false, (408081/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,9, false⟩, [45, 53, 15, 61, 27, 56, 21], ⟨569, true, (50939/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 1,7, true⟩, [46, 54, 16, 62, 30, 56, 21], ⟨167, true, (6357/50000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 4,8, false⟩, [46, 42, 36, 62, 47, 44], ⟨478, false, (500131/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,5), 7, 1,9, true⟩, [47, 43, 37, 63, 25, 54, 7], ⟨179, true, (140643/1000000)⟩⟩]
def state83 : List Endpoint := [⟨179, true, (140643/1000000)⟩, ⟨478, false, (500131/1000000)⟩, ⟨167, true, (6357/50000)⟩, ⟨569, true, (50939/500000)⟩, ⟨136, false, (408081/1000000)⟩, ⟨134, false, (325181/500000)⟩, ⟨123, true, (418667/1000000)⟩, ⟨236, true, (242249/1000000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.barycentric ⟨(2,8,9), 7, 0,1, true⟩, [47, 51, 27, 38, 69, 30, 67], ⟨17, true, (25363/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,3, false⟩, [46, 1, 24, 60, 37, 7, 33], ⟨237, true, (41223/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,1, true⟩, [3, 55, 59, 60, 31, 1, 32], ⟨16, true, (56737/500000)⟩⟩]
def state84 : List Endpoint := [⟨16, true, (56737/500000)⟩, ⟨237, true, (41223/100000)⟩, ⟨17, true, (25363/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-79413/250000),[])]
def factor1 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-463293/1000000),[])]
def factor2 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-418667/1000000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-418667/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-413709/1000000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1]), ((-167437/250000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11]), ((-169977/250000),[])]
def factor7 : Polynomial := [((512379/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((325181/500000),[])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-31607/100000),[])]
def factor10 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-12497/31250),[])]
def factor11 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-95649/200000),[])]
def factor12 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), ((325181/500000),[])]
def factor13 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-361759/1000000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-242249/1000000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-50939/500000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-44877/125000),[])]
def factor17 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-56737/500000),[])]
def factor18 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((408081/1000000),[])]
def factor19 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-332527/1000000),[])]
def factor20 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-41223/100000),[])]
def factor21 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor22 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-140643/1000000),[])]
def factor24 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-25363/250000),[])]
def factor25 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-245211/1000000),[])]
def factor27 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor29 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor31 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-227709/1000000),[])]
def factor32 : Polynomial := [(1,[5]),(-1,[3])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation39
def factor39 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation40
def rel : Relation := Relation.quad (4,5,7,8) [6] false
end CoordinateRelation40
def factor40 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[8]), ((551/1000),[]), (1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (4,5,9,8) [6] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (4,9,7,8) [6] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10]), (-1,[8, 13]), (1,[13]), (1,[9, 12]), (-1,[3, 12]), ((-449/1000),[])]
def factor43 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor47 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor48 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor49 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor50 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor51 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-56281/500000),[])]
def factor52 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor53 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-6357/50000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (79413/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((79413/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (463293/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((463293/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (418667/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((418667/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (418667/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((418667/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (413709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((413709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨258, true, (167437/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,8) false hs (by decide) (by decide +kernel)
    change (((167437/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨289, true, (169977/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,8,9) true hs (by decide) (by decide +kernel)
    change (((169977/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (487621/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((487621/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨134, false, (325181/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((325181/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (31607/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((31607/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (12497/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((12497/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (95649/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((95649/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, true, (174819/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change (((174819/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,1)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (361759/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((361759/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (242249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((242249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (50939/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((50939/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (44877/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((44877/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (56737/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((56737/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, false, (408081/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,1,6)) ≤ (((408081/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (332527/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((332527/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (41223/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((41223/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨179, true, (140643/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((140643/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (25363/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((25363/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (245211/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((245211/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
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
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (227709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((227709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation38.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation38.rel.index facts true).getD [] = (CoordinateRelation38.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.rel.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation39.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation39.rel.index facts true).getD [] = (CoordinateRelation39.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.rel.terms) hs (by decide +kernel) hr
    unfold factor39
    norm_num [CoordinateRelation39.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,7,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation40.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation40.rel.index facts true).getD [] = (CoordinateRelation40.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.rel.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation41.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation41.rel.index facts true).getD [] = (CoordinateRelation41.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.rel.terms) hs (by decide +kernel) hr
    unfold factor41
    norm_num [CoordinateRelation41.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,7,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation42.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation42.rel.index facts true).getD [] = (CoordinateRelation42.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.rel.terms) hs (by decide +kernel) hr
    unfold factor42
    norm_num [CoordinateRelation42.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (56281/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((56281/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (6357/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((6357/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((2164/15625),(75241/200000)), ((84359/500000),(10413/50000)), ((398103/500000),(823793/1000000)), ((637099/1000000),(328087/500000)), ((59551/100000),(667211/1000000)), ((313829/500000),(159753/250000)), ((77107/100000),(814829/1000000)), ((454243/1000000),(123601/250000)), ((41421/100000),(466763/1000000)), ((90571/125000),(366469/500000)), ((489089/500000),1), ((4357/31250),(2649/15625)), ((21691/100000),(396061/1000000)), ((123933/125000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(199417/500000)), ((300583/500000),(220/251)), ((59551/100000),(220/251)), ((23343/55000),(220/251)), ((556007/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((89877/125000),1), ((31/251),(558843/1000000)), ((31/251),(31657/55000)), ((293399/500000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(558843/1000000)⟩, ⟨1,13,true,(293399/500000)⟩, ⟨2,1,false,(199417/500000)⟩, ⟨2,2,true,(300583/500000)⟩, ⟨2,3,true,(556007/1000000)⟩, ⟨3,5,true,(556007/1000000)⟩, ⟨4,3,true,(59551/100000)⟩, ⟨4,10,true,(89877/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(39623/125000)), ((300583/500000),(220/251)), ((59551/100000),(712961/1000000)), ((23343/55000),(155303/200000)), ((556007/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((415209/500000),1), ((31/251),(34079/100000)), ((31/251),(136593/250000)), ((775713/1000000),1)]
def cutGroup1 : List Cut := [⟨4,11,false,(40449/100000)⟩, ⟨5,1,false,(39623/125000)⟩, ⟨5,10,true,(415209/500000)⟩, ⟨6,13,true,(775713/1000000)⟩, ⟨7,4,false,(155303/200000)⟩, ⟨8,3,false,(712961/1000000)⟩, ⟨9,12,false,(136593/250000)⟩, ⟨10,11,false,(34079/100000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(39623/125000)), ((300583/500000),(220/251)), ((59551/100000),(712961/1000000)), ((23343/55000),(155303/200000)), ((556007/1000000),(689709/1000000)), ((254527/500000),(220/251)), ((80429/250000),(400027/500000)), ((31/251),(220/251)), ((31/251),(220/251)), ((415209/500000),1), ((31/251),(34079/100000)), ((31/251),(136593/250000)), ((230661/250000),1)]
def cutGroup2 : List Cut := [⟨11,13,true,(159589/200000)⟩, ⟨12,5,false,(16819/20000)⟩, ⟨13,5,false,(689709/1000000)⟩, ⟨13,13,true,(230661/250000)⟩, ⟨14,7,true,(80429/250000)⟩, ⟨15,7,false,(855831/1000000)⟩, ⟨16,6,true,(254527/500000)⟩, ⟨16,7,false,(400027/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(6411/12500)), ((31/251),(39623/125000)), ((300583/500000),(220/251)), ((59551/100000),(712961/1000000)), ((23343/55000),(155303/200000)), ((556007/1000000),(689709/1000000)), ((254527/500000),(220/251)), ((80429/250000),(344719/500000)), ((10139/50000),(573729/1000000)), ((273729/500000),(857583/1000000)), ((415209/500000),1), ((31/251),(34079/100000)), ((31/251),(136593/250000)), ((230661/250000),1)]
def cutGroup3 : List Cut := [⟨17,0,false,(280123/500000)⟩, ⟨18,7,false,(156899/200000)⟩, ⟨19,7,false,(344719/500000)⟩, ⟨20,9,true,(273729/500000)⟩, ⟨21,8,false,(573729/1000000)⟩, ⟨22,9,false,(857583/1000000)⟩, ⟨23,8,true,(10139/50000)⟩, ⟨24,0,false,(6411/12500)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(6411/12500)), ((31/251),(39623/125000)), ((300583/500000),(220/251)), ((59551/100000),(712961/1000000)), ((23343/55000),(667211/1000000)), ((556007/1000000),(689709/1000000)), ((40591/62500),(220/251)), ((80429/250000),(253197/500000)), ((41421/100000),(573729/1000000)), ((657017/1000000),(857583/1000000)), ((415209/500000),1), ((31/251),(34079/100000)), ((31/251),(136593/250000)), ((230661/250000),1)]
def cutGroup4 : List Cut := [⟨25,7,false,(85671/125000)⟩, ⟨26,9,true,(552481/1000000)⟩, ⟨27,9,true,(657017/1000000)⟩, ⟨28,8,true,(316501/1000000)⟩, ⟨29,6,true,(40591/62500)⟩, ⟨29,7,false,(253197/500000)⟩, ⟨30,4,false,(667211/1000000)⟩, ⟨30,8,true,(41421/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(396319/1000000)), ((31/251),(39623/125000)), ((300583/500000),(208937/250000)), ((59551/100000),(689709/1000000)), ((23343/55000),(667211/1000000)), ((59551/100000),(689709/1000000)), ((40591/62500),(220/251)), ((166953/500000),(253197/500000)), ((41421/100000),(573729/1000000)), ((657017/1000000),(857583/1000000)), ((415209/500000),1), ((31/251),(34079/100000)), ((41063/250000),(109323/250000)), ((230661/250000),1)]
def cutGroup5 : List Cut := [⟨31,7,true,(166953/500000)⟩, ⟨32,3,false,(689709/1000000)⟩, ⟨32,5,true,(59551/100000)⟩, ⟨33,2,false,(208937/250000)⟩, ⟨34,12,false,(109323/250000)⟩, ⟨35,0,false,(477037/1000000)⟩, ⟨35,12,true,(41063/250000)⟩, ⟨36,0,false,(396319/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(396319/1000000)), ((41063/250000),(148323/500000)), ((300583/500000),(208937/250000)), ((59551/100000),(667211/1000000)), ((59551/100000),(667211/1000000)), ((59551/100000),(689709/1000000)), ((40591/62500),(220/251)), ((166953/500000),(253197/500000)), ((41421/100000),(492437/1000000)), ((657017/1000000),(857583/1000000)), ((433803/500000),1), ((31/251),(240553/1000000)), ((41063/250000),(109323/250000)), ((230661/250000),1)]
def cutGroup6 : List Cut := [⟨36,1,true,(41063/250000)⟩, ⟨37,3,false,(667211/1000000)⟩, ⟨37,4,true,(59551/100000)⟩, ⟨38,1,false,(148323/500000)⟩, ⟨38,10,true,(433803/500000)⟩, ⟨39,11,false,(285003/1000000)⟩, ⟨40,8,false,(492437/1000000)⟩, ⟨40,11,false,(240553/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((2164/15625),(75241/200000)), ((84359/500000),(10413/50000)), ((300583/500000),(208937/250000)), ((59551/100000),(667211/1000000)), ((59551/100000),(667211/1000000)), ((59551/100000),(689709/1000000)), ((40591/62500),(220/251)), ((166953/500000),(253197/500000)), ((41421/100000),(492437/1000000)), ((657017/1000000),(407123/500000)), ((433803/500000),1), ((4357/31250),(240553/1000000)), ((84359/500000),(107333/250000)), ((230661/250000),1)]
def cutGroup7 : List Cut := [⟨41,12,false,(107333/250000)⟩, ⟨42,9,false,(407123/500000)⟩, ⟨43,0,true,(2164/15625)⟩, ⟨44,0,false,(75241/200000)⟩, ⟨44,1,true,(84359/500000)⟩, ⟨45,12,true,(84359/500000)⟩, ⟨46,11,true,(4357/31250)⟩, ⟨2,1,false,(10413/50000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((2164/15625),(75241/200000)), ((84359/500000),(10413/50000)), ((398103/500000),(823793/1000000)), ((637099/1000000),(667211/1000000)), ((59551/100000),(667211/1000000)), ((313829/500000),(689709/1000000)), ((40591/62500),(220/251)), ((166953/500000),(253197/500000)), ((41421/100000),(492437/1000000)), ((657017/1000000),(407123/500000)), ((489089/500000),1), ((4357/31250),(2649/15625)), ((84359/500000),(107333/250000)), ((230661/250000),1)]
def cutGroup8 : List Cut := [⟨2,2,true,(398103/500000)⟩, ⟨2,3,true,(313829/500000)⟩, ⟨3,5,true,(313829/500000)⟩, ⟨4,3,true,(637099/1000000)⟩, ⟨4,10,true,(240621/250000)⟩, ⟨4,11,false,(2649/15625)⟩, ⟨47,2,false,(823793/1000000)⟩, ⟨47,10,true,(489089/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((2164/15625),(75241/200000)), ((84359/500000),(10413/50000)), ((398103/500000),(823793/1000000)), ((637099/1000000),(328087/500000)), ((59551/100000),(667211/1000000)), ((313829/500000),(159753/250000)), ((40591/62500),(173873/200000)), ((369803/1000000),(253197/500000)), ((41421/100000),(492437/1000000)), ((657017/1000000),(407123/500000)), ((489089/500000),1), ((4357/31250),(2649/15625)), ((21691/100000),(40287/100000)), ((123933/125000),1)]
def cutGroup9 : List Cut := [⟨8,3,false,(328087/500000)⟩, ⟨9,12,false,(40287/100000)⟩, ⟨11,12,true,(21691/100000)⟩, ⟨12,5,false,(338477/500000)⟩, ⟨13,5,false,(159753/250000)⟩, ⟨13,13,true,(123933/125000)⟩, ⟨14,7,true,(369803/1000000)⟩, ⟨48,6,false,(173873/200000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((2164/15625),(75241/200000)), ((84359/500000),(10413/50000)), ((398103/500000),(823793/1000000)), ((637099/1000000),(328087/500000)), ((59551/100000),(667211/1000000)), ((313829/500000),(159753/250000)), ((342607/500000),(814829/1000000)), ((369803/1000000),(123601/250000)), ((41421/100000),(466763/1000000)), ((657017/1000000),(390249/500000)), ((489089/500000),1), ((4357/31250),(2649/15625)), ((21691/100000),(396061/1000000)), ((123933/125000),1)]
def cutGroup10 : List Cut := [⟨49,6,false,(82003/100000)⟩, ⟨16,6,true,(342607/500000)⟩, ⟨16,7,false,(123601/250000)⟩, ⟨50,6,false,(814829/1000000)⟩, ⟨21,8,false,(466763/1000000)⟩, ⟨22,9,false,(12398/15625)⟩, ⟨22,12,false,(396061/1000000)⟩, ⟨23,9,false,(390249/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨51,9,false,(366469/500000)⟩, ⟨52,6,true,(77107/100000)⟩, ⟨52,7,true,(454243/1000000)⟩, ⟨53,9,true,(10693/15625)⟩, ⟨27,9,true,(90571/125000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state84, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor28.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor28 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hBEP hBFQ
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
  have hkept16 := retain_endpoints hstate15 retainChecked16
  have hstate16 := replayWithCorners_sound hs hx hr hkept16 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hkept22 := retain_endpoints hstate21 retainChecked22
  have hstate22 := replayWithCorners_sound hs hx hr hkept22 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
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
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hkept82 := retain_endpoints hstate81 retainChecked82
  have hstate82 := replayWithCorners_sound hs hx hr hkept82 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  exact coordinate_false p hs hstate84

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmmm
