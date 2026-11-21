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

/-! The scalar contradiction of the RE/SH route Rmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmmp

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

namespace Stage0

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (6,0,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (6,0,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .hull 5, .central false, .hull 3, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (8,9,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb20 := (Bracket.fact (8,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (6,3,9) false) :=
    Plucker.infer_sound (p := ⟨6,0,3,8,9⟩) ht20
      (by decide : Plucker.infer ⟨6,0,3,8,9⟩ tb20 = some (Bracket.fact (6,3,9) false))
  let tb21 := (Bracket.fact (6,3,9) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,8,9) false (1990252117/2772044000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((1990252117/2772044000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨4,2,1,7,8⟩
def clause : Clause := [[(-1,[124, 478]), (1,[247, 148]), (-1,[248, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 2 4 3 1 6 8
def clause : Clause := [[(1,[136, 248]), (-1,[168, 234]), (-1,[368, 124]), (-1,[138, 246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (-1,[578, 14]), (1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C18

namespace C19
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C19

namespace C20
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C20

namespace C21
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨2,0,3,4,5⟩
def clause : Clause := [[(-1,[23, 245]), (1,[24, 235]), (-1,[25, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 1 4 7 8 9
def clause : Clause := [[(-1,[478, 159]), (-1,[789, 145]), (-1,[489, 157]), (1,[479, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (-1,[17, 489]), (1,[47, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (2,1,4,8,3) false (2199289/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 2 4 3 6 8 9
def clause : Clause := [[(-1,[368, 249]), (-1,[689, 234]), (-1,[389, 246]), (1,[369, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 2 4 3 6 7 8
def clause : Clause := [[(1,[367, 248]), (-1,[678, 234]), (-1,[378, 246]), (-1,[368, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨8,2,3,6,9⟩
def clause : Clause := [[(-1,[238, 689]), (1,[268, 389]), (-1,[289, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (1,[134, 267]), (-1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C19.terms (by simpa [C19.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C20.terms (by
      have h := p.upper_area.1
      norm_num [C20.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [60, 54, 59, 55, 15], ⟨146, true, (11961/100000)⟩⟩, ⟨.polynomial 1, [61, 37, 59, 42, 5], ⟨247, true, (38343/200000)⟩⟩, ⟨.polynomial 2, [81, 41, 69, 62, 11], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 3, [63, 74, 44, 83, 1, 75, 21], ⟨127, true, (15081/125000)⟩⟩, ⟨.polynomial 4, [59, 75, 45, 82, 57, 76, 22], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 5, [46, 75, 41, 77, 45, 76, 23], ⟨178, true, (112813/1000000)⟩⟩, ⟨.polynomial 6, [35, 69, 53, 66, 55, 65, 17], ⟨136, true, (3507/31250)⟩⟩, ⟨.polynomial 7, [30, 62, 33, 61, 35, 59, 15], ⟨168, true, (54427/500000)⟩⟩]
def state0 : List Endpoint := [⟨168, true, (54427/500000)⟩, ⟨136, true, (3507/31250)⟩, ⟨178, true, (112813/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨127, true, (15081/125000)⟩, ⟨14, true, (22731/200000)⟩, ⟨247, true, (38343/200000)⟩, ⟨146, true, (11961/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [88, 49, 65, 5, 79, 68, 14], ⟨27, true, (132019/1000000)⟩⟩, ⟨.polynomial 9, [80, 49, 40, 6, 79, 50, 15], ⟨78, true, (108523/1000000)⟩⟩, ⟨.polynomial 10, [92, 54, 88, 69, 90, 64, 24], ⟨46, true, (98363/1000000)⟩⟩, ⟨.polynomial 11, [2, 82, 68], ⟨25, true, (318019/1000000)⟩⟩, ⟨.polynomial 12, [88, 1, 66], ⟨34, true, (284363/1000000)⟩⟩, ⟨.polynomial 13, [2, 78, 51], ⟨48, true, (284363/1000000)⟩⟩, ⟨.polynomial 14, [4, 78, 36], ⟨89, true, (294523/1000000)⟩⟩, ⟨.polynomial 15, [72, 11, 48], ⟨125, true, (38331/125000)⟩⟩]
def state1 : List Endpoint := [⟨125, true, (38331/125000)⟩, ⟨89, true, (294523/1000000)⟩, ⟨48, true, (284363/1000000)⟩, ⟨34, true, (284363/1000000)⟩, ⟨25, true, (318019/1000000)⟩, ⟨46, true, (98363/1000000)⟩, ⟨78, true, (108523/1000000)⟩, ⟨27, true, (132019/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [15, 54, 8], ⟨148, true, (40183/125000)⟩⟩, ⟨.polynomial 17, [11, 44, 39], ⟨189, true, (298813/1000000)⟩⟩, ⟨.polynomial 18, [54, 23], ⟨578, true, (18123/125000)⟩⟩, ⟨.polynomial 19, [82], ⟨123, true, (279/1000)⟩⟩, ⟨.polynomial 20, [65], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,9, false⟩, [42, 75, 10, 97, 40, 37], ⟨69, false, (74633/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [40, 65, 93, 95, 89, 61, 54], ⟨179, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [40, 61, 88, 12, 105, 86, 85], ⟨236, true, (28993/250000)⟩⟩]
def state2 : List Endpoint := [⟨236, true, (28993/250000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨69, false, (74633/100000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, true, (298813/1000000)⟩, ⟨148, true, (40183/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 48, 88, 90, 98, 68, 66], ⟨457, true, (116177/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [40, 79, 84, 1, 13, 103, 99], ⟨56, true, (304989/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [41, 80, 85, 2, 105, 103, 23], ⟨16, true, (96629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,8, true⟩, [42, 81, 86, 3, 89, 38], ⟨268, false, (92177/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [43, 82, 87, 4, 24, 23, 69], ⟨167, true, (105211/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [39, 62, 25, 86, 88, 73, 28], ⟨467, true, (23987/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 29, 23, 84, 37, 33], ⟨169, false, (58319/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [37, 64, 72, 6, 112, 19, 110], ⟨27, true, (140291/1000000)⟩⟩]
def state3 : List Endpoint := [⟨27, true, (140291/1000000)⟩, ⟨169, false, (58319/100000)⟩, ⟨467, true, (23987/250000)⟩, ⟨167, true, (105211/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨16, true, (96629/1000000)⟩, ⟨56, true, (304989/1000000)⟩, ⟨457, true, (116177/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨27, true, (140291/1000000)⟩, ⟨169, false, (58319/100000)⟩, ⟨467, true, (23987/250000)⟩, ⟨167, true, (105211/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨16, true, (96629/1000000)⟩, ⟨56, true, (304989/1000000)⟩, ⟨457, true, (116177/1000000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨189, true, (298813/1000000)⟩, ⟨148, true, (40183/125000)⟩, ⟨125, true, (38331/125000)⟩, ⟨89, true, (294523/1000000)⟩, ⟨48, true, (284363/1000000)⟩, ⟨34, true, (284363/1000000)⟩, ⟨46, true, (98363/1000000)⟩, ⟨168, true, (54427/500000)⟩, ⟨137, true, (38003/250000)⟩, ⟨146, true, (11961/100000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 24, 27, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 50, 52, 54, 55, 56, 57, 62, 64, 65, 66, 67, 69, 70, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 99, 100, 101, 103, 104, 107, 109, 110, 111, 114] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [28, 46, 51, 7, 17, 79, 78], ⟨37, true, (44367/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [29, 47, 52, 8, 19, 7, 6], ⟨67, true, (5223/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [30, 48, 53, 9, 29, 28], ⟨478, false, (9204/15625)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [29, 22, 53, 24, 73, 13, 72], ⟨236, true, (142861/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [29, 12, 52, 55, 20, 77, 19], ⟨78, true, (32963/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [30, 13, 53, 56, 18, 17], ⟨178, true, (57111/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [3, 49, 56, 8, 23, 5, 83], ⟨36, true, (34137/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [4, 50, 57, 9, 70, 27, 65], ⟨136, true, (154641/1000000)⟩⟩]
def state4 : List Endpoint := [⟨136, true, (154641/1000000)⟩, ⟨36, true, (34137/250000)⟩, ⟨178, true, (57111/500000)⟩, ⟨78, true, (32963/200000)⟩, ⟨236, true, (142861/1000000)⟩, ⟨478, false, (9204/15625)⟩, ⟨67, true, (5223/40000)⟩, ⟨37, true, (44367/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 50, 16, 11, 62, 61, 60], ⟨457, true, (122661/1000000)⟩⟩, ⟨.polynomial 21, [9, 84, 74], ⟨25, true, (326291/1000000)⟩⟩, ⟨.polynomial 22, [3, 28, 72], ⟨34, true, (327911/1000000)⟩⟩, ⟨.polynomial 23, [86, 6, 22], ⟨58, true, (402799/1000000)⟩⟩, ⟨.polynomial 24, [10, 83, 54], ⟨69, true, (12663/40000)⟩⟩, ⟨.polynomial 25, [8, 84, 53], ⟨89, true, (70163/200000)⟩⟩, ⟨.polynomial 26, [10, 80, 76], ⟨234, true, (328861/1000000)⟩⟩, ⟨.polynomial 27, [77, 72, 17], ⟨347, true, (70487/250000)⟩⟩]
def state5 : List Endpoint := [⟨347, true, (70487/250000)⟩, ⟨234, true, (328861/1000000)⟩, ⟨89, true, (70163/200000)⟩, ⟨69, true, (12663/40000)⟩, ⟨58, true, (402799/1000000)⟩, ⟨34, true, (327911/1000000)⟩, ⟨25, true, (326291/1000000)⟩, ⟨457, true, (122661/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 28, [7, 67, 62], ⟨145, true, (308661/1000000)⟩⟩, ⟨.polynomial 29, [68, 65, 25], ⟨149, true, (304069/1000000)⟩⟩, ⟨.polynomial 30, [20, 68, 61], ⟨478, true, (70487/250000)⟩⟩, ⟨.polynomial 31, [22, 27, 61], ⟨169, true, (7907/25000)⟩⟩, ⟨.polynomial 32, [14, 28, 60], ⟨189, true, (325291/1000000)⟩⟩, ⟨.polynomial 33, [102, 89, 11, 6, 57], ⟨24, true, (40587/250000)⟩⟩, ⟨.polynomial 34, [32, 83, 91, 85, 59], ⟨138, true, (99119/1000000)⟩⟩, ⟨.polynomial 35, [8, 6, 90, 87, 32], ⟨245, true, (213487/1000000)⟩⟩]
def state6 : List Endpoint := [⟨245, true, (213487/1000000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨24, true, (40587/250000)⟩, ⟨189, true, (325291/1000000)⟩, ⟨169, true, (7907/25000)⟩, ⟨478, true, (70487/250000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (308661/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 36, [9, 75, 91, 8, 33], ⟨247, true, (52097/250000)⟩⟩, ⟨.polynomial 2, [105, 7, 97, 92, 56], ⟨14, true, (23541/200000)⟩⟩, ⟨.polynomial 3, [93, 101, 77, 16, 1, 102, 64], ⟨127, true, (129269/1000000)⟩⟩, ⟨.polynomial 4, [90, 102, 78, 106, 11, 103, 65], ⟨137, true, (15241/100000)⟩⟩, ⟨.polynomial 5, [79, 16, 9, 104, 41, 103, 66], ⟨178, true, (135619/1000000)⟩⟩, ⟨.polynomial 37, [70, 18, 15, 91, 16, 90, 59], ⟨68, true, (55141/500000)⟩⟩, ⟨.polynomial 7, [71, 93, 9, 92, 10, 91, 60], ⟨168, true, (59057/500000)⟩⟩, ⟨.polynomial 8, [21, 82, 96, 5, 106, 98, 59], ⟨27, true, (70157/500000)⟩⟩]
def state7 : List Endpoint := [⟨27, true, (70157/500000)⟩, ⟨168, true, (59057/500000)⟩, ⟨68, true, (55141/500000)⟩, ⟨178, true, (135619/1000000)⟩, ⟨137, true, (15241/100000)⟩, ⟨127, true, (129269/1000000)⟩, ⟨14, true, (23541/200000)⟩, ⟨247, true, (52097/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨27, true, (70157/500000)⟩, ⟨168, true, (59057/500000)⟩, ⟨68, true, (55141/500000)⟩, ⟨178, true, (135619/1000000)⟩, ⟨137, true, (15241/100000)⟩, ⟨127, true, (129269/1000000)⟩, ⟨14, true, (23541/200000)⟩, ⟨245, true, (213487/1000000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨24, true, (40587/250000)⟩, ⟨478, true, (70487/250000)⟩, ⟨149, true, (304069/1000000)⟩, ⟨145, true, (308661/1000000)⟩, ⟨234, true, (328861/1000000)⟩, ⟨89, true, (70163/200000)⟩, ⟨25, true, (326291/1000000)⟩, ⟨457, true, (122661/1000000)⟩, ⟨136, true, (154641/1000000)⟩, ⟨36, true, (34137/250000)⟩, ⟨236, true, (142861/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨179, true, (118069/1000000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨125, true, (38331/125000)⟩, ⟨146, true, (11961/100000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 13, 14, 15, 17, 18, 22, 23, 24, 25, 28, 36, 40, 41, 42, 46, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 38, [58, 11, 45, 64, 57, 25, 30], ⟨369, true, (52373/500000)⟩⟩, ⟨.polynomial 10, [81, 57, 79, 68, 16, 64, 41], ⟨46, true, (26051/250000)⟩⟩, ⟨.polynomial 39, [63, 69, 26, 65, 25, 58, 42], ⟨146, true, (124751/1000000)⟩⟩, ⟨.polynomial 40, [13, 52, 47, 15, 54, 53, 30], ⟨479, true, (19271/200000)⟩⟩, ⟨.polynomial 41, [17, 5, 72, 62, 27, 57, 26], ⟨268, true, (72303/500000)⟩⟩, ⟨.polynomial 42, [11, 49, 59, 19, 78, 56, 31], ⟨47, true, (6297/62500)⟩⟩, ⟨.polynomial 11, [6, 80, 72], ⟨25, true, (163157/500000)⟩⟩, ⟨.polynomial 12, [25, 5, 70], ⟨34, true, (41719/125000)⟩⟩]
def state8 : List Endpoint := [⟨34, true, (41719/125000)⟩, ⟨25, true, (163157/500000)⟩, ⟨47, true, (6297/62500)⟩, ⟨268, true, (72303/500000)⟩, ⟨479, true, (19271/200000)⟩, ⟨146, true, (124751/1000000)⟩, ⟨46, true, (26051/250000)⟩, ⟨369, true, (52373/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 43, [2, 82, 24], ⟨45, true, (316413/1000000)⟩⟩, ⟨.polynomial 13, [7, 11, 62], ⟨48, true, (153743/500000)⟩⟩, ⟨.polynomial 15, [76, 15, 60], ⟨125, true, (315269/1000000)⟩⟩, ⟨.polynomial 44, [74, 10, 63], ⟨349, true, (145373/500000)⟩⟩, ⟨.polynomial 16, [9, 65, 13], ⟨148, true, (67173/200000)⟩⟩, ⟨.polynomial 45, [67, 9, 34], ⟨149, true, (9607/31250)⟩⟩, ⟨.polynomial 18, [24, 45], ⟨578, true, (36629/250000)⟩⟩, ⟨.polynomial 19, [28], ⟨123, true, (328861/1000000)⟩⟩]
def state9 : List Endpoint := [⟨123, true, (328861/1000000)⟩, ⟨578, true, (36629/250000)⟩, ⟨149, true, (9607/31250)⟩, ⟨148, true, (67173/200000)⟩, ⟨349, true, (145373/500000)⟩, ⟨125, true, (315269/1000000)⟩, ⟨48, true, (153743/500000)⟩, ⟨45, true, (316413/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 20, [28], ⟨134, false, (691339/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [59, 33, 91, 11, 88, 3, 66], ⟨179, true, (1219/10000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [59, 81, 85, 37, 11, 96, 9], ⟨56, true, (333027/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [60, 82, 86, 38, 3, 2], ⟨136, false, (112541/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [61, 83, 87, 39, 25, 24, 74], ⟨167, true, (53241/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [58, 74, 16, 88, 100, 27, 93], ⟨16, true, (24603/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [59, 75, 17, 89, 88, 38, 7], ⟨567, true, (107039/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [59, 73, 28, 89, 90, 79, 20], ⟨467, true, (48259/500000)⟩⟩]
def state10 : List Endpoint := [⟨467, true, (48259/500000)⟩, ⟨567, true, (107039/1000000)⟩, ⟨16, true, (24603/250000)⟩, ⟨167, true, (53241/500000)⟩, ⟨136, false, (112541/250000)⟩, ⟨56, true, (333027/1000000)⟩, ⟨179, true, (1219/10000)⟩, ⟨134, false, (691339/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [7, 21, 41, 87, 67, 66, 99], ⟨56, false, (704361/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [8, 22, 42, 88, 13, 11], ⟨469, true, (93819/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 23, 43, 89, 59, 55], ⟨169, false, (571587/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [59, 77, 81, 43, 36, 20, 106], ⟨27, true, (70951/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 78, 82, 44, 20, 106, 105], ⟨37, true, (23181/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 79, 83, 45, 27, 10, 7], ⟨67, true, (27451/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [60, 31, 83, 27, 43, 14, 99], ⟨236, true, (159127/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [60, 13, 27, 85, 21, 103, 45], ⟨78, true, (180081/1000000)⟩⟩]
def state11 : List Endpoint := [⟨78, true, (180081/1000000)⟩, ⟨236, true, (159127/1000000)⟩, ⟨67, true, (27451/200000)⟩, ⟨37, true, (23181/125000)⟩, ⟨27, true, (70951/500000)⟩, ⟨169, false, (571587/1000000)⟩, ⟨469, true, (93819/1000000)⟩, ⟨56, false, (704361/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨78, true, (180081/1000000)⟩, ⟨236, true, (159127/1000000)⟩, ⟨67, true, (27451/200000)⟩, ⟨37, true, (23181/125000)⟩, ⟨27, true, (70951/500000)⟩, ⟨169, false, (571587/1000000)⟩, ⟨469, true, (93819/1000000)⟩, ⟨56, false, (704361/1000000)⟩, ⟨467, true, (48259/500000)⟩, ⟨567, true, (107039/1000000)⟩, ⟨167, true, (53241/500000)⟩, ⟨136, false, (112541/250000)⟩, ⟨179, true, (1219/10000)⟩, ⟨134, false, (691339/1000000)⟩, ⟨123, true, (328861/1000000)⟩, ⟨578, true, (36629/250000)⟩, ⟨148, true, (67173/200000)⟩, ⟨125, true, (315269/1000000)⟩, ⟨34, true, (41719/125000)⟩, ⟨479, true, (19271/200000)⟩, ⟨146, true, (124751/1000000)⟩, ⟨46, true, (26051/250000)⟩, ⟨369, true, (52373/500000)⟩, ⟨178, true, (135619/1000000)⟩, ⟨137, true, (15241/100000)⟩, ⟨245, true, (213487/1000000)⟩, ⟨138, true, (99119/1000000)⟩, ⟨145, true, (308661/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 19, 21, 24, 28, 29, 30, 31, 35, 36, 39, 40, 44, 52, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [32, 12, 19, 55, 33, 31], ⟨478, false, (587859/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 51, 55, 9, 19, 4, 77], ⟨36, true, (9107/62500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [1, 52, 56, 10, 67, 26, 28], ⟨136, true, (39753/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 52, 15, 13, 30, 60, 59], ⟨457, true, (128089/1000000)⟩⟩, ⟨.polynomial 46, [18, 46], ⟨128, true, (264053/1000000)⟩⟩, ⟨.polynomial 21, [9, 79, 72], ⟨25, true, (163951/500000)⟩⟩, ⟨.polynomial 22, [4, 27, 70], ⟨34, true, (85729/250000)⟩⟩, ⟨.polynomial 23, [81, 7, 22], ⟨58, true, (419597/1000000)⟩⟩]
def state12 : List Endpoint := [⟨58, true, (419597/1000000)⟩, ⟨34, true, (85729/250000)⟩, ⟨25, true, (163951/500000)⟩, ⟨128, true, (264053/1000000)⟩, ⟨457, true, (128089/1000000)⟩, ⟨136, true, (39753/250000)⟩, ⟨36, true, (9107/62500)⟩, ⟨478, false, (587859/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [10, 79, 57], ⟨69, true, (64651/200000)⟩⟩, ⟨.polynomial 25, [9, 80, 56], ⟨89, true, (366081/1000000)⟩⟩, ⟨.polynomial 26, [11, 78, 74], ⟨234, true, (345127/1000000)⟩⟩, ⟨.polynomial 27, [75, 71, 19], ⟨347, true, (141259/500000)⟩⟩, ⟨.polynomial 47, [76, 34, 18], ⟨349, true, (58313/200000)⟩⟩, ⟨.polynomial 28, [9, 68, 66], ⟨145, true, (314089/1000000)⟩⟩, ⟨.polynomial 29, [69, 33, 26], ⟨149, true, (62251/200000)⟩⟩, ⟨.polynomial 30, [23, 69, 65], ⟨478, true, (141259/500000)⟩⟩]
def state13 : List Endpoint := [⟨478, true, (141259/500000)⟩, ⟨149, true, (62251/200000)⟩, ⟨145, true, (314089/1000000)⟩, ⟨349, true, (58313/200000)⟩, ⟨347, true, (141259/500000)⟩, ⟨234, true, (345127/1000000)⟩, ⟨89, true, (366081/1000000)⟩, ⟨69, true, (64651/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 48, [70, 22, 64], ⟨489, true, (279819/1000000)⟩⟩, ⟨.polynomial 31, [27, 29, 66], ⟨169, true, (160691/500000)⟩⟩, ⟨.polynomial 32, [41, 30, 65], ⟨189, true, (350519/1000000)⟩⟩, ⟨.polynomial 33, [99, 44, 13, 8, 62], ⟨24, true, (176659/1000000)⟩⟩, ⟨.polynomial 49, [9, 82, 34, 86, 33], ⟨235, true, (135313/500000)⟩⟩, ⟨.polynomial 34, [35, 84, 91, 86, 65], ⟨138, true, (21229/200000)⟩⟩, ⟨.polynomial 35, [11, 8, 91, 88, 35], ⟨245, true, (232619/1000000)⟩⟩, ⟨.polynomial 36, [12, 78, 92, 11, 36], ⟨247, true, (109933/500000)⟩⟩]
def state14 : List Endpoint := [⟨247, true, (109933/500000)⟩, ⟨245, true, (232619/1000000)⟩, ⟨138, true, (21229/200000)⟩, ⟨235, true, (135313/500000)⟩, ⟨24, true, (176659/1000000)⟩, ⟨189, true, (350519/1000000)⟩, ⟨169, true, (160691/500000)⟩, ⟨489, true, (279819/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 50, [13, 9, 93, 11, 37], ⟨249, true, (334377/1000000)⟩⟩, ⟨.polynomial 2, [104, 10, 97, 94, 63], ⟨14, true, (59433/500000)⟩⟩, ⟨.polynomial 51, [105, 7, 98, 21, 64], ⟨18, true, (99299/1000000)⟩⟩, ⟨.polynomial 52, [91, 9, 49, 47, 38], ⟨469, true, (47711/500000)⟩⟩, ⟨.polynomial 3, [97, 102, 83, 22, 4, 103, 73], ⟨127, true, (131033/1000000)⟩⟩, ⟨.polynomial 4, [94, 103, 84, 107, 17, 104, 74], ⟨137, true, (76243/500000)⟩⟩, ⟨.polynomial 5, [85, 22, 14, 105, 46, 104, 75], ⟨178, true, (139901/1000000)⟩⟩, ⟨.polynomial 53, [90, 6, 79, 20, 89, 99, 71], ⟨369, true, (54427/500000)⟩⟩]
def state15 : List Endpoint := [⟨369, true, (54427/500000)⟩, ⟨178, true, (139901/1000000)⟩, ⟨137, true, (76243/500000)⟩, ⟨127, true, (131033/1000000)⟩, ⟨469, true, (47711/500000)⟩, ⟨18, true, (99299/1000000)⟩, ⟨14, true, (59433/500000)⟩, ⟨249, true, (334377/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 37, [80, 25, 22, 96, 23, 95, 69], ⟨68, true, (14297/125000)⟩⟩, ⟨.polynomial 7, [81, 98, 14, 97, 15, 96, 70], ⟨168, true, (4859/40000)⟩⟩, ⟨.polynomial 10, [114, 91, 112, 102, 28, 98, 77], ⟨46, true, (104403/1000000)⟩⟩, ⟨.polynomial 39, [97, 103, 52, 99, 49, 92, 78], ⟨146, true, (65987/500000)⟩⟩, ⟨.polynomial 40, [20, 88, 83, 22, 19, 89, 66], ⟨479, true, (9711/100000)⟩⟩, ⟨.polynomial 41, [26, 3, 106, 96, 51, 91, 50], ⟨268, true, (80987/500000)⟩⟩, ⟨.polynomial 42, [12, 85, 93, 28, 111, 21, 67], ⟨47, true, (103077/1000000)⟩⟩, ⟨.polynomial 12, [37, 4, 103], ⟨34, true, (68623/200000)⟩⟩]
def state16 : List Endpoint := [⟨34, true, (68623/200000)⟩, ⟨47, true, (103077/1000000)⟩, ⟨268, true, (80987/500000)⟩, ⟨479, true, (9711/100000)⟩, ⟨146, true, (65987/500000)⟩, ⟨46, true, (104403/1000000)⟩, ⟨168, true, (4859/40000)⟩, ⟨68, true, (14297/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨34, true, (68623/200000)⟩, ⟨47, true, (103077/1000000)⟩, ⟨268, true, (80987/500000)⟩, ⟨479, true, (9711/100000)⟩, ⟨146, true, (65987/500000)⟩, ⟨46, true, (104403/1000000)⟩, ⟨168, true, (4859/40000)⟩, ⟨68, true, (14297/125000)⟩, ⟨369, true, (54427/500000)⟩, ⟨178, true, (139901/1000000)⟩, ⟨137, true, (76243/500000)⟩, ⟨127, true, (131033/1000000)⟩, ⟨469, true, (47711/500000)⟩, ⟨18, true, (99299/1000000)⟩, ⟨14, true, (59433/500000)⟩, ⟨245, true, (232619/1000000)⟩, ⟨138, true, (21229/200000)⟩, ⟨235, true, (135313/500000)⟩, ⟨24, true, (176659/1000000)⟩, ⟨169, true, (160691/500000)⟩, ⟨478, true, (141259/500000)⟩, ⟨145, true, (314089/1000000)⟩, ⟨234, true, (345127/1000000)⟩, ⟨89, true, (366081/1000000)⟩, ⟨25, true, (163951/500000)⟩, ⟨457, true, (128089/1000000)⟩, ⟨136, true, (39753/250000)⟩, ⟨236, true, (159127/1000000)⟩, ⟨67, true, (27451/200000)⟩, ⟨56, false, (704361/1000000)⟩, ⟨567, true, (107039/1000000)⟩, ⟨179, true, (1219/10000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 22, 24, 26, 29, 30, 34, 36, 37, 41, 42, 47, 49, 52, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 43, [1, 78, 25], ⟨45, true, (162083/500000)⟩⟩, ⟨.polynomial 13, [6, 8, 59], ⟨48, true, (311779/1000000)⟩⟩, ⟨.polynomial 15, [73, 13, 59], ⟨125, true, (317033/1000000)⟩⟩, ⟨.polynomial 44, [71, 11, 15], ⟨349, true, (74319/250000)⟩⟩, ⟨.polynomial 16, [8, 62, 10], ⟨148, true, (346449/1000000)⟩⟩, ⟨.polynomial 45, [64, 8, 36], ⟨149, true, (31201/100000)⟩⟩, ⟨.polynomial 18, [26, 44], ⟨578, true, (36703/250000)⟩⟩, ⟨.polynomial 19, [29], ⟨123, true, (345127/1000000)⟩⟩]
def state17 : List Endpoint := [⟨123, true, (345127/1000000)⟩, ⟨578, true, (36703/250000)⟩, ⟨149, true, (31201/100000)⟩, ⟨148, true, (346449/1000000)⟩, ⟨349, true, (74319/250000)⟩, ⟨125, true, (317033/1000000)⟩, ⟨48, true, (311779/1000000)⟩, ⟨45, true, (162083/500000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 20, [29], ⟨134, false, (685911/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [38, 39, 37, 87, 85, 65, 28], ⟨179, true, (61577/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [58, 78, 82, 37, 34, 92, 9], ⟨56, true, (338819/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [59, 79, 83, 38, 22, 21, 70], ⟨167, true, (106741/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [56, 70, 14, 84, 95, 26, 25], ⟨16, true, (20047/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [57, 71, 15, 85, 84, 38, 6], ⟨567, true, (54597/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 71, 25, 85, 86, 75, 18], ⟨467, true, (48659/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [6, 19, 41, 83, 65, 64, 94], ⟨56, false, (70181/100000)⟩⟩]
def state18 : List Endpoint := [⟨56, false, (70181/100000)⟩, ⟨467, true, (48659/500000)⟩, ⟨567, true, (54597/500000)⟩, ⟨16, true, (20047/200000)⟩, ⟨167, true, (106741/1000000)⟩, ⟨56, true, (338819/1000000)⟩, ⟨179, true, (61577/500000)⟩, ⟨134, false, (685911/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [7, 20, 42, 84, 12, 10], ⟨469, true, (49751/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 21, 43, 85, 57, 53], ⟨169, false, (569921/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [57, 75, 77, 43, 36, 42, 101], ⟨27, true, (144471/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [58, 76, 78, 44, 19, 101, 100], ⟨37, true, (186961/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [59, 77, 79, 45, 25, 9, 7], ⟨67, true, (139457/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [60, 78, 80, 46, 43, 38, 13], ⟨237, true, (149621/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [61, 79, 81, 47, 89, 87, 38], ⟨378, true, (3837/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [59, 13, 26, 82, 21, 36, 46], ⟨78, true, (187867/1000000)⟩⟩]
def state19 : List Endpoint := [⟨78, true, (187867/1000000)⟩, ⟨378, true, (3837/40000)⟩, ⟨237, true, (149621/500000)⟩, ⟨67, true, (139457/1000000)⟩, ⟨37, true, (186961/1000000)⟩, ⟨27, true, (144471/1000000)⟩, ⟨169, false, (569921/1000000)⟩, ⟨469, true, (49751/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [60, 14, 27, 83, 61, 59], ⟨478, false, (293109/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 79, 83, 10, 25, 5, 105], ⟨36, true, (29517/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [1, 80, 84, 11, 48, 4, 100], ⟨236, true, (165717/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 81, 85, 12, 96, 37, 43], ⟨136, true, (40997/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 81, 18, 16, 49, 89, 88], ⟨457, true, (129077/1000000)⟩⟩, ⟨.polynomial 46, [21, 75], ⟨128, true, (138557/500000)⟩⟩, ⟨.polynomial 21, [11, 108, 101], ⟨25, true, (330471/1000000)⟩⟩, ⟨.polynomial 22, [5, 36, 99], ⟨34, true, (86247/250000)⟩⟩]
def state20 : List Endpoint := [⟨34, true, (86247/250000)⟩, ⟨25, true, (330471/1000000)⟩, ⟨128, true, (138557/500000)⟩, ⟨457, true, (129077/1000000)⟩, ⟨136, true, (40997/250000)⟩, ⟨236, true, (165717/1000000)⟩, ⟨36, true, (29517/200000)⟩, ⟨478, false, (293109/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨34, true, (86247/250000)⟩, ⟨25, true, (330471/1000000)⟩, ⟨128, true, (138557/500000)⟩, ⟨457, true, (129077/1000000)⟩, ⟨136, true, (40997/250000)⟩, ⟨236, true, (165717/1000000)⟩, ⟨36, true, (29517/200000)⟩, ⟨78, true, (187867/1000000)⟩, ⟨378, true, (3837/40000)⟩, ⟨67, true, (139457/1000000)⟩, ⟨469, true, (49751/500000)⟩, ⟨56, false, (70181/100000)⟩, ⟨467, true, (48659/500000)⟩, ⟨567, true, (54597/500000)⟩, ⟨167, true, (106741/1000000)⟩, ⟨179, true, (61577/500000)⟩, ⟨134, false, (685911/1000000)⟩, ⟨123, true, (345127/1000000)⟩, ⟨578, true, (36703/250000)⟩, ⟨148, true, (346449/1000000)⟩, ⟨125, true, (317033/1000000)⟩, ⟨479, true, (9711/100000)⟩, ⟨146, true, (65987/500000)⟩, ⟨369, true, (54427/500000)⟩, ⟨178, true, (139901/1000000)⟩, ⟨245, true, (232619/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 15, 16, 17, 18, 20, 22, 23, 24, 25, 27, 29, 35, 36, 40, 41, 47, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 23, [72, 7, 18], ⟨58, true, (427679/1000000)⟩⟩, ⟨.polynomial 24, [10, 70, 48], ⟨69, true, (325457/1000000)⟩⟩, ⟨.polynomial 25, [9, 71, 47], ⟨89, true, (373867/1000000)⟩⟩, ⟨.polynomial 26, [8, 69, 65], ⟨234, true, (351717/1000000)⟩⟩, ⟨.polynomial 27, [66, 62, 16], ⟨347, true, (141659/500000)⟩⟩, ⟨.polynomial 47, [67, 28, 15], ⟨349, true, (75339/250000)⟩⟩, ⟨.polynomial 28, [9, 59, 57], ⟨145, true, (315077/1000000)⟩⟩, ⟨.polynomial 29, [60, 28, 22], ⟨149, true, (19579/62500)⟩⟩]
def state21 : List Endpoint := [⟨149, true, (19579/62500)⟩, ⟨145, true, (315077/1000000)⟩, ⟨349, true, (75339/250000)⟩, ⟨347, true, (141659/500000)⟩, ⟨234, true, (351717/1000000)⟩, ⟨89, true, (373867/1000000)⟩, ⟨69, true, (325457/1000000)⟩, ⟨58, true, (427679/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 30, [20, 60, 56], ⟨478, true, (141659/500000)⟩⟩, ⟨.polynomial 48, [61, 19, 55], ⟨489, true, (142751/500000)⟩⟩, ⟨.polynomial 31, [24, 25, 57], ⟨169, true, (64579/200000)⟩⟩, ⟨.polynomial 32, [35, 26, 56], ⟨189, true, (71211/200000)⟩⟩, ⟨.polynomial 33, [90, 37, 13, 8, 53], ⟨24, true, (183091/1000000)⟩⟩, ⟨.polynomial 49, [9, 73, 30, 77, 29], ⟨235, true, (139887/500000)⟩⟩, ⟨.polynomial 34, [31, 75, 82, 77, 56], ⟨138, true, (108437/1000000)⟩⟩, ⟨.polynomial 35, [11, 8, 82, 79, 31], ⟨245, true, (7437/31250)⟩⟩]
def state22 : List Endpoint := [⟨245, true, (7437/31250)⟩, ⟨138, true, (108437/1000000)⟩, ⟨235, true, (139887/500000)⟩, ⟨24, true, (183091/1000000)⟩, ⟨189, true, (71211/200000)⟩, ⟨169, true, (64579/200000)⟩, ⟨489, true, (142751/500000)⟩, ⟨478, true, (141659/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [12, 69, 83, 11, 32], ⟨247, true, (44599/200000)⟩⟩, ⟨.polynomial 50, [13, 9, 84, 11, 33], ⟨249, true, (173551/500000)⟩⟩, ⟨.polynomial 54, [80, 10, 12, 40, 34], ⟨469, true, (100457/1000000)⟩⟩, ⟨.polynomial 2, [96, 11, 89, 86, 55], ⟨14, true, (119191/1000000)⟩⟩, ⟨.polynomial 51, [97, 8, 90, 22, 56], ⟨18, true, (3197/31250)⟩⟩, ⟨.polynomial 3, [88, 93, 74, 22, 4, 94, 64], ⟨127, true, (131801/1000000)⟩⟩, ⟨.polynomial 4, [85, 94, 75, 98, 17, 95, 65], ⟨137, true, (76297/500000)⟩⟩, ⟨.polynomial 5, [76, 22, 14, 96, 42, 95, 66], ⟨178, true, (5701/40000)⟩⟩]
def state23 : List Endpoint := [⟨178, true, (5701/40000)⟩, ⟨137, true, (76297/500000)⟩, ⟨127, true, (131801/1000000)⟩, ⟨18, true, (3197/31250)⟩, ⟨14, true, (119191/1000000)⟩, ⟨469, true, (100457/1000000)⟩, ⟨249, true, (173551/500000)⟩, ⟨247, true, (44599/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 55, [72, 20, 32, 90, 81, 7, 62], ⟨367, true, (189/2000)⟩⟩, ⟨.polynomial 53, [82, 7, 71, 21, 81, 91, 63], ⟨369, true, (13947/125000)⟩⟩, ⟨.polynomial 37, [72, 26, 23, 88, 24, 87, 61], ⟨68, true, (1808/15625)⟩⟩, ⟨.polynomial 7, [73, 90, 15, 89, 16, 88, 62], ⟨168, true, (7641/62500)⟩⟩, ⟨.polynomial 10, [106, 83, 104, 94, 29, 90, 69], ⟨46, true, (104721/1000000)⟩⟩, ⟨.polynomial 39, [89, 95, 49, 91, 46, 84, 70], ⟨146, true, (134201/1000000)⟩⟩, ⟨.polynomial 40, [21, 80, 75, 23, 20, 81, 58], ⟨479, true, (48969/500000)⟩⟩, ⟨.polynomial 41, [27, 3, 98, 88, 48, 83, 47], ⟨268, true, (167029/1000000)⟩⟩]
def state24 : List Endpoint := [⟨268, true, (167029/1000000)⟩, ⟨479, true, (48969/500000)⟩, ⟨146, true, (134201/1000000)⟩, ⟨46, true, (104721/1000000)⟩, ⟨168, true, (7641/62500)⟩, ⟨68, true, (1808/15625)⟩, ⟨369, true, (13947/125000)⟩, ⟨367, true, (189/2000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 42, [12, 77, 85, 29, 103, 22, 59], ⟨47, true, (13117/125000)⟩⟩, ⟨.polynomial 56, [29, 21, 100, 89, 50, 23, 49], ⟨289, true, (15351/40000)⟩⟩, ⟨.polynomial 12, [40, 5, 96], ⟨34, true, (172653/500000)⟩⟩, ⟨.polynomial 43, [2, 107, 38], ⟨45, true, (327013/1000000)⟩⟩, ⟨.polynomial 13, [7, 9, 88], ⟨48, true, (313433/1000000)⟩⟩, ⟨.polynomial 15, [102, 15, 88], ⟨125, true, (317801/1000000)⟩⟩, ⟨.polynomial 44, [100, 12, 19], ⟨349, true, (305033/1000000)⟩⟩, ⟨.polynomial 16, [9, 91, 11], ⟨148, true, (349457/1000000)⟩⟩]
def state25 : List Endpoint := [⟨148, true, (349457/1000000)⟩, ⟨349, true, (305033/1000000)⟩, ⟨125, true, (317801/1000000)⟩, ⟨48, true, (313433/1000000)⟩, ⟨45, true, (327013/1000000)⟩, ⟨34, true, (172653/500000)⟩, ⟨289, true, (15351/40000)⟩, ⟨47, true, (13117/125000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨148, true, (349457/1000000)⟩, ⟨349, true, (305033/1000000)⟩, ⟨125, true, (317801/1000000)⟩, ⟨48, true, (313433/1000000)⟩, ⟨45, true, (327013/1000000)⟩, ⟨34, true, (172653/500000)⟩, ⟨289, true, (15351/40000)⟩, ⟨268, true, (167029/1000000)⟩, ⟨479, true, (48969/500000)⟩, ⟨146, true, (134201/1000000)⟩, ⟨46, true, (104721/1000000)⟩, ⟨369, true, (13947/125000)⟩, ⟨367, true, (189/2000)⟩, ⟨178, true, (5701/40000)⟩, ⟨137, true, (76297/500000)⟩, ⟨127, true, (131801/1000000)⟩, ⟨18, true, (3197/31250)⟩, ⟨14, true, (119191/1000000)⟩, ⟨245, true, (7437/31250)⟩, ⟨138, true, (108437/1000000)⟩, ⟨235, true, (139887/500000)⟩, ⟨24, true, (183091/1000000)⟩, ⟨169, true, (64579/200000)⟩, ⟨478, true, (141659/500000)⟩, ⟨145, true, (315077/1000000)⟩, ⟨234, true, (351717/1000000)⟩, ⟨89, true, (373867/1000000)⟩, ⟨58, true, (427679/1000000)⟩, ⟨25, true, (330471/1000000)⟩, ⟨457, true, (129077/1000000)⟩, ⟨136, true, (40997/250000)⟩, ⟨236, true, (165717/1000000)⟩, ⟨67, true, (139457/1000000)⟩, ⟨56, false, (70181/100000)⟩, ⟨567, true, (54597/500000)⟩, ⟨179, true, (61577/500000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 14, 15, 16, 17, 18, 19, 20, 24, 25, 26, 27, 29, 31, 33, 36, 37, 39, 41, 43, 44, 45, 49, 51, 53, 55, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 45, [63, 8, 35], ⟨149, true, (78523/250000)⟩⟩, ⟨.polynomial 18, [24, 43], ⟨578, true, (36807/250000)⟩⟩, ⟨.polynomial 19, [27], ⟨123, true, (351717/1000000)⟩⟩, ⟨.polynomial 20, [27], ⟨134, false, (684923/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [37, 38, 36, 84, 82, 64, 26], ⟨179, true, (15433/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [57, 75, 79, 36, 20, 19, 68], ⟨167, true, (6679/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [54, 68, 13, 80, 34, 10, 33], ⟨56, true, (68337/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [55, 69, 14, 81, 92, 24, 23], ⟨16, true, (100939/1000000)⟩⟩]
def state26 : List Endpoint := [⟨16, true, (100939/1000000)⟩, ⟨56, true, (68337/200000)⟩, ⟨167, true, (6679/62500)⟩, ⟨179, true, (15433/125000)⟩, ⟨134, false, (684923/1000000)⟩, ⟨123, true, (351717/1000000)⟩, ⟨578, true, (36807/250000)⟩, ⟨149, true, (78523/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [56, 70, 15, 82, 81, 37, 6], ⟨567, true, (109771/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [56, 70, 24, 82, 83, 74, 18], ⟨467, true, (19513/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [6, 19, 40, 80, 64, 63, 91], ⟨56, false, (175051/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [7, 20, 41, 81, 12, 10], ⟨469, true, (51207/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 21, 42, 82, 56, 52], ⟨169, false, (568917/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [56, 74, 76, 42, 34, 41, 98], ⟨27, true, (72963/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [57, 75, 77, 43, 19, 98, 97], ⟨37, true, (37463/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 76, 78, 44, 25, 8, 7], ⟨67, true, (4389/31250)⟩⟩]
def state27 : List Endpoint := [⟨67, true, (4389/31250)⟩, ⟨37, true, (37463/200000)⟩, ⟨27, true, (72963/500000)⟩, ⟨169, false, (568917/1000000)⟩, ⟨469, true, (51207/500000)⟩, ⟨56, false, (175051/250000)⟩, ⟨467, true, (19513/200000)⟩, ⟨567, true, (109771/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [59, 77, 79, 45, 41, 36, 13], ⟨237, true, (307531/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [60, 78, 80, 46, 86, 84, 36], ⟨378, true, (96461/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [58, 13, 26, 81, 21, 34, 44], ⟨78, true, (191469/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [59, 14, 27, 82, 60, 58], ⟨478, false, (585813/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 78, 82, 10, 25, 5, 102], ⟨36, true, (148027/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [1, 79, 83, 11, 46, 4, 97], ⟨236, true, (168129/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 80, 84, 12, 93, 36, 41], ⟨136, true, (16561/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 80, 18, 17, 47, 88, 87], ⟨457, true, (64651/500000)⟩⟩]
def state28 : List Endpoint := [⟨457, true, (64651/500000)⟩, ⟨136, true, (16561/100000)⟩, ⟨236, true, (168129/1000000)⟩, ⟨36, true, (148027/1000000)⟩, ⟨478, false, (585813/1000000)⟩, ⟨78, true, (191469/1000000)⟩, ⟨378, true, (96461/1000000)⟩, ⟨237, true, (307531/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨457, true, (64651/500000)⟩, ⟨136, true, (16561/100000)⟩, ⟨236, true, (168129/1000000)⟩, ⟨36, true, (148027/1000000)⟩, ⟨78, true, (191469/1000000)⟩, ⟨378, true, (96461/1000000)⟩, ⟨67, true, (4389/31250)⟩, ⟨27, true, (72963/500000)⟩, ⟨469, true, (51207/500000)⟩, ⟨56, false, (175051/250000)⟩, ⟨467, true, (19513/200000)⟩, ⟨567, true, (109771/1000000)⟩, ⟨167, true, (6679/62500)⟩, ⟨179, true, (15433/125000)⟩, ⟨134, false, (684923/1000000)⟩, ⟨123, true, (351717/1000000)⟩, ⟨578, true, (36807/250000)⟩, ⟨148, true, (349457/1000000)⟩, ⟨125, true, (317801/1000000)⟩, ⟨289, true, (15351/40000)⟩, ⟨479, true, (48969/500000)⟩, ⟨146, true, (134201/1000000)⟩, ⟨46, true, (104721/1000000)⟩, ⟨369, true, (13947/125000)⟩, ⟨367, true, (189/2000)⟩, ⟨178, true, (5701/40000)⟩, ⟨245, true, (7437/31250)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 5, 6, 8, 10, 12, 13, 14, 15, 18, 19, 20, 21, 22, 24, 26, 30, 32, 33, 34, 35, 36, 37, 42, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 46, [15, 41], ⟨128, true, (56481/200000)⟩⟩, ⟨.polynomial 21, [8, 72, 65], ⟨25, true, (165963/500000)⟩⟩, ⟨.polynomial 22, [5, 24, 63], ⟨34, true, (86437/250000)⟩⟩, ⟨.polynomial 23, [74, 7, 19], ⟨58, true, (431697/1000000)⟩⟩, ⟨.polynomial 24, [10, 72, 52], ⟨69, true, (20403/62500)⟩⟩, ⟨.polynomial 25, [9, 73, 51], ⟨89, true, (377469/1000000)⟩⟩, ⟨.polynomial 26, [8, 71, 67], ⟨234, true, (354129/1000000)⟩⟩, ⟨.polynomial 27, [68, 31, 17], ⟨347, true, (57013/200000)⟩⟩]
def state29 : List Endpoint := [⟨347, true, (57013/200000)⟩, ⟨234, true, (354129/1000000)⟩, ⟨89, true, (377469/1000000)⟩, ⟨69, true, (20403/62500)⟩, ⟨58, true, (431697/1000000)⟩, ⟨34, true, (86437/250000)⟩, ⟨25, true, (165963/500000)⟩, ⟨128, true, (56481/200000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 47, [69, 31, 16], ⟨349, true, (30699/100000)⟩⟩, ⟨.polynomial 28, [9, 63, 61], ⟨145, true, (157651/500000)⟩⟩, ⟨.polynomial 29, [64, 30, 23], ⟨149, true, (157201/500000)⟩⟩, ⟨.polynomial 30, [21, 64, 60], ⟨478, true, (56713/200000)⟩⟩, ⟨.polynomial 48, [65, 20, 59], ⟨489, true, (144207/500000)⟩⟩, ⟨.polynomial 31, [25, 26, 61], ⟨169, true, (5052/15625)⟩⟩, ⟨.polynomial 32, [39, 27, 60], ⟨189, true, (358989/1000000)⟩⟩, ⟨.polynomial 33, [92, 41, 13, 8, 57], ⟨24, true, (185497/1000000)⟩⟩]
def state30 : List Endpoint := [⟨24, true, (185497/1000000)⟩, ⟨189, true, (358989/1000000)⟩, ⟨169, true, (5052/15625)⟩, ⟨489, true, (144207/500000)⟩, ⟨478, true, (56713/200000)⟩, ⟨149, true, (157201/500000)⟩, ⟨145, true, (157651/500000)⟩, ⟨349, true, (30699/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 49, [9, 75, 31, 79, 30], ⟨235, true, (14143/50000)⟩⟩, ⟨.polynomial 34, [32, 77, 84, 79, 60], ⟨138, true, (54683/500000)⟩⟩, ⟨.polynomial 35, [11, 8, 84, 81, 32], ⟨245, true, (239553/1000000)⟩⟩, ⟨.polynomial 36, [12, 73, 85, 11, 33], ⟨247, true, (224727/1000000)⟩⟩, ⟨.polynomial 50, [13, 9, 86, 11, 34], ⟨249, true, (70557/200000)⟩⟩, ⟨.polynomial 54, [82, 10, 12, 42, 35], ⟨469, true, (2571/25000)⟩⟩, ⟨.polynomial 2, [98, 11, 91, 88, 59], ⟨14, true, (191/1600)⟩⟩, ⟨.polynomial 51, [99, 8, 92, 22, 60], ⟨18, true, (103633/1000000)⟩⟩]
def state31 : List Endpoint := [⟨18, true, (103633/1000000)⟩, ⟨14, true, (191/1600)⟩, ⟨469, true, (2571/25000)⟩, ⟨249, true, (70557/200000)⟩, ⟨247, true, (224727/1000000)⟩, ⟨245, true, (239553/1000000)⟩, ⟨138, true, (54683/500000)⟩, ⟨235, true, (14143/50000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 57, [91, 71, 43, 81, 51], ⟨389, true, (48103/500000)⟩⟩, ⟨.polynomial 3, [91, 96, 79, 23, 5, 97, 69], ⟨127, true, (132231/1000000)⟩⟩, ⟨.polynomial 4, [88, 97, 80, 101, 18, 98, 70], ⟨137, true, (15283/100000)⟩⟩, ⟨.polynomial 5, [81, 23, 15, 99, 44, 98, 71], ⟨178, true, (28701/200000)⟩⟩, ⟨.polynomial 55, [77, 21, 33, 93, 85, 8, 67], ⟨367, true, (95159/1000000)⟩⟩, ⟨.polynomial 53, [86, 8, 76, 22, 4, 94, 68], ⟨369, true, (7073/62500)⟩⟩, ⟨.polynomial 37, [77, 27, 24, 91, 25, 90, 66], ⟨68, true, (23261/200000)⟩⟩, ⟨.polynomial 7, [78, 93, 16, 92, 17, 91, 67], ⟨168, true, (122629/1000000)⟩⟩]
def state32 : List Endpoint := [⟨168, true, (122629/1000000)⟩, ⟨68, true, (23261/200000)⟩, ⟨369, true, (7073/62500)⟩, ⟨367, true, (95159/1000000)⟩, ⟨178, true, (28701/200000)⟩, ⟨137, true, (15283/100000)⟩, ⟨127, true, (132231/1000000)⟩, ⟨389, true, (48103/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 10, [109, 88, 107, 97, 30, 93, 74], ⟨46, true, (1049/10000)⟩⟩, ⟨.polynomial 39, [92, 98, 51, 94, 48, 89, 75], ⟨146, true, (135109/1000000)⟩⟩, ⟨.polynomial 40, [22, 85, 80, 24, 21, 86, 63], ⟨479, true, (98313/1000000)⟩⟩, ⟨.polynomial 41, [28, 3, 101, 92, 50, 88, 49], ⟨268, true, (42197/250000)⟩⟩, ⟨.polynomial 42, [13, 82, 90, 30, 106, 23, 64], ⟨47, true, (105839/1000000)⟩⟩, ⟨.polynomial 56, [30, 22, 103, 12, 52, 24, 51], ⟨289, true, (393329/1000000)⟩⟩, ⟨.polynomial 12, [41, 5, 99], ⟨34, true, (345927/1000000)⟩⟩, ⟨.polynomial 43, [2, 110, 39], ⟨45, true, (328141/1000000)⟩⟩]
def state33 : List Endpoint := [⟨45, true, (328141/1000000)⟩, ⟨34, true, (345927/1000000)⟩, ⟨289, true, (393329/1000000)⟩, ⟨47, true, (105839/1000000)⟩, ⟨268, true, (42197/250000)⟩, ⟨479, true, (98313/1000000)⟩, ⟨146, true, (135109/1000000)⟩, ⟨46, true, (1049/10000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨45, true, (328141/1000000)⟩, ⟨34, true, (345927/1000000)⟩, ⟨289, true, (393329/1000000)⟩, ⟨268, true, (42197/250000)⟩, ⟨479, true, (98313/1000000)⟩, ⟨146, true, (135109/1000000)⟩, ⟨46, true, (1049/10000)⟩, ⟨168, true, (122629/1000000)⟩, ⟨68, true, (23261/200000)⟩, ⟨369, true, (7073/62500)⟩, ⟨367, true, (95159/1000000)⟩, ⟨178, true, (28701/200000)⟩, ⟨137, true, (15283/100000)⟩, ⟨127, true, (132231/1000000)⟩, ⟨18, true, (103633/1000000)⟩, ⟨14, true, (191/1600)⟩, ⟨469, true, (2571/25000)⟩, ⟨245, true, (239553/1000000)⟩, ⟨138, true, (54683/500000)⟩, ⟨235, true, (14143/50000)⟩, ⟨24, true, (185497/1000000)⟩, ⟨169, true, (5052/15625)⟩, ⟨478, true, (56713/200000)⟩, ⟨145, true, (157651/500000)⟩, ⟨234, true, (354129/1000000)⟩, ⟨89, true, (377469/1000000)⟩, ⟨58, true, (431697/1000000)⟩, ⟨25, true, (165963/500000)⟩, ⟨457, true, (64651/500000)⟩, ⟨136, true, (16561/100000)⟩, ⟨236, true, (168129/1000000)⟩, ⟨67, true, (4389/31250)⟩, ⟨56, false, (175051/250000)⟩, ⟨567, true, (109771/1000000)⟩, ⟨179, true, (15433/125000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 26, 28, 30, 33, 34, 36, 38, 40, 41, 42, 46, 49, 51, 53, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 13, [6, 8, 61], ⟨48, true, (62841/200000)⟩⟩, ⟨.polynomial 15, [73, 14, 61], ⟨125, true, (318231/1000000)⟩⟩, ⟨.polynomial 44, [71, 11, 18], ⟨349, true, (19313/62500)⟩⟩, ⟨.polynomial 16, [8, 64, 10], ⟨148, true, (175369/500000)⟩⟩, ⟨.polynomial 45, [66, 8, 38], ⟨149, true, (314777/1000000)⟩⟩, ⟨.polynomial 18, [27, 46], ⟨578, true, (36839/250000)⟩⟩, ⟨.polynomial 19, [30], ⟨123, true, (354129/1000000)⟩⟩, ⟨.polynomial 20, [30], ⟨134, false, (342349/500000)⟩⟩]
def state34 : List Endpoint := [⟨134, false, (342349/500000)⟩, ⟨123, true, (354129/1000000)⟩, ⟨578, true, (36839/250000)⟩, ⟨149, true, (314777/1000000)⟩, ⟨148, true, (175369/500000)⟩, ⟨349, true, (19313/62500)⟩, ⟨125, true, (318231/1000000)⟩, ⟨48, true, (62841/200000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [40, 41, 39, 87, 85, 67, 29], ⟨179, true, (123591/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [60, 78, 82, 39, 22, 21, 71], ⟨167, true, (53479/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [57, 71, 13, 83, 37, 10, 36], ⟨56, true, (171633/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [58, 72, 14, 84, 95, 26, 25], ⟨16, true, (101243/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [59, 73, 15, 85, 84, 40, 6], ⟨567, true, (109943/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [59, 73, 26, 85, 86, 77, 18], ⟨467, true, (19533/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [6, 19, 43, 83, 67, 66, 94], ⟨56, false, (87463/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [7, 20, 44, 84, 12, 10], ⟨469, true, (10373/100000)⟩⟩]
def state35 : List Endpoint := [⟨469, true, (10373/100000)⟩, ⟨56, false, (87463/125000)⟩, ⟨467, true, (19533/200000)⟩, ⟨567, true, (109943/1000000)⟩, ⟨16, true, (101243/1000000)⟩, ⟨56, true, (171633/500000)⟩, ⟨167, true, (53479/500000)⟩, ⟨179, true, (123591/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 21, 45, 85, 59, 55], ⟨169, false, (284303/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [59, 77, 79, 45, 37, 44, 101], ⟨27, true, (146549/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [60, 78, 80, 46, 19, 101, 100], ⟨37, true, (37483/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 79, 81, 47, 25, 8, 7], ⟨67, true, (70469/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [62, 80, 82, 48, 44, 39, 13], ⟨237, true, (62077/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [63, 81, 83, 49, 89, 87, 39], ⟨378, true, (24169/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 13, 26, 84, 21, 36, 47], ⟨78, true, (193093/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [62, 14, 27, 85, 63, 61], ⟨478, false, (585647/1000000)⟩⟩]
def state36 : List Endpoint := [⟨478, false, (585647/1000000)⟩, ⟨78, true, (193093/1000000)⟩, ⟨378, true, (24169/250000)⟩, ⟨237, true, (62077/200000)⟩, ⟨67, true, (70469/500000)⟩, ⟨37, true, (37483/200000)⟩, ⟨27, true, (146549/1000000)⟩, ⟨169, false, (284303/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 81, 85, 10, 25, 5, 105], ⟨36, true, (148157/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [1, 82, 86, 11, 49, 4, 100], ⟨236, true, (168987/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 83, 87, 12, 96, 38, 44], ⟨136, true, (166297/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 83, 18, 17, 50, 91, 90], ⟨457, true, (129359/1000000)⟩⟩, ⟨.polynomial 46, [21, 77], ⟨128, true, (142171/500000)⟩⟩, ⟨.polynomial 21, [11, 108, 101], ⟨25, true, (332549/1000000)⟩⟩, ⟨.polynomial 22, [5, 36, 99], ⟨34, true, (346057/1000000)⟩⟩, ⟨.polynomial 23, [110, 8, 25], ⟨58, true, (433449/1000000)⟩⟩]
def state37 : List Endpoint := [⟨58, true, (433449/1000000)⟩, ⟨34, true, (346057/1000000)⟩, ⟨25, true, (332549/1000000)⟩, ⟨128, true, (142171/500000)⟩, ⟨457, true, (129359/1000000)⟩, ⟨136, true, (166297/1000000)⟩, ⟨236, true, (168987/1000000)⟩, ⟨36, true, (148157/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨58, true, (433449/1000000)⟩, ⟨34, true, (346057/1000000)⟩, ⟨25, true, (332549/1000000)⟩, ⟨128, true, (142171/500000)⟩, ⟨457, true, (129359/1000000)⟩, ⟨136, true, (166297/1000000)⟩, ⟨236, true, (168987/1000000)⟩, ⟨36, true, (148157/1000000)⟩, ⟨78, true, (193093/1000000)⟩, ⟨378, true, (24169/250000)⟩, ⟨67, true, (70469/500000)⟩, ⟨469, true, (10373/100000)⟩, ⟨56, false, (87463/125000)⟩, ⟨467, true, (19533/200000)⟩, ⟨567, true, (109943/1000000)⟩, ⟨167, true, (53479/500000)⟩, ⟨179, true, (123591/1000000)⟩, ⟨134, false, (342349/500000)⟩, ⟨123, true, (354129/1000000)⟩, ⟨148, true, (175369/500000)⟩, ⟨125, true, (318231/1000000)⟩, ⟨289, true, (393329/1000000)⟩, ⟨479, true, (98313/1000000)⟩, ⟨146, true, (135109/1000000)⟩, ⟨369, true, (7073/62500)⟩, ⟨367, true, (95159/1000000)⟩, ⟨178, true, (28701/200000)⟩, ⟨14, true, (191/1600)⟩, ⟨245, true, (239553/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 12, 16, 17, 18, 19, 22, 23, 24, 25, 28, 30, 34, 36, 37, 41, 42, 43, 47, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 24, [10, 70, 50], ⟨69, true, (163469/500000)⟩⟩, ⟨.polynomial 25, [9, 71, 49], ⟨89, true, (379093/1000000)⟩⟩, ⟨.polynomial 26, [8, 69, 65], ⟨234, true, (354987/1000000)⟩⟩, ⟨.polynomial 27, [66, 28, 16], ⟨347, true, (4466/15625)⟩⟩, ⟨.polynomial 47, [67, 28, 15], ⟨349, true, (154949/500000)⟩⟩, ⟨.polynomial 28, [9, 61, 59], ⟨145, true, (315359/1000000)⟩⟩, ⟨.polynomial 29, [62, 28, 22], ⟨149, true, (39363/125000)⟩⟩, ⟨.polynomial 30, [20, 62, 58], ⟨478, true, (56733/200000)⟩⟩]
def state38 : List Endpoint := [⟨478, true, (56733/200000)⟩, ⟨149, true, (39363/125000)⟩, ⟨145, true, (315359/1000000)⟩, ⟨349, true, (154949/500000)⟩, ⟨347, true, (4466/15625)⟩, ⟨234, true, (354987/1000000)⟩, ⟨89, true, (379093/1000000)⟩, ⟨69, true, (163469/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 48, [63, 19, 57], ⟨489, true, (28973/100000)⟩⟩, ⟨.polynomial 31, [24, 25, 59], ⟨169, true, (323549/1000000)⟩⟩, ⟨.polynomial 32, [36, 26, 58], ⟨189, true, (11253/31250)⟩⟩, ⟨.polynomial 33, [89, 39, 13, 8, 55], ⟨24, true, (93181/500000)⟩⟩, ⟨.polynomial 49, [9, 73, 30, 77, 29], ⟨235, true, (3549/12500)⟩⟩, ⟨.polynomial 34, [31, 75, 82, 77, 58], ⟨138, true, (54853/500000)⟩⟩, ⟨.polynomial 35, [11, 8, 82, 79, 31], ⟨245, true, (30007/125000)⟩⟩, ⟨.polynomial 36, [12, 71, 83, 11, 32], ⟨247, true, (225387/1000000)⟩⟩]
def state39 : List Endpoint := [⟨247, true, (225387/1000000)⟩, ⟨245, true, (30007/125000)⟩, ⟨138, true, (54853/500000)⟩, ⟨235, true, (3549/12500)⟩, ⟨24, true, (93181/500000)⟩, ⟨189, true, (11253/31250)⟩, ⟨169, true, (323549/1000000)⟩, ⟨489, true, (28973/100000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 50, [13, 9, 84, 11, 33], ⟨249, true, (177679/500000)⟩⟩, ⟨.polynomial 54, [80, 10, 12, 40, 34], ⟨469, true, (103923/1000000)⟩⟩, ⟨.polynomial 58, [95, 82, 45, 36, 60], ⟨13, true, (93263/1000000)⟩⟩, ⟨.polynomial 2, [96, 12, 90, 87, 58], ⟨14, true, (3733/31250)⟩⟩, ⟨.polynomial 51, [97, 9, 91, 23, 59], ⟨18, true, (833/8000)⟩⟩, ⟨.polynomial 57, [90, 70, 42, 80, 50], ⟨389, true, (49067/500000)⟩⟩, ⟨.polynomial 3, [90, 95, 78, 24, 6, 96, 68], ⟨127, true, (33101/250000)⟩⟩, ⟨.polynomial 4, [87, 96, 79, 99, 19, 97, 69], ⟨137, true, (38233/250000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (38233/250000)⟩, ⟨127, true, (33101/250000)⟩, ⟨389, true, (49067/500000)⟩, ⟨18, true, (833/8000)⟩, ⟨14, true, (3733/31250)⟩, ⟨13, true, (93263/1000000)⟩, ⟨469, true, (103923/1000000)⟩, ⟨249, true, (177679/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 5, [80, 24, 16, 98, 43, 97, 70], ⟨178, true, (143927/1000000)⟩⟩, ⟨.polynomial 55, [76, 22, 34, 92, 84, 9, 66], ⟨367, true, (23851/250000)⟩⟩, ⟨.polynomial 53, [85, 9, 75, 23, 4, 93, 67], ⟨369, true, (113923/1000000)⟩⟩, ⟨.polynomial 37, [76, 28, 25, 90, 26, 89, 65], ⟨68, true, (58287/500000)⟩⟩, ⟨.polynomial 7, [77, 92, 17, 91, 18, 90, 66], ⟨168, true, (15347/125000)⟩⟩, ⟨.polynomial 10, [107, 87, 105, 96, 31, 92, 73], ⟨46, true, (104977/1000000)⟩⟩, ⟨.polynomial 39, [91, 97, 50, 93, 48, 88, 74], ⟨146, true, (6773/50000)⟩⟩, ⟨.polynomial 40, [23, 84, 79, 25, 22, 85, 62], ⟨479, true, (24619/250000)⟩⟩]
def state41 : List Endpoint := [⟨479, true, (24619/250000)⟩, ⟨146, true, (6773/50000)⟩, ⟨46, true, (104977/1000000)⟩, ⟨168, true, (15347/125000)⟩, ⟨68, true, (58287/500000)⟩, ⟨369, true, (113923/1000000)⟩, ⟨367, true, (23851/250000)⟩, ⟨178, true, (143927/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [29, 3, 100, 91, 50, 87, 49], ⟨268, true, (169401/1000000)⟩⟩, ⟨.polynomial 42, [13, 81, 89, 31, 105, 24, 63], ⟨47, true, (53123/500000)⟩⟩, ⟨.polynomial 56, [31, 23, 102, 12, 52, 25, 51], ⟨289, true, (397373/1000000)⟩⟩, ⟨.polynomial 12, [42, 5, 98], ⟨34, true, (173067/500000)⟩⟩, ⟨.polynomial 43, [2, 109, 40], ⟨45, true, (65721/200000)⟩⟩, ⟨.polynomial 13, [7, 9, 92], ⟨48, true, (314551/1000000)⟩⟩, ⟨.polynomial 15, [104, 15, 92], ⟨125, true, (79601/250000)⟩⟩, ⟨.polynomial 44, [102, 12, 21], ⟨349, true, (155423/500000)⟩⟩]
def state42 : List Endpoint := [⟨349, true, (155423/500000)⟩, ⟨125, true, (79601/250000)⟩, ⟨48, true, (314551/1000000)⟩, ⟨45, true, (65721/200000)⟩, ⟨34, true, (173067/500000)⟩, ⟨289, true, (397373/1000000)⟩, ⟨47, true, (53123/500000)⟩, ⟨268, true, (169401/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨349, true, (155423/500000)⟩, ⟨125, true, (79601/250000)⟩, ⟨48, true, (314551/1000000)⟩, ⟨45, true, (65721/200000)⟩, ⟨34, true, (173067/500000)⟩, ⟨289, true, (397373/1000000)⟩, ⟨268, true, (169401/1000000)⟩, ⟨479, true, (24619/250000)⟩, ⟨146, true, (6773/50000)⟩, ⟨46, true, (104977/1000000)⟩, ⟨168, true, (15347/125000)⟩, ⟨369, true, (113923/1000000)⟩, ⟨367, true, (23851/250000)⟩, ⟨178, true, (143927/1000000)⟩, ⟨137, true, (38233/250000)⟩, ⟨127, true, (33101/250000)⟩, ⟨18, true, (833/8000)⟩, ⟨14, true, (3733/31250)⟩, ⟨13, true, (93263/1000000)⟩, ⟨245, true, (30007/125000)⟩, ⟨138, true, (54853/500000)⟩, ⟨235, true, (3549/12500)⟩, ⟨24, true, (93181/500000)⟩, ⟨169, true, (323549/1000000)⟩, ⟨478, true, (56733/200000)⟩, ⟨145, true, (315359/1000000)⟩, ⟨234, true, (354987/1000000)⟩, ⟨89, true, (379093/1000000)⟩, ⟨58, true, (433449/1000000)⟩, ⟨25, true, (332549/1000000)⟩, ⟨457, true, (129359/1000000)⟩, ⟨136, true, (166297/1000000)⟩, ⟨236, true, (168987/1000000)⟩, ⟨67, true, (70469/500000)⟩, ⟨56, false, (87463/125000)⟩, ⟨567, true, (109943/1000000)⟩, ⟨179, true, (123591/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 25, 26, 27, 28, 30, 32, 34, 37, 38, 40, 42, 44, 45, 46, 50, 52, 54, 56, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 16, [8, 63, 10], ⟨148, true, (87809/250000)⟩⟩, ⟨.polynomial 45, [65, 8, 37], ⟨149, true, (315067/1000000)⟩⟩, ⟨.polynomial 18, [26, 45], ⟨578, true, (9213/62500)⟩⟩, ⟨.polynomial 19, [29], ⟨123, true, (354987/1000000)⟩⟩, ⟨.polynomial 20, [29], ⟨134, false, (684641/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [39, 40, 38, 86, 84, 66, 28], ⟨179, true, (123643/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [59, 77, 81, 38, 21, 20, 70], ⟨167, true, (106997/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [56, 70, 13, 82, 36, 10, 35], ⟨56, true, (171967/500000)⟩⟩]
def state43 : List Endpoint := [⟨56, true, (171967/500000)⟩, ⟨167, true, (106997/1000000)⟩, ⟨179, true, (123643/1000000)⟩, ⟨134, false, (684641/1000000)⟩, ⟨123, true, (354987/1000000)⟩, ⟨578, true, (9213/62500)⟩, ⟨149, true, (315067/1000000)⟩, ⟨148, true, (87809/250000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [57, 71, 14, 83, 93, 25, 24], ⟨16, true, (50679/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [58, 72, 15, 84, 83, 39, 6], ⟨567, true, (109999/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [58, 72, 25, 84, 85, 76, 18], ⟨467, true, (12213/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [6, 19, 42, 82, 66, 65, 93], ⟨56, false, (349751/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [7, 20, 43, 83, 12, 10], ⟨469, true, (1043/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 21, 44, 84, 58, 54], ⟨169, false, (568481/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [58, 76, 78, 44, 36, 43, 99], ⟨27, true, (14679/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [59, 77, 79, 45, 19, 99, 33], ⟨37, true, (187627/1000000)⟩⟩]
def state44 : List Endpoint := [⟨37, true, (187627/1000000)⟩, ⟨27, true, (14679/100000)⟩, ⟨169, false, (568481/1000000)⟩, ⟨469, true, (1043/10000)⟩, ⟨56, false, (349751/500000)⟩, ⟨467, true, (12213/125000)⟩, ⟨567, true, (109999/1000000)⟩, ⟨16, true, (50679/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 78, 80, 46, 25, 8, 7], ⟨67, true, (141137/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [61, 79, 81, 47, 43, 38, 13], ⟨237, true, (155687/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [62, 80, 82, 48, 88, 86, 38], ⟨378, true, (48377/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [60, 13, 26, 83, 21, 35, 46], ⟨78, true, (38751/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [61, 14, 27, 84, 62, 60], ⟨478, false, (585579/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 80, 84, 10, 25, 5, 104], ⟨36, true, (14823/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [1, 81, 85, 11, 48, 4, 99], ⟨236, true, (169289/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 82, 86, 12, 95, 37, 43], ⟨136, true, (20819/125000)⟩⟩]
def state45 : List Endpoint := [⟨136, true, (20819/125000)⟩, ⟨236, true, (169289/1000000)⟩, ⟨36, true, (14823/100000)⟩, ⟨478, false, (585579/1000000)⟩, ⟨78, true, (38751/200000)⟩, ⟨378, true, (48377/500000)⟩, ⟨237, true, (155687/500000)⟩, ⟨67, true, (141137/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨136, true, (20819/125000)⟩, ⟨236, true, (169289/1000000)⟩, ⟨36, true, (14823/100000)⟩, ⟨78, true, (38751/200000)⟩, ⟨378, true, (48377/500000)⟩, ⟨67, true, (141137/1000000)⟩, ⟨27, true, (14679/100000)⟩, ⟨169, false, (568481/1000000)⟩, ⟨469, true, (1043/10000)⟩, ⟨56, false, (349751/500000)⟩, ⟨467, true, (12213/125000)⟩, ⟨567, true, (109999/1000000)⟩, ⟨167, true, (106997/1000000)⟩, ⟨179, true, (123643/1000000)⟩, ⟨134, false, (684641/1000000)⟩, ⟨123, true, (354987/1000000)⟩, ⟨578, true, (9213/62500)⟩, ⟨148, true, (87809/250000)⟩, ⟨125, true, (79601/250000)⟩, ⟨289, true, (397373/1000000)⟩, ⟨479, true, (24619/250000)⟩, ⟨146, true, (6773/50000)⟩, ⟨46, true, (104977/1000000)⟩, ⟨369, true, (113923/1000000)⟩, ⟨367, true, (23851/250000)⟩, ⟨178, true, (143927/1000000)⟩, ⟨14, true, (3733/31250)⟩, ⟨245, true, (30007/125000)⟩, ⟨145, true, (315359/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 4, 5, 7, 9, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 23, 25, 29, 31, 32, 33, 35, 36, 37, 41, 43, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 50, 13, 12, 28, 58, 57], ⟨457, true, (4043/31250)⟩⟩, ⟨.polynomial 46, [16, 44], ⟨128, true, (28503/100000)⟩⟩, ⟨.polynomial 21, [8, 74, 67], ⟨25, true, (33279/100000)⟩⟩, ⟨.polynomial 22, [5, 25, 65], ⟨34, true, (346207/1000000)⟩⟩, ⟨.polynomial 23, [76, 7, 20], ⟨58, true, (434163/1000000)⟩⟩, ⟨.polynomial 24, [10, 74, 55], ⟨69, true, (327137/1000000)⟩⟩, ⟨.polynomial 25, [9, 75, 54], ⟨89, true, (75951/200000)⟩⟩, ⟨.polynomial 26, [8, 73, 69], ⟨234, true, (355289/1000000)⟩⟩]
def state46 : List Endpoint := [⟨234, true, (355289/1000000)⟩, ⟨89, true, (75951/200000)⟩, ⟨69, true, (327137/1000000)⟩, ⟨58, true, (434163/1000000)⟩, ⟨34, true, (346207/1000000)⟩, ⟨25, true, (33279/100000)⟩, ⟨128, true, (28503/100000)⟩, ⟨457, true, (4043/31250)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 27, [70, 32, 18], ⟨347, true, (71527/250000)⟩⟩, ⟨.polynomial 47, [71, 32, 17], ⟨349, true, (311223/1000000)⟩⟩, ⟨.polynomial 28, [9, 66, 64], ⟨145, true, (19711/62500)⟩⟩, ⟨.polynomial 29, [67, 31, 24], ⟨149, true, (315119/1000000)⟩⟩, ⟨.polynomial 30, [22, 67, 63], ⟨478, true, (35463/125000)⟩⟩, ⟨.polynomial 48, [68, 21, 62], ⟨489, true, (2903/10000)⟩⟩, ⟨.polynomial 31, [26, 27, 64], ⟨169, true, (8091/25000)⟩⟩, ⟨.polynomial 32, [40, 28, 63], ⟨189, true, (36057/100000)⟩⟩]
def state47 : List Endpoint := [⟨189, true, (36057/100000)⟩, ⟨169, true, (8091/25000)⟩, ⟨489, true, (2903/10000)⟩, ⟨478, true, (35463/125000)⟩, ⟨149, true, (315119/1000000)⟩, ⟨145, true, (19711/62500)⟩, ⟨349, true, (311223/1000000)⟩, ⟨347, true, (71527/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 33, [93, 43, 13, 8, 60], ⟨24, true, (11667/62500)⟩⟩, ⟨.polynomial 49, [9, 77, 32, 81, 31], ⟨235, true, (142143/500000)⟩⟩, ⟨.polynomial 34, [33, 79, 86, 81, 63], ⟨138, true, (109827/1000000)⟩⟩, ⟨.polynomial 35, [11, 8, 86, 83, 33], ⟨245, true, (7507/31250)⟩⟩, ⟨.polynomial 36, [12, 76, 87, 11, 34], ⟨247, true, (225623/1000000)⟩⟩, ⟨.polynomial 50, [13, 9, 88, 11, 35], ⟨249, true, (356459/1000000)⟩⟩, ⟨.polynomial 54, [84, 10, 12, 43, 36], ⟨469, true, (52191/500000)⟩⟩, ⟨.polynomial 58, [99, 86, 49, 38, 65], ⟨13, true, (93413/1000000)⟩⟩]
def state48 : List Endpoint := [⟨13, true, (93413/1000000)⟩, ⟨469, true, (52191/500000)⟩, ⟨249, true, (356459/1000000)⟩, ⟨247, true, (225623/1000000)⟩, ⟨245, true, (7507/31250)⟩, ⟨138, true, (109827/1000000)⟩, ⟨235, true, (142143/500000)⟩, ⟨24, true, (11667/62500)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 2, [100, 12, 94, 91, 63], ⟨14, true, (119491/1000000)⟩⟩, ⟨.polynomial 51, [101, 9, 95, 23, 64], ⟨18, true, (104313/1000000)⟩⟩, ⟨.polynomial 57, [94, 75, 45, 85, 55], ⟨389, true, (1979/20000)⟩⟩, ⟨.polynomial 3, [94, 99, 83, 24, 6, 100, 73], ⟨127, true, (33117/250000)⟩⟩, ⟨.polynomial 4, [91, 100, 84, 103, 19, 101, 74], ⟨137, true, (15297/100000)⟩⟩, ⟨.polynomial 5, [85, 24, 16, 102, 46, 101, 75], ⟨178, true, (4503/31250)⟩⟩, ⟨.polynomial 55, [81, 22, 34, 96, 89, 9, 71], ⟨367, true, (9549/100000)⟩⟩, ⟨.polynomial 53, [90, 9, 80, 23, 4, 97, 72], ⟨369, true, (28559/250000)⟩⟩]
def state49 : List Endpoint := [⟨369, true, (28559/250000)⟩, ⟨367, true, (9549/100000)⟩, ⟨178, true, (4503/31250)⟩, ⟨137, true, (15297/100000)⟩, ⟨127, true, (33117/250000)⟩, ⟨389, true, (1979/20000)⟩, ⟨18, true, (104313/1000000)⟩, ⟨14, true, (119491/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 37, [81, 28, 25, 94, 26, 93, 70], ⟨68, true, (58343/500000)⟩⟩, ⟨.polynomial 7, [82, 96, 17, 95, 18, 94, 71], ⟨168, true, (122839/1000000)⟩⟩, ⟨.polynomial 10, [111, 92, 109, 100, 31, 96, 78], ⟨46, true, (105007/1000000)⟩⟩, ⟨.polynomial 39, [95, 101, 53, 97, 50, 93, 79], ⟨146, true, (33897/250000)⟩⟩, ⟨.polynomial 40, [23, 89, 84, 25, 22, 90, 67], ⟨479, true, (19709/200000)⟩⟩, ⟨.polynomial 41, [29, 3, 104, 96, 52, 92, 51], ⟨268, true, (84809/500000)⟩⟩, ⟨.polynomial 42, [13, 86, 94, 31, 109, 24, 68], ⟨47, true, (106417/1000000)⟩⟩, ⟨.polynomial 56, [31, 23, 106, 12, 54, 25, 53], ⟨289, true, (6234/15625)⟩⟩]
def state50 : List Endpoint := [⟨289, true, (6234/15625)⟩, ⟨47, true, (106417/1000000)⟩, ⟨268, true, (84809/500000)⟩, ⟨479, true, (19709/200000)⟩, ⟨146, true, (33897/250000)⟩, ⟨46, true, (105007/1000000)⟩, ⟨168, true, (122839/1000000)⟩, ⟨68, true, (58343/500000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨289, true, (6234/15625)⟩, ⟨47, true, (106417/1000000)⟩, ⟨268, true, (84809/500000)⟩, ⟨479, true, (19709/200000)⟩, ⟨146, true, (33897/250000)⟩, ⟨46, true, (105007/1000000)⟩, ⟨168, true, (122839/1000000)⟩, ⟨68, true, (58343/500000)⟩, ⟨369, true, (28559/250000)⟩, ⟨367, true, (9549/100000)⟩, ⟨178, true, (4503/31250)⟩, ⟨137, true, (15297/100000)⟩, ⟨127, true, (33117/250000)⟩, ⟨389, true, (1979/20000)⟩, ⟨18, true, (104313/1000000)⟩, ⟨14, true, (119491/1000000)⟩, ⟨13, true, (93413/1000000)⟩, ⟨469, true, (52191/500000)⟩, ⟨245, true, (7507/31250)⟩, ⟨138, true, (109827/1000000)⟩, ⟨235, true, (142143/500000)⟩, ⟨24, true, (11667/62500)⟩, ⟨169, true, (8091/25000)⟩, ⟨478, true, (35463/125000)⟩, ⟨145, true, (19711/62500)⟩, ⟨234, true, (355289/1000000)⟩, ⟨89, true, (75951/200000)⟩, ⟨58, true, (434163/1000000)⟩, ⟨25, true, (33279/100000)⟩, ⟨457, true, (4043/31250)⟩, ⟨136, true, (20819/125000)⟩, ⟨236, true, (169289/1000000)⟩, ⟨36, true, (14823/100000)⟩, ⟨67, true, (141137/1000000)⟩, ⟨56, false, (349751/500000)⟩, ⟨567, true, (109999/1000000)⟩, ⟨179, true, (123643/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 25, 27, 29, 32, 33, 35, 37, 39, 40, 41, 42, 45, 49, 51, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 12, [32, 5, 70], ⟨34, true, (346237/1000000)⟩⟩, ⟨.polynomial 43, [2, 81, 30], ⟨45, true, (328793/1000000)⟩⟩, ⟨.polynomial 13, [7, 9, 65], ⟨48, true, (314693/1000000)⟩⟩, ⟨.polynomial 15, [76, 15, 65], ⟨125, true, (79617/250000)⟩⟩, ⟨.polynomial 44, [74, 12, 21], ⟨349, true, (155809/500000)⟩⟩, ⟨.polynomial 16, [9, 68, 11], ⟨148, true, (351427/1000000)⟩⟩, ⟨.polynomial 45, [70, 9, 42], ⟨149, true, (78797/250000)⟩⟩, ⟨.polynomial 18, [30, 50], ⟨578, true, (147429/1000000)⟩⟩]
def state51 : List Endpoint := [⟨578, true, (147429/1000000)⟩, ⟨149, true, (78797/250000)⟩, ⟨148, true, (351427/1000000)⟩, ⟨349, true, (155809/500000)⟩, ⟨125, true, (79617/250000)⟩, ⟨48, true, (314693/1000000)⟩, ⟨45, true, (328793/1000000)⟩, ⟨34, true, (346237/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 19, [33], ⟨123, true, (355289/1000000)⟩⟩, ⟨.polynomial 20, [33], ⟨134, false, (42789/62500)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [44, 45, 43, 90, 88, 71, 32], ⟨179, true, (123663/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [64, 81, 85, 42, 23, 22, 75], ⟨167, true, (107011/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [61, 75, 14, 86, 40, 10, 39], ⟨56, true, (86051/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [62, 76, 15, 87, 97, 28, 27], ⟨16, true, (50701/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [63, 77, 16, 88, 87, 43, 6], ⟨567, true, (55009/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [63, 77, 27, 88, 89, 81, 19], ⟨467, true, (48859/500000)⟩⟩]
def state52 : List Endpoint := [⟨467, true, (48859/500000)⟩, ⟨567, true, (55009/500000)⟩, ⟨16, true, (50701/500000)⟩, ⟨56, true, (86051/250000)⟩, ⟨167, true, (107011/1000000)⟩, ⟨179, true, (123663/1000000)⟩, ⟨134, false, (42789/62500)⟩, ⟨123, true, (355289/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [6, 20, 46, 86, 71, 70, 97], ⟨56, false, (174857/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [7, 21, 47, 87, 12, 10], ⟨469, true, (10453/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 22, 48, 88, 63, 59], ⟨169, false, (113687/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [63, 81, 83, 48, 40, 47, 103], ⟨27, true, (146879/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [64, 82, 84, 49, 19, 103, 36], ⟨37, true, (37549/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 83, 85, 50, 26, 8, 7], ⟨67, true, (28243/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [66, 84, 86, 51, 47, 42, 13], ⟨237, true, (155859/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [64, 12, 26, 87, 20, 37, 49], ⟨78, true, (194017/1000000)⟩⟩]
def state53 : List Endpoint := [⟨78, true, (194017/1000000)⟩, ⟨237, true, (155859/500000)⟩, ⟨67, true, (28243/200000)⟩, ⟨37, true, (37549/200000)⟩, ⟨27, true, (146879/1000000)⟩, ⟨169, false, (113687/200000)⟩, ⟨469, true, (10453/100000)⟩, ⟨56, false, (174857/250000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [65, 13, 27, 88, 66, 64], ⟨478, false, (36597/62500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 84, 88, 9, 24, 4, 107], ⟨36, true, (37067/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [1, 85, 89, 10, 51, 3, 102], ⟨236, true, (33879/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 86, 90, 11, 98, 38, 46], ⟨136, true, (166643/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [9, 86, 17, 16, 47, 95, 41], ⟨378, true, (96873/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 87, 18, 17, 53, 95, 94], ⟨457, true, (64691/500000)⟩⟩, ⟨.polynomial 46, [21, 81], ⟨128, true, (285273/1000000)⟩⟩, ⟨.polynomial 21, [11, 111, 104], ⟨25, true, (332879/1000000)⟩⟩]
def state54 : List Endpoint := [⟨25, true, (332879/1000000)⟩, ⟨128, true, (285273/1000000)⟩, ⟨457, true, (64691/500000)⟩, ⟨378, true, (96873/1000000)⟩, ⟨136, true, (166643/1000000)⟩, ⟨236, true, (33879/200000)⟩, ⟨36, true, (37067/250000)⟩, ⟨478, false, (36597/62500)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨25, true, (332879/1000000)⟩, ⟨128, true, (285273/1000000)⟩, ⟨457, true, (64691/500000)⟩, ⟨378, true, (96873/1000000)⟩, ⟨136, true, (166643/1000000)⟩, ⟨236, true, (33879/200000)⟩, ⟨36, true, (37067/250000)⟩, ⟨78, true, (194017/1000000)⟩, ⟨67, true, (28243/200000)⟩, ⟨469, true, (10453/100000)⟩, ⟨56, false, (174857/250000)⟩, ⟨467, true, (48859/500000)⟩, ⟨567, true, (55009/500000)⟩, ⟨167, true, (107011/1000000)⟩, ⟨179, true, (123663/1000000)⟩, ⟨134, false, (42789/62500)⟩, ⟨123, true, (355289/1000000)⟩, ⟨578, true, (147429/1000000)⟩, ⟨148, true, (351427/1000000)⟩, ⟨125, true, (79617/250000)⟩, ⟨289, true, (6234/15625)⟩, ⟨479, true, (19709/200000)⟩, ⟨146, true, (33897/250000)⟩, ⟨46, true, (105007/1000000)⟩, ⟨369, true, (28559/250000)⟩, ⟨367, true, (9549/100000)⟩, ⟨178, true, (4503/31250)⟩, ⟨14, true, (119491/1000000)⟩, ⟨245, true, (7507/31250)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 8, 10, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 28, 32, 35, 36, 37, 40, 41, 42, 47, 50, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 22, [6, 23, 62], ⟨34, true, (13851/40000)⟩⟩, ⟨.polynomial 23, [73, 8, 18], ⟨58, true, (217223/500000)⟩⟩, ⟨.polynomial 24, [10, 71, 52], ⟨69, true, (65443/200000)⟩⟩, ⟨.polynomial 25, [10, 72, 51], ⟨89, true, (380017/1000000)⟩⟩, ⟨.polynomial 26, [9, 70, 66], ⟨234, true, (71079/200000)⟩⟩, ⟨.polynomial 27, [67, 30, 16], ⟨347, true, (4472/15625)⟩⟩, ⟨.polynomial 47, [68, 30, 15], ⟨349, true, (155883/500000)⟩⟩, ⟨.polynomial 28, [9, 63, 61], ⟨145, true, (157691/500000)⟩⟩]
def state55 : List Endpoint := [⟨145, true, (157691/500000)⟩, ⟨349, true, (155883/500000)⟩, ⟨347, true, (4472/15625)⟩, ⟨234, true, (71079/200000)⟩, ⟨89, true, (380017/1000000)⟩, ⟨69, true, (65443/200000)⟩, ⟨58, true, (217223/500000)⟩, ⟨34, true, (13851/40000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 29, [64, 29, 22], ⟨149, true, (39401/125000)⟩⟩, ⟨.polynomial 30, [20, 64, 60], ⟨478, true, (141859/500000)⟩⟩, ⟨.polynomial 48, [65, 19, 59], ⟨489, true, (29053/100000)⟩⟩, ⟨.polynomial 31, [24, 25, 61], ⟨169, true, (161837/500000)⟩⟩, ⟨.polynomial 32, [38, 26, 60], ⟨189, true, (360759/1000000)⟩⟩, ⟨.polynomial 33, [90, 41, 13, 8, 57], ⟨24, true, (186781/1000000)⟩⟩, ⟨.polynomial 49, [9, 74, 30, 78, 29], ⟨235, true, (284413/1000000)⟩⟩, ⟨.polynomial 34, [31, 76, 83, 78, 60], ⟨138, true, (109869/1000000)⟩⟩]
def state56 : List Endpoint := [⟨138, true, (109869/1000000)⟩, ⟨235, true, (284413/1000000)⟩, ⟨24, true, (186781/1000000)⟩, ⟨189, true, (360759/1000000)⟩, ⟨169, true, (161837/500000)⟩, ⟨489, true, (29053/100000)⟩, ⟨478, true, (141859/500000)⟩, ⟨149, true, (39401/125000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 35, [11, 8, 83, 80, 31], ⟨245, true, (120141/500000)⟩⟩, ⟨.polynomial 36, [12, 73, 84, 11, 32], ⟨247, true, (45141/200000)⟩⟩, ⟨.polynomial 50, [13, 9, 85, 11, 33], ⟨249, true, (3569/10000)⟩⟩, ⟨.polynomial 54, [81, 10, 12, 41, 34], ⟨469, true, (52281/500000)⟩⟩, ⟨.polynomial 58, [96, 83, 47, 36, 62], ⟨13, true, (23367/250000)⟩⟩, ⟨.polynomial 2, [97, 12, 91, 88, 60], ⟨14, true, (23901/200000)⟩⟩, ⟨.polynomial 51, [98, 9, 92, 23, 61], ⟨18, true, (104383/1000000)⟩⟩, ⟨.polynomial 57, [91, 72, 43, 82, 52], ⟨389, true, (99273/1000000)⟩⟩]
def state57 : List Endpoint := [⟨389, true, (99273/1000000)⟩, ⟨18, true, (104383/1000000)⟩, ⟨14, true, (23901/200000)⟩, ⟨13, true, (23367/250000)⟩, ⟨469, true, (52281/500000)⟩, ⟨249, true, (3569/10000)⟩, ⟨247, true, (45141/200000)⟩, ⟨245, true, (120141/500000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 3, [91, 96, 80, 24, 6, 97, 70], ⟨127, true, (132491/1000000)⟩⟩, ⟨.polynomial 4, [88, 97, 81, 100, 19, 98, 71], ⟨137, true, (19123/125000)⟩⟩, ⟨.polynomial 5, [82, 24, 16, 99, 44, 98, 72], ⟨178, true, (72081/500000)⟩⟩, ⟨.polynomial 55, [78, 22, 30, 93, 86, 9, 68], ⟨367, true, (47767/500000)⟩⟩, ⟨.polynomial 53, [87, 9, 77, 23, 4, 94, 69], ⟨369, true, (114359/1000000)⟩⟩, ⟨.polynomial 37, [78, 28, 25, 91, 26, 90, 67], ⟨68, true, (116731/1000000)⟩⟩, ⟨.polynomial 7, [79, 93, 17, 92, 18, 91, 68], ⟨168, true, (122863/1000000)⟩⟩, ⟨.polynomial 10, [108, 89, 106, 97, 31, 93, 75], ⟨46, true, (52509/500000)⟩⟩]
def state58 : List Endpoint := [⟨46, true, (52509/500000)⟩, ⟨168, true, (122863/1000000)⟩, ⟨68, true, (116731/1000000)⟩, ⟨369, true, (114359/1000000)⟩, ⟨367, true, (47767/500000)⟩, ⟨178, true, (72081/500000)⟩, ⟨137, true, (19123/125000)⟩, ⟨127, true, (132491/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 39, [92, 98, 51, 94, 48, 90, 76], ⟨146, true, (135633/1000000)⟩⟩, ⟨.polynomial 40, [23, 86, 81, 25, 22, 87, 64], ⟨479, true, (98573/1000000)⟩⟩, ⟨.polynomial 41, [29, 3, 101, 93, 50, 89, 49], ⟨268, true, (33939/200000)⟩⟩, ⟨.polynomial 42, [13, 83, 91, 31, 106, 24, 65], ⟨47, true, (21297/200000)⟩⟩, ⟨.polynomial 56, [31, 23, 103, 12, 52, 25, 51], ⟨289, true, (399587/1000000)⟩⟩, ⟨.polynomial 12, [43, 5, 99], ⟨34, true, (173143/500000)⟩⟩, ⟨.polynomial 43, [2, 110, 40], ⟨45, true, (328867/1000000)⟩⟩, ⟨.polynomial 13, [7, 9, 94], ⟨48, true, (314749/1000000)⟩⟩]
def state59 : List Endpoint := [⟨48, true, (314749/1000000)⟩, ⟨45, true, (328867/1000000)⟩, ⟨34, true, (173143/500000)⟩, ⟨289, true, (399587/1000000)⟩, ⟨47, true, (21297/200000)⟩, ⟨268, true, (33939/200000)⟩, ⟨479, true, (98573/1000000)⟩, ⟨146, true, (135633/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨48, true, (314749/1000000)⟩, ⟨45, true, (328867/1000000)⟩, ⟨34, true, (173143/500000)⟩, ⟨289, true, (399587/1000000)⟩, ⟨268, true, (33939/200000)⟩, ⟨479, true, (98573/1000000)⟩, ⟨146, true, (135633/1000000)⟩, ⟨46, true, (52509/500000)⟩, ⟨168, true, (122863/1000000)⟩, ⟨369, true, (114359/1000000)⟩, ⟨367, true, (47767/500000)⟩, ⟨178, true, (72081/500000)⟩, ⟨137, true, (19123/125000)⟩, ⟨127, true, (132491/1000000)⟩, ⟨389, true, (99273/1000000)⟩, ⟨18, true, (104383/1000000)⟩, ⟨14, true, (23901/200000)⟩, ⟨13, true, (23367/250000)⟩, ⟨469, true, (52281/500000)⟩, ⟨245, true, (120141/500000)⟩, ⟨138, true, (109869/1000000)⟩, ⟨235, true, (284413/1000000)⟩, ⟨24, true, (186781/1000000)⟩, ⟨169, true, (161837/500000)⟩, ⟨478, true, (141859/500000)⟩, ⟨145, true, (157691/500000)⟩, ⟨234, true, (71079/200000)⟩, ⟨89, true, (380017/1000000)⟩, ⟨58, true, (217223/500000)⟩, ⟨25, true, (332879/1000000)⟩, ⟨457, true, (64691/500000)⟩, ⟨136, true, (166643/1000000)⟩, ⟨236, true, (33879/200000)⟩, ⟨67, true, (28243/200000)⟩, ⟨56, false, (174857/250000)⟩, ⟨567, true, (55009/500000)⟩, ⟨179, true, (123663/1000000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26, 28, 30, 32, 35, 36, 38, 40, 42, 44, 45, 48, 50, 52, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 15, [73, 13, 62], ⟨125, true, (318491/1000000)⟩⟩, ⟨.polynomial 44, [71, 10, 19], ⟨349, true, (311921/1000000)⟩⟩, ⟨.polynomial 16, [8, 65, 10], ⟨148, true, (43937/125000)⟩⟩, ⟨.polynomial 45, [67, 8, 39], ⟨149, true, (78809/250000)⟩⟩, ⟨.polynomial 18, [28, 47], ⟨578, true, (36859/250000)⟩⟩, ⟨.polynomial 19, [31], ⟨123, true, (71079/200000)⟩⟩, ⟨.polynomial 20, [31], ⟨134, false, (342309/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [41, 42, 40, 87, 85, 68, 30], ⟨179, true, (123671/1000000)⟩⟩]
def state60 : List Endpoint := [⟨179, true, (123671/1000000)⟩, ⟨134, false, (342309/500000)⟩, ⟨123, true, (71079/200000)⟩, ⟨578, true, (36859/250000)⟩, ⟨149, true, (78809/250000)⟩, ⟨148, true, (43937/125000)⟩, ⟨349, true, (311921/1000000)⟩, ⟨125, true, (318491/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [61, 78, 82, 40, 21, 20, 72], ⟨167, true, (107017/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [58, 72, 13, 83, 38, 10, 37], ⟨56, true, (344309/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [59, 73, 14, 84, 94, 26, 25], ⟨16, true, (50709/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [60, 74, 15, 85, 84, 41, 6], ⟨567, true, (4401/40000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [60, 74, 25, 85, 86, 78, 18], ⟨467, true, (97723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [6, 19, 44, 83, 68, 67, 94], ⟨56, false, (349701/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [7, 20, 45, 84, 12, 10], ⟨469, true, (52309/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 21, 46, 85, 60, 56], ⟨169, false, (568419/1000000)⟩⟩]
def state61 : List Endpoint := [⟨169, false, (568419/1000000)⟩, ⟨469, true, (52309/500000)⟩, ⟨56, false, (349701/500000)⟩, ⟨467, true, (97723/1000000)⟩, ⟨567, true, (4401/40000)⟩, ⟨16, true, (50709/500000)⟩, ⟨56, true, (344309/1000000)⟩, ⟨167, true, (107017/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [60, 78, 80, 46, 38, 45, 100], ⟨27, true, (146911/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [61, 79, 81, 47, 19, 100, 34], ⟨37, true, (18779/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [62, 80, 82, 48, 25, 8, 7], ⟨67, true, (35311/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [63, 81, 83, 49, 45, 40, 13], ⟨237, true, (311837/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 12, 25, 84, 20, 35, 47], ⟨78, true, (97059/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [62, 13, 26, 85, 63, 61], ⟨478, false, (292771/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 81, 85, 9, 24, 4, 104], ⟨36, true, (148283/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [1, 82, 86, 10, 49, 3, 99], ⟨236, true, (21179/125000)⟩⟩]
def state62 : List Endpoint := [⟨236, true, (21179/125000)⟩, ⟨36, true, (148283/1000000)⟩, ⟨478, false, (292771/500000)⟩, ⟨78, true, (97059/500000)⟩, ⟨237, true, (311837/1000000)⟩, ⟨67, true, (35311/250000)⟩, ⟨37, true, (18779/100000)⟩, ⟨27, true, (146911/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 83, 87, 11, 95, 36, 44], ⟨136, true, (6667/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [9, 83, 17, 16, 45, 92, 39], ⟨378, true, (4847/50000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 84, 18, 17, 51, 92, 91], ⟨457, true, (16173/125000)⟩⟩, ⟨.polynomial 46, [21, 78], ⟨128, true, (142679/500000)⟩⟩, ⟨.polynomial 21, [11, 108, 101], ⟨25, true, (332911/1000000)⟩⟩, ⟨.polynomial 22, [6, 36, 99], ⟨34, true, (346301/1000000)⟩⟩, ⟨.polynomial 23, [110, 9, 25], ⟨58, true, (217277/500000)⟩⟩, ⟨.polynomial 24, [12, 108, 89], ⟨69, true, (81811/250000)⟩⟩]
def state63 : List Endpoint := [⟨69, true, (81811/250000)⟩, ⟨58, true, (217277/500000)⟩, ⟨34, true, (346301/1000000)⟩, ⟨25, true, (332911/1000000)⟩, ⟨128, true, (142679/500000)⟩, ⟨457, true, (16173/125000)⟩, ⟨378, true, (4847/50000)⟩, ⟨136, true, (6667/40000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨69, true, (81811/250000)⟩, ⟨58, true, (217277/500000)⟩, ⟨34, true, (346301/1000000)⟩, ⟨25, true, (332911/1000000)⟩, ⟨128, true, (142679/500000)⟩, ⟨457, true, (16173/125000)⟩, ⟨378, true, (4847/50000)⟩, ⟨136, true, (6667/40000)⟩, ⟨236, true, (21179/125000)⟩, ⟨36, true, (148283/1000000)⟩, ⟨78, true, (97059/500000)⟩, ⟨67, true, (35311/250000)⟩, ⟨469, true, (52309/500000)⟩, ⟨56, false, (349701/500000)⟩, ⟨467, true, (97723/1000000)⟩, ⟨567, true, (4401/40000)⟩, ⟨167, true, (107017/1000000)⟩, ⟨179, true, (123671/1000000)⟩, ⟨134, false, (342309/500000)⟩, ⟨123, true, (71079/200000)⟩, ⟨148, true, (43937/125000)⟩, ⟨125, true, (318491/1000000)⟩, ⟨289, true, (399587/1000000)⟩, ⟨479, true, (98573/1000000)⟩, ⟨146, true, (135633/1000000)⟩, ⟨369, true, (114359/1000000)⟩, ⟨367, true, (47767/500000)⟩, ⟨178, true, (72081/500000)⟩, ⟨14, true, (23901/200000)⟩, ⟨245, true, (120141/500000)⟩, ⟨268, false, (92177/200000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 17, 18, 19, 20, 23, 24, 25, 26, 29, 31, 35, 37, 38, 41, 42, 43, 48, 51, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 25, [10, 70, 49], ⟨89, true, (190059/500000)⟩⟩, ⟨.polynomial 26, [9, 68, 64], ⟨234, true, (44429/125000)⟩⟩, ⟨.polynomial 27, [65, 28, 16], ⟨347, true, (286257/1000000)⟩⟩, ⟨.polynomial 47, [66, 28, 15], ⟨349, true, (311977/1000000)⟩⟩, ⟨.polynomial 28, [9, 61, 59], ⟨145, true, (39423/125000)⟩⟩, ⟨.polynomial 29, [62, 28, 22], ⟨149, true, (78811/250000)⟩⟩, ⟨.polynomial 30, [20, 62, 58], ⟨478, true, (283723/1000000)⟩⟩, ⟨.polynomial 48, [63, 19, 57], ⟨489, true, (145309/500000)⟩⟩]
def state64 : List Endpoint := [⟨489, true, (145309/500000)⟩, ⟨478, true, (283723/1000000)⟩, ⟨149, true, (78811/250000)⟩, ⟨145, true, (39423/125000)⟩, ⟨349, true, (311977/1000000)⟩, ⟨347, true, (286257/1000000)⟩, ⟨234, true, (44429/125000)⟩, ⟨89, true, (190059/500000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 31, [24, 25, 59], ⟨169, true, (40461/125000)⟩⟩, ⟨.polynomial 32, [36, 26, 58], ⟨189, true, (360833/1000000)⟩⟩, ⟨.polynomial 33, [88, 39, 13, 8, 55], ⟨24, true, (9341/50000)⟩⟩, ⟨.polynomial 49, [9, 72, 30, 76, 29], ⟨235, true, (142229/500000)⟩⟩, ⟨.polynomial 34, [31, 74, 81, 76, 58], ⟨138, true, (27471/250000)⟩⟩, ⟨.polynomial 36, [11, 70, 81, 10, 31], ⟨247, true, (225743/1000000)⟩⟩, ⟨.polynomial 50, [12, 8, 82, 10, 32], ⟨249, true, (357069/1000000)⟩⟩, ⟨.polynomial 54, [78, 9, 11, 39, 33], ⟨469, true, (10463/100000)⟩⟩]
def state65 : List Endpoint := [⟨469, true, (10463/100000)⟩, ⟨249, true, (357069/1000000)⟩, ⟨247, true, (225743/1000000)⟩, ⟨138, true, (27471/250000)⟩, ⟨235, true, (142229/500000)⟩, ⟨24, true, (9341/50000)⟩, ⟨189, true, (360833/1000000)⟩, ⟨169, true, (40461/125000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 58, [93, 80, 44, 35, 59], ⟨13, true, (5843/62500)⟩⟩, ⟨.polynomial 2, [94, 11, 88, 85, 57], ⟨14, true, (119511/1000000)⟩⟩, ⟨.polynomial 51, [95, 8, 89, 22, 58], ⟨18, true, (13051/125000)⟩⟩, ⟨.polynomial 57, [88, 69, 41, 79, 49], ⟨389, true, (99397/1000000)⟩⟩, ⟨.polynomial 3, [88, 93, 77, 23, 6, 94, 67], ⟨127, true, (132501/1000000)⟩⟩, ⟨.polynomial 4, [85, 94, 78, 97, 18, 95, 68], ⟨137, true, (15299/100000)⟩⟩, ⟨.polynomial 5, [79, 23, 15, 96, 42, 95, 69], ⟨178, true, (72093/500000)⟩⟩, ⟨.polynomial 55, [75, 21, 29, 90, 83, 9, 65], ⟨367, true, (47777/500000)⟩⟩]
def state66 : List Endpoint := [⟨367, true, (47777/500000)⟩, ⟨178, true, (72093/500000)⟩, ⟨137, true, (15299/100000)⟩, ⟨127, true, (132501/1000000)⟩, ⟨389, true, (99397/1000000)⟩, ⟨18, true, (13051/125000)⟩, ⟨14, true, (119511/1000000)⟩, ⟨13, true, (5843/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 53, [84, 9, 74, 22, 4, 91, 66], ⟨369, true, (22881/200000)⟩⟩, ⟨.polynomial 37, [75, 27, 24, 88, 25, 87, 64], ⟨68, true, (29187/250000)⟩⟩, ⟨.polynomial 7, [76, 90, 16, 89, 17, 88, 65], ⟨168, true, (122873/1000000)⟩⟩, ⟨.polynomial 10, [105, 86, 103, 94, 30, 90, 72], ⟨46, true, (52511/500000)⟩⟩, ⟨.polynomial 39, [89, 95, 49, 91, 47, 87, 73], ⟨146, true, (135649/1000000)⟩⟩, ⟨.polynomial 40, [22, 83, 78, 24, 21, 84, 61], ⟨479, true, (98583/1000000)⟩⟩, ⟨.polynomial 41, [28, 3, 98, 90, 49, 86, 48], ⟨268, true, (169723/1000000)⟩⟩, ⟨.polynomial 42, [13, 80, 88, 30, 103, 23, 62], ⟨47, true, (106511/1000000)⟩⟩]
def state67 : List Endpoint := [⟨47, true, (106511/1000000)⟩, ⟨268, true, (169723/1000000)⟩, ⟨479, true, (98583/1000000)⟩, ⟨146, true, (135649/1000000)⟩, ⟨46, true, (52511/500000)⟩, ⟨168, true, (122873/1000000)⟩, ⟨68, true, (29187/250000)⟩, ⟨369, true, (22881/200000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 12, [41, 4, 95], ⟨34, true, (69261/200000)⟩⟩, ⟨.polynomial 43, [1, 106, 38], ⟨45, true, (65779/200000)⟩⟩, ⟨.polynomial 13, [6, 8, 90], ⟨48, true, (31477/100000)⟩⟩, ⟨.polynomial 15, [101, 14, 90], ⟨125, true, (318501/1000000)⟩⟩, ⟨.polynomial 44, [99, 11, 20], ⟨349, true, (62407/200000)⟩⟩, ⟨.polynomial 16, [8, 93, 10], ⟨148, true, (175761/500000)⟩⟩, ⟨.polynomial 45, [95, 8, 55], ⟨149, true, (157627/500000)⟩⟩, ⟨.polynomial 18, [32, 75], ⟨578, true, (147439/1000000)⟩⟩]
def state68 : List Endpoint := [⟨578, true, (147439/1000000)⟩, ⟨149, true, (157627/500000)⟩, ⟨148, true, (175761/500000)⟩, ⟨349, true, (62407/200000)⟩, ⟨125, true, (318501/1000000)⟩, ⟨48, true, (31477/100000)⟩, ⟨45, true, (65779/200000)⟩, ⟨34, true, (69261/200000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨578, true, (147439/1000000)⟩, ⟨149, true, (157627/500000)⟩, ⟨148, true, (175761/500000)⟩, ⟨349, true, (62407/200000)⟩, ⟨125, true, (318501/1000000)⟩, ⟨48, true, (31477/100000)⟩, ⟨45, true, (65779/200000)⟩, ⟨34, true, (69261/200000)⟩, ⟨268, true, (169723/1000000)⟩, ⟨479, true, (98583/1000000)⟩, ⟨146, true, (135649/1000000)⟩, ⟨46, true, (52511/500000)⟩, ⟨367, true, (47777/500000)⟩, ⟨178, true, (72093/500000)⟩, ⟨137, true, (15299/100000)⟩, ⟨127, true, (132501/1000000)⟩, ⟨389, true, (99397/1000000)⟩, ⟨18, true, (13051/125000)⟩, ⟨14, true, (119511/1000000)⟩, ⟨13, true, (5843/62500)⟩, ⟨138, true, (27471/250000)⟩, ⟨235, true, (142229/500000)⟩, ⟨24, true, (9341/50000)⟩, ⟨169, true, (40461/125000)⟩, ⟨145, true, (39423/125000)⟩, ⟨234, true, (44429/125000)⟩, ⟨89, true, (190059/500000)⟩, ⟨58, true, (217277/500000)⟩, ⟨25, true, (332911/1000000)⟩, ⟨457, true, (16173/125000)⟩, ⟨136, true, (6667/40000)⟩, ⟨236, true, (21179/125000)⟩, ⟨67, true, (35311/250000)⟩, ⟨56, false, (349701/500000)⟩, ⟨567, true, (4401/40000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨238, false, (5983173/13805000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨35, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 31, 35, 38, 39, 41, 43, 45, 47, 48, 51, 53, 55, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 19, [25], ⟨123, true, (44429/125000)⟩⟩, ⟨.polynomial 20, [25], ⟨134, false, (85577/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [35, 36, 34, 75, 74, 57, 25], ⟨179, true, (61837/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [50, 67, 71, 34, 18, 17, 61], ⟨167, true, (107019/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [48, 61, 12, 72, 32, 10, 31], ⟨56, true, (344349/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [49, 62, 13, 73, 82, 23, 22], ⟨16, true, (4057/40000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [50, 63, 14, 74, 73, 35, 6], ⟨567, true, (110027/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [50, 63, 22, 74, 75, 67, 17], ⟨467, true, (3909/40000)⟩⟩]
def state69 : List Endpoint := [⟨467, true, (3909/40000)⟩, ⟨567, true, (110027/1000000)⟩, ⟨16, true, (4057/40000)⟩, ⟨56, true, (344349/1000000)⟩, ⟨167, true, (107019/1000000)⟩, ⟨179, true, (61837/500000)⟩, ⟨134, false, (85577/125000)⟩, ⟨123, true, (44429/125000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [6, 18, 38, 72, 57, 56, 82], ⟨56, false, (699393/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [7, 19, 39, 73, 12, 10], ⟨469, true, (104651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 20, 40, 74, 50, 47], ⟨169, false, (568413/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [50, 67, 69, 40, 33, 39, 88], ⟨27, true, (73461/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [51, 68, 70, 41, 19, 88, 31], ⟨37, true, (187807/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [52, 69, 71, 42, 24, 8, 7], ⟨67, true, (17657/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [53, 70, 72, 43, 39, 35, 13], ⟨237, true, (311879/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [52, 12, 24, 73, 20, 32, 41], ⟨78, true, (48539/250000)⟩⟩]
def state70 : List Endpoint := [⟨78, true, (48539/250000)⟩, ⟨237, true, (311879/1000000)⟩, ⟨67, true, (17657/125000)⟩, ⟨37, true, (187807/1000000)⟩, ⟨27, true, (73461/500000)⟩, ⟨169, false, (568413/1000000)⟩, ⟨469, true, (104651/1000000)⟩, ⟨56, false, (699393/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [53, 13, 25, 74, 54, 52], ⟨478, false, (292769/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [0, 70, 74, 9, 24, 4, 92], ⟨36, true, (14829/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [1, 71, 75, 10, 43, 3, 88], ⟨236, true, (33889/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,8, false⟩, [8, 71, 16, 15, 39, 80, 35], ⟨378, true, (48483/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 72, 17, 16, 44, 80, 79], ⟨457, true, (25877/200000)⟩⟩, ⟨.polynomial 46, [20, 66], ⟨128, true, (71347/250000)⟩⟩, ⟨.polynomial 21, [10, 95, 89], ⟨25, true, (166461/500000)⟩⟩, ⟨.polynomial 22, [5, 34, 87], ⟨34, true, (43289/125000)⟩⟩]
def state71 : List Endpoint := [⟨34, true, (43289/125000)⟩, ⟨25, true, (166461/500000)⟩, ⟨128, true, (71347/250000)⟩, ⟨457, true, (25877/200000)⟩, ⟨378, true, (48483/500000)⟩, ⟨236, true, (33889/200000)⟩, ⟨36, true, (14829/100000)⟩, ⟨478, false, (292769/500000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨34, true, (43289/125000)⟩, ⟨25, true, (166461/500000)⟩, ⟨128, true, (71347/250000)⟩, ⟨457, true, (25877/200000)⟩, ⟨378, true, (48483/500000)⟩, ⟨236, true, (33889/200000)⟩, ⟨78, true, (48539/250000)⟩, ⟨67, true, (17657/125000)⟩, ⟨469, true, (104651/1000000)⟩, ⟨56, false, (699393/1000000)⟩, ⟨467, true, (3909/40000)⟩, ⟨567, true, (110027/1000000)⟩, ⟨167, true, (107019/1000000)⟩, ⟨179, true, (61837/500000)⟩, ⟨134, false, (85577/125000)⟩, ⟨123, true, (44429/125000)⟩, ⟨578, true, (147439/1000000)⟩, ⟨148, true, (175761/500000)⟩, ⟨125, true, (318501/1000000)⟩, ⟨479, true, (98583/1000000)⟩, ⟨367, true, (47777/500000)⟩, ⟨178, true, (72093/500000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 8, 10, 14, 15, 16, 17, 20, 21, 22, 23, 24, 26, 28, 33, 36, 37, 59, 60, 61, 62, 63, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 23, [56, 6, 16], ⟨58, true, (86919/200000)⟩⟩, ⟨.polynomial 24, [8, 55, 37], ⟨69, true, (40907/125000)⟩⟩, ⟨.polynomial 25, [8, 56, 36], ⟨89, true, (95039/250000)⟩⟩, ⟨.polynomial 26, [8, 54, 50], ⟨234, true, (71089/200000)⟩⟩, ⟨.polynomial 27, [51, 24, 14], ⟨347, true, (286279/1000000)⟩⟩, ⟨.polynomial 28, [8, 47, 45], ⟨145, true, (63077/200000)⟩⟩, ⟨.polynomial 29, [48, 25, 19], ⟨149, true, (315257/1000000)⟩⟩, ⟨.polynomial 30, [17, 48, 44], ⟨478, true, (11349/40000)⟩⟩]
def state72 : List Endpoint := [⟨478, true, (11349/40000)⟩, ⟨149, true, (315257/1000000)⟩, ⟨145, true, (63077/200000)⟩, ⟨347, true, (286279/1000000)⟩, ⟨234, true, (71089/200000)⟩, ⟨89, true, (95039/250000)⟩, ⟨69, true, (40907/125000)⟩, ⟨58, true, (86919/200000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 48, [49, 16, 43], ⟨489, true, (290651/1000000)⟩⟩, ⟨.polynomial 31, [21, 22, 45], ⟨169, true, (323693/1000000)⟩⟩, ⟨.polynomial 32, [31, 23, 44], ⟨189, true, (18043/50000)⟩⟩, ⟨.polynomial 49, [7, 56, 26, 60, 25], ⟨235, true, (284473/1000000)⟩⟩, ⟨.polynomial 36, [8, 54, 64, 7, 26], ⟨247, true, (225759/1000000)⟩⟩, ⟨.polynomial 2, [72, 6, 68, 65, 41], ⟨14, true, (119513/1000000)⟩⟩, ⟨.polynomial 51, [73, 3, 69, 16, 42], ⟨18, true, (104417/1000000)⟩⟩, ⟨.polynomial 3, [67, 71, 57, 16, 2, 72, 48], ⟨127, true, (16563/125000)⟩⟩]
def state73 : List Endpoint := [⟨127, true, (16563/125000)⟩, ⟨18, true, (104417/1000000)⟩, ⟨14, true, (119513/1000000)⟩, ⟨247, true, (225759/1000000)⟩, ⟨235, true, (284473/1000000)⟩, ⟨189, true, (18043/50000)⟩, ⟨169, true, (323693/1000000)⟩, ⟨489, true, (290651/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 5, [58, 15, 8, 73, 33, 72, 49], ⟨178, true, (36049/250000)⟩⟩, ⟨.polynomial 55, [54, 13, 21, 68, 61, 4, 47], ⟨367, true, (95561/1000000)⟩⟩, ⟨.polynomial 37, [53, 18, 15, 65, 16, 64, 45], ⟨68, true, (23351/200000)⟩⟩, ⟨.polynomial 7, [54, 67, 8, 66, 9, 65, 46], ⟨168, true, (122877/1000000)⟩⟩, ⟨.polynomial 10, [80, 63, 78, 71, 21, 67, 51], ⟨46, true, (105023/1000000)⟩⟩, ⟨.polynomial 39, [66, 72, 39, 68, 36, 64, 52], ⟨146, true, (27131/200000)⟩⟩, ⟨.polynomial 40, [14, 61, 56, 16, 13, 62, 44], ⟨479, true, (98587/1000000)⟩⟩, ⟨.polynomial 59, [19, 35, 75, 5, 38, 33, 37], ⟨267, true, (8277/50000)⟩⟩]
def state74 : List Endpoint := [⟨267, true, (8277/50000)⟩, ⟨479, true, (98587/1000000)⟩, ⟨146, true, (27131/200000)⟩, ⟨46, true, (105023/1000000)⟩, ⟨168, true, (122877/1000000)⟩, ⟨68, true, (23351/200000)⟩, ⟨367, true, (95561/1000000)⟩, ⟨178, true, (36049/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨267, true, (8277/50000)⟩, ⟨479, true, (98587/1000000)⟩, ⟨146, true, (27131/200000)⟩, ⟨46, true, (105023/1000000)⟩, ⟨168, true, (122877/1000000)⟩, ⟨68, true, (23351/200000)⟩, ⟨178, true, (36049/250000)⟩, ⟨127, true, (16563/125000)⟩, ⟨18, true, (104417/1000000)⟩, ⟨14, true, (119513/1000000)⟩, ⟨235, true, (284473/1000000)⟩, ⟨169, true, (323693/1000000)⟩, ⟨478, true, (11349/40000)⟩, ⟨145, true, (63077/200000)⟩, ⟨234, true, (71089/200000)⟩, ⟨457, true, (25877/200000)⟩, ⟨236, true, (33889/200000)⟩, ⟨67, true, (17657/125000)⟩, ⟨56, false, (699393/1000000)⟩, ⟨567, true, (110027/1000000)⟩, ⟨179, true, (61837/500000)⟩, ⟨134, false, (85577/125000)⟩, ⟨123, true, (44429/125000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 14, 16, 18, 20, 27, 29, 31, 33, 35, 37, 38, 39, 47, 48, 49, 50, 53, 54, 56, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 79, 80, 83, 84] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 41, [14, 4, 44, 38, 22, 35, 21], ⟨268, true, (169733/1000000)⟩⟩, ⟨.polynomial 13, [4, 6, 36], ⟨48, true, (157389/500000)⟩⟩, ⟨.polynomial 60, [45, 1, 37], ⟨248, true, (355733/1000000)⟩⟩, ⟨.polynomial 15, [45, 10, 37], ⟨125, true, (39813/125000)⟩⟩, ⟨.polynomial 45, [40, 5, 24], ⟨149, true, (315261/1000000)⟩⟩, ⟨.polynomial 17, [11, 25, 35], ⟨189, true, (36087/100000)⟩⟩, ⟨.polynomial 19, [20], ⟨123, true, (71089/200000)⟩⟩, ⟨.polynomial 20, [20], ⟨134, false, (136923/200000)⟩⟩]
def state75 : List Endpoint := [⟨134, false, (136923/200000)⟩, ⟨123, true, (71089/200000)⟩, ⟨189, true, (36087/100000)⟩, ⟨149, true, (315261/1000000)⟩, ⟨125, true, (39813/125000)⟩, ⟨248, true, (355733/1000000)⟩, ⟨48, true, (157389/500000)⟩, ⟨268, true, (169733/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [26, 27, 25, 55, 54, 41, 19], ⟨179, true, (4947/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [38, 50, 52, 25, 5, 48, 22], ⟨156, true, (82797/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [38, 45, 9, 53, 58, 19, 18], ⟨16, true, (101427/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [38, 45, 18, 53, 54, 48, 13], ⟨467, true, (48863/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [38, 46, 48, 27, 26, 22, 5], ⟨237, true, (155947/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [37, 4, 14, 49, 38, 36], ⟨478, false, (585537/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [0, 45, 49, 2, 28, 1, 59], ⟨236, true, (3389/20000)⟩⟩]
def state76 : List Endpoint := [⟨236, true, (3389/20000)⟩, ⟨478, false, (585537/1000000)⟩, ⟨237, true, (155947/500000)⟩, ⟨467, true, (48863/500000)⟩, ⟨16, true, (101427/1000000)⟩, ⟨156, true, (82797/250000)⟩, ⟨179, true, (4947/40000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-157389/500000),[])]
def factor1 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-71089/200000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-71089/200000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-355733/1000000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor5 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((136923/200000),[])]
def factor6 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-36087/100000),[])]
def factor7 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-315261/1000000),[])]
def factor8 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-3389/20000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-101427/1000000),[])]
def factor10 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-82797/250000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-155947/500000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-11349/40000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[1, 9]), (-1,[7, 8]), (1,[1, 7]), ((-8277/50000),[])]
def factor14 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-169733/1000000),[])]
def factor18 : Polynomial := [(1,[5]),(-1,[3])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]),(-1,[3])]
def factor25 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), (-1,[2, 3]), (1,[1, 3])]
def factor29 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor33 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor34 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[2]),(-1,[4])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (4,5,7,8) [6] false
end CoordinateRelation36
def factor36 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[8]), ((551/1000),[]), (1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (4,5,9,8) [6] false
end CoordinateRelation37
def factor37 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
def factor38 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor41 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (157389/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((157389/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (71089/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((71089/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (71089/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((71089/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (355733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((355733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (136923/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((136923/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (36087/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((36087/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (315261/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((315261/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (3389/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((3389/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (101427/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((101427/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (82797/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((82797/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (155947/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((155947/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (11349/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((11349/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (8277/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) true hs (by decide) (by decide +kernel)
    change (((8277/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (169733/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((169733/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (2,3,8,4) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,7,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation36.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation36.rel.index facts true).getD [] = (CoordinateRelation36.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation36.rel.terms) hs (by decide +kernel) hr
    unfold factor36
    norm_num [CoordinateRelation36.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation37.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation37.rel.index facts true).getD [] = (CoordinateRelation37.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation37.rel.terms) hs (by decide +kernel) hr
    unfold factor37
    norm_num [CoordinateRelation37.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((125261/1000000),(569221/1000000)), ((15521/125000),(422319/1000000)), ((556567/1000000),(863551/1000000)), ((53217/100000),(50427/62500)), ((265659/500000),(863551/1000000)), ((53217/100000),(874241/1000000)), ((253069/500000),(863561/1000000)), ((49677/200000),(57499/100000)), ((4416/15625),(292267/500000)), ((124849/200000),(874791/1000000)), ((368647/500000),1), ((125261/1000000),(385129/1000000)), ((15521/125000),(55423/100000)), ((84649/100000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(117741/250000)), ((132259/250000),(220/251)), ((132341/250000),(220/251)), ((23343/55000),(220/251)), ((236023/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((65287/100000),1), ((31/251),(117659/250000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(561717/1000000)⟩, ⟨1,1,false,(117741/250000)⟩, ⟨1,2,true,(132259/250000)⟩, ⟨1,3,true,(236023/500000)⟩, ⟨2,5,true,(236023/500000)⟩, ⟨3,3,true,(132341/250000)⟩, ⟨3,10,true,(65287/100000)⟩, ⟨3,11,false,(117659/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(117741/250000)), ((132259/250000),(220/251)), ((132341/250000),(873851/1000000)), ((23343/55000),(220/251)), ((236023/500000),(220/251)), ((134699/1000000),(220/251)), ((56259/250000),(31281/40000)), ((31/251),(220/251)), ((6472/15625),(220/251)), ((701503/1000000),1), ((31/251),(117659/250000)), ((31/251),(31657/55000)), ((397193/500000),1)]
def cutGroup1 : List Cut := [⟨4,10,true,(701503/1000000)⟩, ⟨5,3,false,(873851/1000000)⟩, ⟨6,13,true,(316151/500000)⟩, ⟨7,13,true,(397193/500000)⟩, ⟨8,7,true,(56259/250000)⟩, ⟨9,6,true,(134699/1000000)⟩, ⟨10,7,false,(31281/40000)⟩, ⟨11,9,true,(6472/15625)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(31657/55000)), ((31/251),(117741/250000)), ((132259/250000),(220/251)), ((132341/250000),(873851/1000000)), ((23343/55000),(220/251)), ((132341/250000),(220/251)), ((14239/31250),(220/251)), ((240451/1000000),(644613/1000000)), ((13249/62500),(311463/500000)), ((4577/8000),(220/251)), ((701503/1000000),1), ((31/251),(117659/250000)), ((31/251),(31657/55000)), ((397193/500000),1)]
def cutGroup2 : List Cut := [⟨12,8,false,(311463/500000)⟩, ⟨13,6,true,(214617/1000000)⟩, ⟨14,9,true,(4577/8000)⟩, ⟨15,8,true,(13249/62500)⟩, ⟨16,6,true,(14239/31250)⟩, ⟨16,7,false,(644613/1000000)⟩, ⟨17,7,true,(240451/1000000)⟩, ⟨18,5,true,(132341/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(575371/1000000)), ((123519/1000000),(234333/500000)), ((132259/250000),(438029/500000)), ((132341/250000),(873851/1000000)), ((132341/250000),(438029/500000)), ((132341/250000),(876421/1000000)), ((14239/31250),(220/251)), ((240451/1000000),(644613/1000000)), ((13249/62500),(311463/500000)), ((4577/8000),(220/251)), ((701503/1000000),1), ((31/251),(117659/250000)), ((123519/1000000),(31657/55000)), ((397193/500000),1)]
def cutGroup3 : List Cut := [⟨19,2,false,(438029/500000)⟩, ⟨20,4,false,(438029/500000)⟩, ⟨21,5,false,(876421/1000000)⟩, ⟨22,12,true,(123519/1000000)⟩, ⟨23,1,true,(123519/1000000)⟩, ⟨24,4,true,(132341/250000)⟩, ⟨25,0,false,(575371/1000000)⟩, ⟨26,1,false,(234333/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((123581/1000000),(575371/1000000)), ((30883/250000),(234333/500000)), ((33143/62500),(438029/500000)), ((26487/50000),(873851/1000000)), ((132341/250000),(438029/500000)), ((26487/50000),(876421/1000000)), ((14239/31250),(220/251)), ((240451/1000000),(644613/1000000)), ((13249/62500),(311463/500000)), ((4577/8000),(220/251)), ((701503/1000000),1), ((123583/1000000),(26133/62500)), ((30883/250000),(31657/55000)), ((397193/500000),1)]
def cutGroup4 : List Cut := [⟨26,3,true,(26487/50000)⟩, ⟨27,11,false,(26133/62500)⟩, ⟨28,5,true,(26487/50000)⟩, ⟨29,0,true,(123581/1000000)⟩, ⟨30,1,true,(30883/250000)⟩, ⟨31,12,true,(30883/250000)⟩, ⟨32,11,true,(123583/1000000)⟩, ⟨1,2,true,(33143/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((123581/1000000),(575371/1000000)), ((30883/250000),(234333/500000)), ((33143/62500),(175209/200000)), ((26487/50000),(821799/1000000)), ((132341/250000),(438029/500000)), ((26487/50000),(876421/1000000)), ((14239/31250),(216701/250000)), ((240451/1000000),(644613/1000000)), ((13249/62500),(308449/500000)), ((31137/50000),(876417/1000000)), ((703141/1000000),1), ((123583/1000000),(26133/62500)), ((30883/250000),(31657/55000)), ((845001/1000000),1)]
def cutGroup5 : List Cut := [⟨4,2,false,(175209/200000)⟩, ⟨4,10,true,(703141/1000000)⟩, ⟨5,3,false,(821799/1000000)⟩, ⟨7,13,true,(845001/1000000)⟩, ⟨33,6,false,(216701/250000)⟩, ⟨12,8,false,(308449/500000)⟩, ⟨34,9,false,(876417/1000000)⟩, ⟨14,9,true,(31137/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((123581/1000000),(575371/1000000)), ((30883/250000),(234333/500000)), ((33143/62500),(216701/250000)), ((26487/50000),(821799/1000000)), ((132341/250000),(216701/250000)), ((26487/50000),(437439/500000)), ((98629/200000),(216701/250000)), ((245771/1000000),(147701/250000)), ((278067/1000000),(308449/500000)), ((31137/50000),(876417/1000000)), ((703141/1000000),1), ((123583/1000000),(26133/62500)), ((30883/250000),(31657/55000)), ((845001/1000000),1)]
def cutGroup6 : List Cut := [⟨15,8,true,(278067/1000000)⟩, ⟨16,6,true,(98629/200000)⟩, ⟨16,7,false,(147701/250000)⟩, ⟨17,7,true,(245771/1000000)⟩, ⟨35,4,false,(175209/200000)⟩, ⟨19,2,false,(216701/250000)⟩, ⟨20,4,false,(216701/250000)⟩, ⟨21,5,false,(437439/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((123581/1000000),(285419/500000)), ((24757/200000),(54201/125000)), ((33143/62500),(216701/250000)), ((531217/1000000),(821799/1000000)), ((26487/50000),(216701/250000)), ((26487/50000),(437439/500000)), ((98629/200000),(216701/250000)), ((245771/1000000),(147701/250000)), ((278067/1000000),(594497/1000000)), ((31137/50000),(876417/1000000)), ((703141/1000000),1), ((123583/1000000),(6146/15625)), ((24757/200000),(31657/55000)), ((845001/1000000),1)]
def cutGroup7 : List Cut := [⟨22,12,true,(24757/200000)⟩, ⟨23,1,true,(24757/200000)⟩, ⟨24,4,true,(26487/50000)⟩, ⟨25,0,false,(285419/500000)⟩, ⟨26,1,false,(54201/125000)⟩, ⟨26,3,true,(531217/1000000)⟩, ⟨27,11,false,(6146/15625)⟩, ⟨36,8,false,(594497/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((25033/200000),(285419/500000)), ((124047/1000000),(54201/125000)), ((556567/1000000),(216701/250000)), ((265659/500000),(821799/1000000)), ((26487/50000),(216701/250000)), ((531217/1000000),(437439/500000)), ((98629/200000),(216701/250000)), ((245771/1000000),(147701/250000)), ((278067/1000000),(594497/1000000)), ((31137/50000),(876417/1000000)), ((703141/1000000),1), ((125209/1000000),(6146/15625)), ((124047/1000000),(143807/250000)), ((845001/1000000),1)]
def cutGroup8 : List Cut := [⟨37,12,false,(143807/250000)⟩, ⟨28,5,true,(531217/1000000)⟩, ⟨29,0,true,(25033/200000)⟩, ⟨30,1,true,(124047/1000000)⟩, ⟨31,12,true,(124047/1000000)⟩, ⟨32,11,true,(125209/1000000)⟩, ⟨1,2,true,(556567/1000000)⟩, ⟨3,3,true,(265659/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((25033/200000),(285419/500000)), ((124047/1000000),(54201/125000)), ((556567/1000000),(866493/1000000)), ((265659/500000),(50427/62500)), ((26487/50000),(216701/250000)), ((531217/1000000),(874791/1000000)), ((494467/1000000),(863561/1000000)), ((245771/1000000),(147701/250000)), ((278067/1000000),(594497/1000000)), ((31137/50000),(874791/1000000)), ((368647/500000),1), ((125209/1000000),(6146/15625)), ((124047/1000000),(143807/250000)), ((84649/100000),1)]
def cutGroup9 : List Cut := [⟨4,2,false,(866493/1000000)⟩, ⟨4,10,true,(368647/500000)⟩, ⟨5,3,false,(50427/62500)⟩, ⟨7,13,true,(84649/100000)⟩, ⟨38,5,false,(874791/1000000)⟩, ⟨33,6,false,(863561/1000000)⟩, ⟨34,9,false,(874791/1000000)⟩, ⟨39,6,true,(494467/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((125261/1000000),(285419/500000)), ((124047/1000000),(54201/125000)), ((556567/1000000),(866493/1000000)), ((265659/500000),(50427/62500)), ((26487/50000),(866493/1000000)), ((265659/500000),(874791/1000000)), ((253069/500000),(863561/1000000)), ((49677/200000),(57499/100000)), ((4416/15625),(594497/1000000)), ((124849/200000),(874791/1000000)), ((368647/500000),1), ((125209/1000000),(6146/15625)), ((124047/1000000),(143807/250000)), ((84649/100000),1)]
def cutGroup10 : List Cut := [⟨14,9,true,(124849/200000)⟩, ⟨15,8,true,(4416/15625)⟩, ⟨16,6,true,(253069/500000)⟩, ⟨16,7,false,(57499/100000)⟩, ⟨17,7,true,(49677/200000)⟩, ⟨18,5,true,(265659/500000)⟩, ⟨35,4,false,(866493/1000000)⟩, ⟨40,0,true,(125261/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((125261/1000000),(569221/1000000)), ((15521/125000),(54201/125000)), ((556567/1000000),(863551/1000000)), ((265659/500000),(50427/62500)), ((265659/500000),(863551/1000000)), ((265659/500000),(874241/1000000)), ((253069/500000),(863561/1000000)), ((49677/200000),(57499/100000)), ((4416/15625),(594497/1000000)), ((124849/200000),(874791/1000000)), ((368647/500000),1), ((125261/1000000),(6146/15625)), ((15521/125000),(143807/250000)), ((84649/100000),1)]
def cutGroup11 : List Cut := [⟨41,11,true,(125261/1000000)⟩, ⟨19,2,false,(863551/1000000)⟩, ⟨20,4,false,(863551/1000000)⟩, ⟨21,5,false,(874241/1000000)⟩, ⟨22,12,true,(15521/125000)⟩, ⟨23,1,true,(15521/125000)⟩, ⟨24,4,true,(265659/500000)⟩, ⟨25,0,false,(569221/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨26,1,false,(422319/1000000)⟩, ⟨26,3,true,(53217/100000)⟩, ⟨27,11,false,(385129/1000000)⟩, ⟨36,8,false,(292267/500000)⟩, ⟨37,12,false,(55423/100000)⟩, ⟨28,5,true,(53217/100000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state76, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hBEP hBFQ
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
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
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
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hkept55 := retain_endpoints hstate54 retainChecked55
  have hstate55 := replayWithCorners_sound hs hx hr hkept55 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  exact coordinate_bounds p hs hstate76


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (3,6,9) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (5,6,2) false, Bracket.fact (6,2,8) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,4) false, Bracket.fact (5,7,8) true, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-5523064931/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-11968753657/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((41933854137/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-28947024983/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-2893677577/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-21911965791/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-29900732409/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-7075171383/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((244778029/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6707393407/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((50054597959/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,7) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((2141/50000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((519001541/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb18 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,4) false) :: tb13
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .central false, .hull 4, .hull 5, false, false⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht13 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (8,9,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb20 := (Bracket.fact (8,9,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  let tb21 := (Bracket.fact (3,6,9) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .central false, .hull 4, .hull 5, false, true⟩]) ht20 (by rfl)
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨478, false, (2027183659/4000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨148, false, (349639874377/500000000000)⟩, ⟨458, false, (37018645203/100000000000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (863551/1000000)⟩, ⟨349, false, (49519146873/62500000000)⟩, ⟨134, false, (836723375097/1000000000000)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨125, false, (50503881557/62500000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨238, false, (284757835407/1000000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨56, false, (689972488147/1000000000000)⟩, ⟨49, false, (103026740411/125000000000)⟩, ⟨48, false, (681571/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨39, false, (824805142219/1000000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨34, false, (774410216661/1000000000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨25, false, (42092345017/62500000000)⟩, ⟨24, false, (669568639909/1000000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨349, true, (14005703529/50000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨128, true, (220520346009/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (681682031/2000000000)⟩, ⟨249, true, (191285586869/500000000000)⟩, ⟨248, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨89, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (207711082641/500000000000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨34, true, (351733121403/1000000000000)⟩, ⟨27, true, (1521243909/15625000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (5,1,8) true (819216673859/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((819216673859/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (2027183659/4000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((2027183659/4000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (46783/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((46783/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (349639874377/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((349639874377/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (37018645203/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((37018645203/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (46783/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((46783/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (863551/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((863551/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (49519146873/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((49519146873/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (836723375097/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((836723375097/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (28987793823/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((28987793823/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (537641004551/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((537641004551/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (50503881557/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((50503881557/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (74617711509/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((74617711509/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (108233869911/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((108233869911/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (1318317969/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((1318317969/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,8) true (284757835407/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 8 true
              [(1,[2, 11]), (-1,[1, 11])] ((284757835407/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (739383/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((739383/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (37284866541/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((37284866541/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (874739/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((874739/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,6) false (689972488147/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((689972488147/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (103026740411/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((103026740411/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (681571/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((681571/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (329270461969/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((329270461969/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (824805142219/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((824805142219/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (863551/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((863551/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (774410216661/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((774410216661/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (123498353573/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((123498353573/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (42092345017/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((42092345017/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (669568639909/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((669568639909/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (534493288991/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-534493288991/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (14005703529/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-14005703529/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (53217/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-53217/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (136449/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-136449/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (220520346009/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-220520346009/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (681682031/2000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-681682031/2000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (191285586869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-191285586869/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (53217/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-53217/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (207711082641/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-207711082641/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (542194738971/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-542194738971/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (351733121403/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-351733121403/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,7) true (1521243909/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 false
              [(-1,[1, 9]), (1,[0, 1]), (-1,[0, 8])] ((-1521243909/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,0,3,4,1⟩
def clause : Clause := [[(-1,[23, 124]), (1,[24, 123]), (-1,[12, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,4,5⟩
def clause : Clause := [[(-1,[23, 345]), (1,[34, 235]), (-1,[35, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,6,9⟩
def clause : Clause := [[(1,[234, 469]), (-1,[246, 349]), (-1,[249, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(1,[25, 357]), (-1,[35, 257]), (-1,[57, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,4,5,8,9⟩
def clause : Clause := [[(-1,[457, 789]), (-1,[478, 579]), (1,[479, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 8 3 4 1 7
def clause : Clause := [[(1,[134, 278]), (-1,[147, 238]), (-1,[137, 248]), (-1,[347, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 4 6 7 8
def clause : Clause := [[(-1,[467, 138]), (-1,[678, 134]), (1,[478, 136]), (-1,[468, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (-1,[57, 134]), (1,[37, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (-1,[578, 14]), (1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(-1,[57, 149]), (-1,[579, 14]), (1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 4 1 0 6 7 9
def clause : Clause := [[(1,[67, 149]), (-1,[679, 14]), (-1,[79, 146]), (-1,[69, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 3 6 7 8
def clause : Clause := [[(1,[367, 148]), (-1,[678, 134]), (-1,[378, 146]), (-1,[368, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(1,[567, 149]), (-1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 6 0 2 3 5
def clause : Clause := [[(-1,[23, 456]), (1,[235, 46]), (-1,[35, 246]), (-1,[25, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 1 4 7 8 9
def clause : Clause := [[(-1,[478, 159]), (-1,[789, 145]), (-1,[489, 157]), (1,[479, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 8 2 3 4 6
def clause : Clause := [[(-1,[234, 678]), (-1,[346, 278]), (-1,[246, 378]), (1,[236, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (0,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C44

namespace C45
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (2,1,4,8,3) false (2436721/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,2,3,1,7⟩
def clause : Clause := [[(-1,[234, 147]), (-1,[124, 347]), (1,[247, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨1,0,2,8,9⟩
def clause : Clause := [[(-1,[12, 189]), (1,[18, 129]), (-1,[19, 128])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨1,4,7,8,9⟩
def clause : Clause := [[(-1,[147, 189]), (-1,[148, 179]), (1,[149, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(-1,[138, 689]), (-1,[368, 189]), (1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨9,4,5,7,8⟩
def clause : Clause := [[(-1,[459, 789]), (1,[479, 589]), (-1,[489, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 4 3 6 7 8
def clause : Clause := [[(1,[367, 248]), (-1,[678, 234]), (-1,[378, 246]), (-1,[368, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 3 4 1 6 7 8
def clause : Clause := [[(-1,[167, 348]), (-1,[678, 134]), (-1,[178, 346]), (1,[168, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 6 8 2 3 4 1
def clause : Clause := [[(-1,[234, 168]), (1,[134, 268]), (-1,[124, 368]), (-1,[123, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 6 8 3 4 1 7
def clause : Clause := [[(-1,[134, 678]), (-1,[147, 368]), (-1,[137, 468]), (1,[347, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 8 9 0 4 1 7
def clause : Clause := [[(-1,[14, 789]), (-1,[147, 89]), (-1,[17, 489]), (1,[47, 189])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨4,2,3,1,9⟩
def clause : Clause := [[(-1,[234, 149]), (-1,[124, 349]), (1,[249, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 4 3 6 8 9
def clause : Clause := [[(-1,[368, 249]), (-1,[689, 234]), (-1,[389, 246]), (1,[369, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (-1,[78, 346]), (1,[68, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨8,2,3,6,9⟩
def clause : Clause := [[(-1,[238, 689]), (1,[268, 389]), (-1,[289, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,2,6,7,8⟩
def clause : Clause := [[(1,[236, 378]), (-1,[237, 368]), (-1,[238, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 0 5 2 3 1 7
def clause : Clause := [[(-1,[123, 57]), (-1,[137, 25]), (1,[127, 35]), (-1,[237, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.supportPent (2,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C44.terms (by simpa [C44.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C45.terms (by
      have h := p.upper_area.1
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 2 1 4 8 3 false (729/1000) (66/125) (38/125) (2436721/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,1,4) false (729/1000) (53217/100000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (2,1,4) false (53217/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 4 true
              [(-1,[1, 3]), (-1,[5]), (1,[1, 5])] ((-53217/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [86, 80, 65], ⟨25, true, (283359/1000000)⟩⟩, ⟨.polynomial 1, [20, 70, 62], ⟨236, false, (205279/500000)⟩⟩, ⟨.polynomial 2, [5, 50, 38], ⟨479, false, (28183/100000)⟩⟩, ⟨.polynomial 3, [91, 73, 90, 75, 33], ⟨123, true, (112667/1000000)⟩⟩, ⟨.polynomial 4, [92, 67, 88, 76, 31], ⟨235, true, (8469/40000)⟩⟩, ⟨.polynomial 5, [1, 64, 76, 67, 24], ⟨138, true, (50263/500000)⟩⟩, ⟨.polynomial 6, [76, 67, 75, 68, 25], ⟨146, true, (41481/250000)⟩⟩, ⟨.polynomial 7, [76, 65, 74, 68, 26], ⟨469, true, (25827/250000)⟩⟩]
def state0 : List Endpoint := [⟨469, true, (25827/250000)⟩, ⟨146, true, (41481/250000)⟩, ⟨138, true, (50263/500000)⟩, ⟨235, true, (8469/40000)⟩, ⟨123, true, (112667/1000000)⟩, ⟨479, false, (28183/100000)⟩, ⟨236, false, (205279/500000)⟩, ⟨25, true, (283359/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [92, 73, 88, 3, 37], ⟨357, true, (26027/250000)⟩⟩, ⟨.polynomial 9, [72, 49, 66, 58, 15], ⟨359, true, (2084/15625)⟩⟩, ⟨.polynomial 10, [97, 56, 85, 80, 22], ⟨14, true, (70157/500000)⟩⟩, ⟨.polynomial 11, [81, 52, 77, 59, 17], ⟨127, true, (34709/200000)⟩⟩, ⟨.polynomial 12, [74, 53, 69, 60, 18], ⟨137, true, (106021/500000)⟩⟩, ⟨.polynomial 13, [63, 44, 56, 51, 10], ⟨578, true, (61377/500000)⟩⟩, ⟨.polynomial 14, [62, 93, 57, 95, 61, 94, 38], ⟨178, true, (137467/1000000)⟩⟩, ⟨.polynomial 15, [63, 86, 2, 83, 75, 79, 25], ⟨278, true, (154571/1000000)⟩⟩]
def state1 : List Endpoint := [⟨278, true, (154571/1000000)⟩, ⟨178, true, (137467/1000000)⟩, ⟨578, true, (61377/500000)⟩, ⟨137, true, (106021/500000)⟩, ⟨127, true, (34709/200000)⟩, ⟨14, true, (70157/500000)⟩, ⟨359, true, (2084/15625)⟩, ⟨357, true, (26027/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [48, 101, 89, 77, 90, 75, 25], ⟨68, true, (106783/1000000)⟩⟩, ⟨.polynomial 17, [49, 79, 52, 78, 54, 76, 26], ⟨168, true, (63981/500000)⟩⟩, ⟨.polynomial 18, [63, 12, 52, 80, 62, 5, 20], ⟨136, true, (77507/500000)⟩⟩, ⟨.polynomial 19, [18, 67, 84, 8, 99, 89, 25], ⟨27, true, (47503/250000)⟩⟩, ⟨.polynomial 20, [104, 68, 11, 9, 100, 82, 26], ⟨37, true, (244797/1000000)⟩⟩, ⟨.polynomial 21, [101, 68, 7, 10, 100, 69, 27], ⟨78, true, (174861/1000000)⟩⟩, ⟨.polynomial 22, [102, 68, 60, 11, 100, 70, 28], ⟨79, true, (50921/500000)⟩⟩, ⟨.polynomial 23, [56, 12, 0, 16, 97, 71, 26], ⟨67, true, (4779/40000)⟩⟩]
def state2 : List Endpoint := [⟨67, true, (4779/40000)⟩, ⟨79, true, (50921/500000)⟩, ⟨78, true, (174861/1000000)⟩, ⟨37, true, (244797/1000000)⟩, ⟨27, true, (47503/250000)⟩, ⟨136, true, (77507/500000)⟩, ⟨168, true, (63981/500000)⟩, ⟨68, true, (106783/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [58, 86, 78, 17, 79, 72, 28], ⟨367, true, (10521/100000)⟩⟩, ⟨.polynomial 25, [80, 71, 57, 87, 78, 18, 29], ⟨369, true, (129947/1000000)⟩⟩, ⟨.polynomial 26, [59, 78, 64, 19, 65, 74, 29], ⟨567, true, (106933/1000000)⟩⟩, ⟨.polynomial 27, [115, 78, 111, 96, 26, 88, 45], ⟨46, true, (7221/62500)⟩⟩, ⟨.polynomial 28, [112, 76, 109, 88, 111, 78, 36], ⟨47, true, (49227/500000)⟩⟩, ⟨.polynomial 29, [72, 69, 60, 81, 71, 70, 30], ⟨479, true, (47509/500000)⟩⟩, ⟨.polynomial 30, [102, 64, 91, 14, 99, 84, 32], ⟨236, true, (24157/250000)⟩⟩, ⟨.polynomial 31, [11, 111, 96], ⟨25, true, (94003/250000)⟩⟩]
def state3 : List Endpoint := [⟨25, true, (94003/250000)⟩, ⟨236, true, (24157/250000)⟩, ⟨479, true, (47509/500000)⟩, ⟨47, true, (49227/500000)⟩, ⟨46, true, (7221/62500)⟩, ⟨567, true, (106933/1000000)⟩, ⟨369, true, (129947/1000000)⟩, ⟨367, true, (10521/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [3, 112, 82], ⟨45, true, (142227/500000)⟩⟩, ⟨.polynomial 33, [5, 16, 77], ⟨48, true, (315319/1000000)⟩⟩, ⟨.polynomial 34, [55, 114, 7], ⟨67, false, (12251/25000)⟩⟩, ⟨.polynomial 35, [13, 12, 66], ⟨89, true, (369703/1000000)⟩⟩, ⟨.polynomial 36, [5, 105, 97], ⟨234, true, (70657/250000)⟩⟩, ⟨.polynomial 37, [102, 25, 78], ⟨125, true, (71909/200000)⟩⟩, ⟨.polynomial 38, [99, 12, 30], ⟨349, true, (65251/200000)⟩⟩, ⟨.polynomial 39, [32, 83, 21], ⟨148, true, (193443/500000)⟩⟩]
def state4 : List Endpoint := [⟨148, true, (193443/500000)⟩, ⟨349, true, (65251/200000)⟩, ⟨125, true, (71909/200000)⟩, ⟨234, true, (70657/250000)⟩, ⟨89, true, (369703/1000000)⟩, ⟨67, false, (12251/25000)⟩, ⟨48, true, (315319/1000000)⟩, ⟨45, true, (142227/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨148, true, (193443/500000)⟩, ⟨349, true, (65251/200000)⟩, ⟨125, true, (71909/200000)⟩, ⟨234, true, (70657/250000)⟩, ⟨89, true, (369703/1000000)⟩, ⟨67, false, (12251/25000)⟩, ⟨48, true, (315319/1000000)⟩, ⟨45, true, (142227/500000)⟩, ⟨25, true, (94003/250000)⟩, ⟨479, true, (47509/500000)⟩, ⟨47, true, (49227/500000)⟩, ⟨46, true, (7221/62500)⟩, ⟨369, true, (129947/1000000)⟩, ⟨367, true, (10521/100000)⟩, ⟨67, true, (4779/40000)⟩, ⟨79, true, (50921/500000)⟩, ⟨37, true, (244797/1000000)⟩, ⟨136, true, (77507/500000)⟩, ⟨68, true, (106783/1000000)⟩, ⟨178, true, (137467/1000000)⟩, ⟨137, true, (106021/500000)⟩, ⟨127, true, (34709/200000)⟩, ⟨14, true, (70157/500000)⟩, ⟨359, true, (2084/15625)⟩, ⟨146, true, (41481/250000)⟩, ⟨138, true, (50263/500000)⟩, ⟨235, true, (8469/40000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨148, false, (349639874377/500000000000)⟩, ⟨458, false, (37018645203/100000000000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (49519146873/62500000000)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨125, false, (50503881557/62500000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨238, false, (284757835407/1000000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨56, false, (689972488147/1000000000000)⟩, ⟨49, false, (103026740411/125000000000)⟩, ⟨48, false, (681571/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨39, false, (824805142219/1000000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨34, false, (774410216661/1000000000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨25, false, (42092345017/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨34, true, (351733121403/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 16, 17, 19, 21, 23, 25, 27, 28, 29, 30, 33, 34, 35, 38, 40, 41, 43, 44, 45, 46, 47, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 78, 80, 81, 83, 84, 88, 89, 90, 91, 92, 95, 96, 97, 99, 101, 102, 103, 105, 109, 110, 111, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [65, 9, 59], ⟨149, true, (140509/500000)⟩⟩, ⟨.polynomial 41, [20, 60, 56], ⟨189, true, (323467/1000000)⟩⟩, ⟨.polynomial 42, [18, 7], ⟨36, true, (127533/1000000)⟩⟩, ⟨.polynomial 43, [66, 35], ⟨578, true, (4451/25000)⟩⟩, ⟨.polynomial 44, [7], ⟨123, true, (70657/250000)⟩⟩, ⟨.polynomial 45, [74], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,9, false⟩, [58, 80, 17, 3, 56, 53], ⟨69, false, (90707/125000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [56, 74, 92, 17, 88, 6, 68], ⟨179, true, (1868/15625)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (1868/15625)⟩, ⟨69, false, (90707/125000)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (70657/250000)⟩, ⟨578, true, (4451/25000)⟩, ⟨36, true, (127533/1000000)⟩, ⟨189, true, (323467/1000000)⟩, ⟨149, true, (140509/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [56, 72, 26, 19, 100, 11, 88], ⟨236, true, (122709/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 66, 24, 23, 16, 77, 75], ⟨457, true, (3673/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [54, 84, 88, 1, 18, 99, 17], ⟨56, true, (338907/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,1, true⟩, [55, 85, 89, 2, 102, 99, 33], ⟨16, true, (25683/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 2,8, true⟩, [56, 86, 90, 3, 92, 51], ⟨268, false, (99081/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [57, 87, 91, 4, 8, 7], ⟨136, false, (452141/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [58, 88, 92, 5, 35, 34, 79], ⟨167, true, (62057/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [53, 77, 36, 92, 93, 83, 39], ⟨467, true, (6337/62500)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (6337/62500)⟩, ⟨167, true, (62057/500000)⟩, ⟨136, false, (452141/1000000)⟩, ⟨268, false, (99081/250000)⟩, ⟨16, true, (25683/250000)⟩, ⟨56, true, (338907/1000000)⟩, ⟨457, true, (3673/31250)⟩, ⟨236, true, (122709/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,9, false⟩, [10, 40, 33, 90, 66, 63, 97], ⟨69, false, (706293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [11, 41, 34, 91, 18, 16], ⟨469, true, (3479/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 5,9, false⟩, [12, 42, 35, 92, 41, 84, 79], ⟨569, true, (102291/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,8, true⟩, [13, 43, 36, 93, 44, 50], ⟨168, false, (212511/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [14, 44, 37, 94, 54, 50], ⟨169, false, (553233/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [54, 83, 86, 11, 32, 10, 9], ⟨67, true, (76113/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [55, 84, 87, 12, 25, 48, 17], ⟨237, true, (243633/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [56, 85, 88, 13, 102, 25], ⟨127, true, (11079/62500)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (11079/62500)⟩, ⟨237, true, (243633/1000000)⟩, ⟨67, true, (76113/500000)⟩, ⟨169, false, (553233/1000000)⟩, ⟨168, false, (212511/500000)⟩, ⟨569, true, (102291/1000000)⟩, ⟨469, true, (3479/31250)⟩, ⟨69, false, (706293/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [57, 86, 89, 14, 60, 18], ⟨347, false, (105309/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [58, 87, 90, 15, 98, 96, 50], ⟨378, true, (9489/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [59, 88, 91, 16, 58, 57], ⟨478, false, (9897/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [57, 19, 36, 92, 33, 109, 31], ⟨78, true, (102409/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,9, true⟩, [58, 20, 37, 93, 58], ⟨479, false, (127639/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [59, 21, 38, 94, 29, 27], ⟨178, true, (163169/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [3, 88, 94, 14, 120, 46, 117], ⟨36, true, (170153/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [4, 89, 95, 15, 34, 8, 111], ⟨236, true, (156947/1000000)⟩⟩]
def state8 : List Endpoint := [⟨236, true, (156947/1000000)⟩, ⟨36, true, (170153/1000000)⟩, ⟨178, true, (163169/1000000)⟩, ⟨479, false, (127639/500000)⟩, ⟨78, true, (102409/500000)⟩, ⟨478, false, (9897/20000)⟩, ⟨378, true, (9489/100000)⟩, ⟨347, false, (105309/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨236, true, (156947/1000000)⟩, ⟨36, true, (170153/1000000)⟩, ⟨178, true, (163169/1000000)⟩, ⟨479, false, (127639/500000)⟩, ⟨78, true, (102409/500000)⟩, ⟨478, false, (9897/20000)⟩, ⟨378, true, (9489/100000)⟩, ⟨347, false, (105309/200000)⟩, ⟨127, true, (11079/62500)⟩, ⟨67, true, (76113/500000)⟩, ⟨169, false, (553233/1000000)⟩, ⟨168, false, (212511/500000)⟩, ⟨569, true, (102291/1000000)⟩, ⟨469, true, (3479/31250)⟩, ⟨69, false, (706293/1000000)⟩, ⟨467, true, (6337/62500)⟩, ⟨167, true, (62057/500000)⟩, ⟨136, false, (452141/1000000)⟩, ⟨268, false, (99081/250000)⟩, ⟨179, true, (1868/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (70657/250000)⟩, ⟨578, true, (4451/25000)⟩, ⟨148, true, (193443/500000)⟩, ⟨25, true, (94003/250000)⟩, ⟨479, true, (47509/500000)⟩, ⟨46, true, (7221/62500)⟩, ⟨369, true, (129947/1000000)⟩, ⟨367, true, (10521/100000)⟩, ⟨79, true, (50921/500000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨138, true, (50263/500000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨148, false, (349639874377/500000000000)⟩, ⟨458, false, (37018645203/100000000000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (49519146873/62500000000)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨238, false, (284757835407/1000000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨56, false, (689972488147/1000000000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨25, false, (42092345017/62500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 24, 26, 27, 28, 32, 40, 41, 43, 44, 45, 47, 52, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 81, 83, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117, 118, 119, 121, 123, 124] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [5, 59, 63, 15, 72, 30, 32], ⟨136, true, (40521/200000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 59, 20, 17, 68, 67, 66], ⟨457, true, (124267/1000000)⟩⟩, ⟨.polynomial 46, [23, 49], ⟨128, true, (249599/1000000)⟩⟩, ⟨.polynomial 47, [4, 29, 74], ⟨34, true, (378689/1000000)⟩⟩, ⟨.polynomial 48, [85, 8, 26], ⟨58, true, (237929/500000)⟩⟩, ⟨.polynomial 49, [14, 34, 63], ⟨69, true, (86767/250000)⟩⟩, ⟨.polynomial 50, [10, 35, 62], ⟨89, true, (19983/50000)⟩⟩, ⟨.polynomial 1, [7, 82, 78], ⟨234, true, (342947/1000000)⟩⟩]
def state9 : List Endpoint := [⟨234, true, (342947/1000000)⟩, ⟨89, true, (19983/50000)⟩, ⟨69, true, (86767/250000)⟩, ⟨58, true, (237929/500000)⟩, ⟨34, true, (378689/1000000)⟩, ⟨128, true, (249599/1000000)⟩, ⟨457, true, (124267/1000000)⟩, ⟨136, true, (40521/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 51, [82, 16, 70], ⟨125, true, (5676/15625)⟩⟩, ⟨.polynomial 52, [80, 37, 24], ⟨347, true, (149801/500000)⟩⟩, ⟨.polynomial 53, [8, 74, 72], ⟨145, true, (310267/1000000)⟩⟩, ⟨.polynomial 2, [75, 36, 30], ⟨149, true, (30757/100000)⟩⟩, ⟨.polynomial 54, [27, 75, 71], ⟨478, true, (8981/31250)⟩⟩, ⟨.polynomial 55, [76, 26, 70], ⟨489, true, (18583/62500)⟩⟩, ⟨.polynomial 56, [30, 33, 72], ⟨169, true, (168333/500000)⟩⟩, ⟨.polynomial 57, [17, 34, 71], ⟨189, true, (375721/1000000)⟩⟩]
def state10 : List Endpoint := [⟨189, true, (375721/1000000)⟩, ⟨169, true, (168333/500000)⟩, ⟨489, true, (18583/62500)⟩, ⟨478, true, (8981/31250)⟩, ⟨149, true, (30757/100000)⟩, ⟨145, true, (310267/1000000)⟩, ⟨347, true, (149801/500000)⟩, ⟨125, true, (5676/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [8, 85, 37, 89, 36], ⟨235, true, (307721/1000000)⟩⟩, ⟨.polynomial 5, [38, 87, 94, 89, 66], ⟨138, true, (63511/500000)⟩⟩, ⟨.polynomial 59, [10, 7, 94, 91, 38], ⟨245, true, (62073/250000)⟩⟩, ⟨.polynomial 60, [11, 83, 95, 9, 39], ⟨247, true, (66343/250000)⟩⟩, ⟨.polynomial 8, [104, 94, 101, 3, 75], ⟨357, true, (29341/250000)⟩⟩, ⟨.polynomial 61, [2, 82, 12, 86, 60], ⟨259, true, (121571/1000000)⟩⟩, ⟨.polynomial 10, [107, 10, 100, 98, 65], ⟨14, true, (18157/125000)⟩⟩, ⟨.polynomial 62, [108, 7, 101, 20, 66], ⟨18, true, (54083/500000)⟩⟩]
def state11 : List Endpoint := [⟨18, true, (54083/500000)⟩, ⟨14, true, (18157/125000)⟩, ⟨259, true, (121571/1000000)⟩, ⟨357, true, (29341/250000)⟩, ⟨247, true, (66343/250000)⟩, ⟨245, true, (62073/250000)⟩, ⟨138, true, (63511/500000)⟩, ⟨235, true, (307721/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [100, 86, 15, 88, 63], ⟨127, true, (178003/1000000)⟩⟩, ⟨.polynomial 63, [89, 9, 48, 44, 61], ⟨178, true, (43389/250000)⟩⟩, ⟨.polynomial 64, [97, 11, 53, 57, 43], ⟨469, true, (23387/200000)⟩⟩, ⟨.polynomial 65, [9, 84, 95, 11, 38], ⟨389, true, (55003/500000)⟩⟩, ⟨.polynomial 66, [93, 84, 14, 88, 31], ⟨589, true, (142199/1000000)⟩⟩, ⟨.polynomial 67, [88, 21, 35, 104, 97, 9, 73], ⟨367, true, (21911/200000)⟩⟩, ⟨.polynomial 16, [87, 26, 23, 101, 24, 100, 71], ⟨68, true, (1321/10000)⟩⟩, ⟨.polynomial 68, [47, 101, 90, 103, 5, 102, 38], ⟨168, true, (18321/125000)⟩⟩]
def state12 : List Endpoint := [⟨168, true, (18321/125000)⟩, ⟨68, true, (1321/10000)⟩, ⟨367, true, (21911/200000)⟩, ⟨589, true, (142199/1000000)⟩, ⟨389, true, (55003/500000)⟩, ⟨469, true, (23387/200000)⟩, ⟨178, true, (43389/250000)⟩, ⟨127, true, (178003/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [56, 96, 106, 9, 113, 108, 71], ⟨27, true, (209413/1000000)⟩⟩, ⟨.polynomial 20, [117, 97, 12, 10, 114, 105, 72], ⟨37, true, (250013/1000000)⟩⟩, ⟨.polynomial 21, [115, 57, 56, 11, 29, 98, 73], ⟨78, true, (7087/31250)⟩⟩, ⟨.polynomial 22, [116, 23, 95, 12, 115, 99, 74], ⟨79, true, (13563/125000)⟩⟩, ⟨.polynomial 25, [104, 24, 93, 108, 8, 67, 73], ⟨369, true, (68891/500000)⟩⟩, ⟨.polynomial 26, [95, 26, 97, 68, 49, 101, 73], ⟨567, true, (28749/250000)⟩⟩, ⟨.polynomial 27, [124, 104, 122, 113, 62, 109, 86], ⟨46, true, (12719/100000)⟩⟩, ⟨.polynomial 29, [26, 100, 95, 28, 25, 101, 74], ⟨479, true, (101601/1000000)⟩⟩]
def state13 : List Endpoint := [⟨479, true, (101601/1000000)⟩, ⟨46, true, (12719/100000)⟩, ⟨567, true, (28749/250000)⟩, ⟨369, true, (68891/500000)⟩, ⟨79, true, (13563/125000)⟩, ⟨78, true, (7087/31250)⟩, ⟨37, true, (250013/1000000)⟩, ⟨27, true, (209413/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨479, true, (101601/1000000)⟩, ⟨46, true, (12719/100000)⟩, ⟨567, true, (28749/250000)⟩, ⟨369, true, (68891/500000)⟩, ⟨79, true, (13563/125000)⟩, ⟨78, true, (7087/31250)⟩, ⟨37, true, (250013/1000000)⟩, ⟨27, true, (209413/1000000)⟩, ⟨168, true, (18321/125000)⟩, ⟨68, true, (1321/10000)⟩, ⟨367, true, (21911/200000)⟩, ⟨589, true, (142199/1000000)⟩, ⟨389, true, (55003/500000)⟩, ⟨469, true, (23387/200000)⟩, ⟨178, true, (43389/250000)⟩, ⟨127, true, (178003/1000000)⟩, ⟨18, true, (54083/500000)⟩, ⟨14, true, (18157/125000)⟩, ⟨259, true, (121571/1000000)⟩, ⟨138, true, (63511/500000)⟩, ⟨235, true, (307721/1000000)⟩, ⟨169, true, (168333/500000)⟩, ⟨489, true, (18583/62500)⟩, ⟨478, true, (8981/31250)⟩, ⟨145, true, (310267/1000000)⟩, ⟨234, true, (342947/1000000)⟩, ⟨89, true, (19983/50000)⟩, ⟨457, true, (124267/1000000)⟩, ⟨136, true, (40521/200000)⟩, ⟨236, true, (156947/1000000)⟩, ⟨36, true, (170153/1000000)⟩, ⟨478, false, (9897/20000)⟩, ⟨347, false, (105309/200000)⟩, ⟨67, true, (76113/500000)⟩, ⟨69, false, (706293/1000000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨179, true, (1868/15625)⟩, ⟨134, false, (721/1000)⟩, ⟨123, true, (70657/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨148, false, (349639874377/500000000000)⟩, ⟨458, false, (37018645203/100000000000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨238, false, (284757835407/1000000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨56, false, (689972488147/1000000000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 25, 26, 27, 29, 32, 33, 38, 39, 40, 41, 45, 47, 49, 54, 55, 58, 59, 60, 61, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 69, [25, 8, 82, 74, 39, 70, 38], ⟨268, true, (87407/500000)⟩⟩, ⟨.polynomial 70, [79, 67, 72, 75, 41, 71, 33], ⟨168, true, (14787/100000)⟩⟩, ⟨.polynomial 71, [19, 65, 73, 28, 87, 24, 45], ⟨47, true, (113519/1000000)⟩⟩, ⟨.polynomial 31, [10, 90, 83], ⟨25, true, (395413/1000000)⟩⟩, ⟨.polynomial 72, [34, 5, 81], ⟨34, true, (390343/1000000)⟩⟩, ⟨.polynomial 32, [2, 92, 32], ⟨45, true, (165393/500000)⟩⟩, ⟨.polynomial 33, [7, 15, 76], ⟨48, true, (35229/100000)⟩⟩, ⟨.polynomial 35, [12, 11, 70], ⟨89, true, (6692/15625)⟩⟩]
def state14 : List Endpoint := [⟨89, true, (6692/15625)⟩, ⟨48, true, (35229/100000)⟩, ⟨45, true, (165393/500000)⟩, ⟨34, true, (390343/1000000)⟩, ⟨25, true, (395413/1000000)⟩, ⟨47, true, (113519/1000000)⟩, ⟨168, true, (14787/100000)⟩, ⟨268, true, (87407/500000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 37, [88, 23, 77], ⟨125, true, (364003/1000000)⟩⟩, ⟨.polynomial 73, [86, 19, 44], ⟨347, true, (303947/1000000)⟩⟩, ⟨.polynomial 38, [87, 13, 23], ⟨349, true, (347717/1000000)⟩⟩, ⟨.polynomial 39, [52, 81, 9], ⟨148, true, (203397/500000)⟩⟩, ⟨.polynomial 40, [83, 12, 49], ⟨149, true, (314153/1000000)⟩⟩, ⟨.polynomial 41, [27, 50, 76], ⟨189, true, (96527/250000)⟩⟩, ⟨.polynomial 43, [37, 61], ⟨578, true, (36679/200000)⟩⟩, ⟨.polynomial 44, [40], ⟨123, true, (342947/1000000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (342947/1000000)⟩, ⟨578, true, (36679/200000)⟩, ⟨189, true, (96527/250000)⟩, ⟨149, true, (314153/1000000)⟩, ⟨148, true, (203397/500000)⟩, ⟨349, true, (347717/1000000)⟩, ⟨347, true, (303947/1000000)⟩, ⟨125, true, (364003/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 45, [40], ⟨134, false, (689733/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [76, 19, 50, 104, 101, 85, 38], ⟨179, true, (125843/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [52, 83, 22, 51, 12, 91, 90], ⟨457, true, (12431/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [76, 96, 100, 48, 15, 109, 13], ⟨56, true, (186909/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [77, 97, 101, 49, 4, 3], ⟨136, false, (421219/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [78, 98, 102, 50, 36, 61, 92], ⟨167, true, (124809/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [74, 92, 21, 103, 113, 39, 38], ⟨16, true, (22133/200000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,9, false⟩, [75, 93, 22, 104, 41, 95, 34], ⟨569, true, (26279/250000)⟩⟩]
def state16 : List Endpoint := [⟨569, true, (26279/250000)⟩, ⟨16, true, (22133/200000)⟩, ⟨167, true, (124809/1000000)⟩, ⟨136, false, (421219/1000000)⟩, ⟨56, true, (186909/500000)⟩, ⟨457, true, (12431/100000)⟩, ⟨179, true, (125843/1000000)⟩, ⟨134, false, (689733/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [7, 65, 52, 101, 85, 84, 112], ⟨56, false, (134871/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [8, 66, 53, 102, 14, 12], ⟨469, true, (63003/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,8, true⟩, [9, 67, 54, 103, 45, 72], ⟨168, false, (50777/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 68, 55, 104, 76, 72], ⟨169, false, (531703/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [76, 97, 99, 9, 29, 8, 5], ⟨67, true, (83131/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [77, 98, 100, 10, 54, 49, 13], ⟨237, true, (324083/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [78, 99, 101, 11, 112, 21], ⟨127, true, (3563/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [79, 100, 102, 12, 81, 14], ⟨347, false, (507709/1000000)⟩⟩]
def state17 : List Endpoint := [⟨347, false, (507709/1000000)⟩, ⟨127, true, (3563/20000)⟩, ⟨237, true, (324083/1000000)⟩, ⟨67, true, (83131/500000)⟩, ⟨169, false, (531703/1000000)⟩, ⟨168, false, (50777/125000)⟩, ⟨469, true, (63003/500000)⟩, ⟨56, false, (134871/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨347, false, (507709/1000000)⟩, ⟨127, true, (3563/20000)⟩, ⟨237, true, (324083/1000000)⟩, ⟨67, true, (83131/500000)⟩, ⟨169, false, (531703/1000000)⟩, ⟨168, false, (50777/125000)⟩, ⟨469, true, (63003/500000)⟩, ⟨56, false, (134871/200000)⟩, ⟨569, true, (26279/250000)⟩, ⟨167, true, (124809/1000000)⟩, ⟨136, false, (421219/1000000)⟩, ⟨179, true, (125843/1000000)⟩, ⟨134, false, (689733/1000000)⟩, ⟨123, true, (342947/1000000)⟩, ⟨578, true, (36679/200000)⟩, ⟨189, true, (96527/250000)⟩, ⟨148, true, (203397/500000)⟩, ⟨347, true, (303947/1000000)⟩, ⟨89, true, (6692/15625)⟩, ⟨48, true, (35229/100000)⟩, ⟨34, true, (390343/1000000)⟩, ⟨25, true, (395413/1000000)⟩, ⟨479, true, (101601/1000000)⟩, ⟨46, true, (12719/100000)⟩, ⟨369, true, (68891/500000)⟩, ⟨79, true, (13563/125000)⟩, ⟨37, true, (250013/1000000)⟩, ⟨389, true, (55003/500000)⟩, ⟨18, true, (54083/500000)⟩, ⟨14, true, (18157/125000)⟩, ⟨138, true, (63511/500000)⟩, ⟨478, true, (8981/31250)⟩, ⟨145, true, (310267/1000000)⟩, ⟨234, true, (342947/1000000)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨238, false, (284757835407/1000000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 16, 17, 18, 20, 22, 24, 25, 27, 28, 32, 33, 35, 36, 38, 44, 48, 49, 51, 55, 56, 57, 63, 67, 68, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [42, 11, 22, 65, 19, 28, 18], ⟨78, true, (23747/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [43, 12, 23, 66, 71, 31, 28], ⟨378, true, (103769/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [44, 13, 24, 67, 18, 17], ⟨178, true, (186179/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [37, 63, 67, 38, 23, 29, 86], ⟨36, true, (178389/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [38, 64, 68, 39, 37, 6, 81], ⟨236, true, (91701/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [39, 65, 69, 40, 77, 42, 35], ⟨136, true, (109571/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [10, 65, 17, 15, 38, 73, 72], ⟨457, true, (65501/500000)⟩⟩, ⟨.polynomial 46, [20, 57], ⟨128, true, (302869/1000000)⟩⟩]
def state18 : List Endpoint := [⟨128, true, (302869/1000000)⟩, ⟨457, true, (65501/500000)⟩, ⟨136, true, (109571/500000)⟩, ⟨236, true, (91701/500000)⟩, ⟨36, true, (178389/1000000)⟩, ⟨178, true, (186179/1000000)⟩, ⟨378, true, (103769/1000000)⟩, ⟨78, true, (23747/100000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 47, [4, 31, 79], ⟨34, true, (398579/1000000)⟩⟩, ⟨.polynomial 48, [90, 8, 23], ⟨58, true, (102773/200000)⟩⟩, ⟨.polynomial 50, [9, 35, 67], ⟨89, true, (219487/500000)⟩⟩, ⟨.polynomial 1, [6, 86, 82], ⟨234, true, (184701/500000)⟩⟩, ⟨.polynomial 51, [86, 13, 75], ⟨125, true, (7283/20000)⟩⟩, ⟨.polynomial 74, [84, 37, 19], ⟨349, true, (89197/250000)⟩⟩, ⟨.polynomial 53, [7, 79, 77], ⟨145, true, (158501/500000)⟩⟩, ⟨.polynomial 2, [80, 37, 26], ⟨149, true, (80111/250000)⟩⟩]
def state19 : List Endpoint := [⟨149, true, (80111/250000)⟩, ⟨145, true, (158501/500000)⟩, ⟨349, true, (89197/250000)⟩, ⟨125, true, (7283/20000)⟩, ⟨234, true, (184701/500000)⟩, ⟨89, true, (219487/500000)⟩, ⟨58, true, (102773/200000)⟩, ⟨34, true, (398579/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 55, [80, 22, 74], ⟨489, true, (156003/500000)⟩⟩, ⟨.polynomial 56, [26, 28, 76], ⟨169, true, (85913/250000)⟩⟩, ⟨.polynomial 57, [15, 29, 75], ⟨189, true, (202511/500000)⟩⟩, ⟨.polynomial 58, [7, 88, 32, 92, 31], ⟨235, true, (44263/125000)⟩⟩, ⟨.polynomial 5, [33, 90, 97, 92, 72], ⟨138, true, (5457/40000)⟩⟩, ⟨.polynomial 60, [9, 86, 97, 38, 33], ⟨247, true, (284321/1000000)⟩⟩, ⟨.polynomial 75, [10, 6, 98, 8, 34], ⟨249, true, (55863/125000)⟩⟩, ⟨.polynomial 76, [108, 95, 52, 36, 71], ⟨13, true, (11469/100000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (11469/100000)⟩, ⟨249, true, (55863/125000)⟩, ⟨247, true, (284321/1000000)⟩, ⟨138, true, (5457/40000)⟩, ⟨235, true, (44263/125000)⟩, ⟨189, true, (202511/500000)⟩, ⟨169, true, (85913/250000)⟩, ⟨489, true, (156003/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 10, [109, 8, 102, 100, 70], ⟨14, true, (147483/1000000)⟩⟩, ⟨.polynomial 62, [110, 6, 103, 17, 71], ⟨18, true, (122449/1000000)⟩⟩, ⟨.polynomial 11, [102, 89, 13, 91, 69], ⟨127, true, (178179/1000000)⟩⟩, ⟨.polynomial 63, [92, 8, 43, 38, 69], ⟨178, true, (189939/1000000)⟩⟩, ⟨.polynomial 64, [99, 10, 52, 66, 38], ⟨469, true, (32537/250000)⟩⟩, ⟨.polynomial 65, [8, 87, 97, 10, 34], ⟨389, true, (3099/25000)⟩⟩, ⟨.polynomial 67, [90, 18, 28, 105, 98, 8, 77], ⟨367, true, (29503/250000)⟩⟩, ⟨.polynomial 77, [99, 8, 89, 19, 1, 106, 78], ⟨369, true, (146487/1000000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (146487/1000000)⟩, ⟨367, true, (29503/250000)⟩, ⟨389, true, (3099/25000)⟩, ⟨469, true, (32537/250000)⟩, ⟨178, true, (189939/1000000)⟩, ⟨127, true, (178179/1000000)⟩, ⟨18, true, (122449/1000000)⟩, ⟨14, true, (147483/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 78, [35, 102, 92, 23, 31, 103, 32], ⟨68, true, (146963/1000000)⟩⟩, ⟨.polynomial 68, [42, 103, 93, 105, 5, 104, 33], ⟨168, true, (77567/500000)⟩⟩, ⟨.polynomial 19, [55, 99, 108, 9, 115, 110, 77], ⟨27, true, (13357/62500)⟩⟩, ⟨.polynomial 21, [116, 51, 49, 10, 25, 100, 78], ⟨78, true, (240833/1000000)⟩⟩, ⟨.polynomial 22, [117, 20, 97, 11, 116, 101, 79], ⟨79, true, (55753/500000)⟩⟩, ⟨.polynomial 26, [96, 22, 98, 75, 45, 102, 79], ⟨567, true, (3653/31250)⟩⟩, ⟨.polynomial 27, [124, 105, 122, 113, 59, 109, 89], ⟨46, true, (12963/100000)⟩⟩, ⟨.polynomial 29, [70, 101, 96, 24, 22, 102, 80], ⟨479, true, (3251/31250)⟩⟩]
def state22 : List Endpoint := [⟨479, true, (3251/31250)⟩, ⟨46, true, (12963/100000)⟩, ⟨567, true, (3653/31250)⟩, ⟨79, true, (55753/500000)⟩, ⟨78, true, (240833/1000000)⟩, ⟨27, true, (13357/62500)⟩, ⟨168, true, (77567/500000)⟩, ⟨68, true, (146963/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨479, true, (3251/31250)⟩, ⟨46, true, (12963/100000)⟩, ⟨567, true, (3653/31250)⟩, ⟨79, true, (55753/500000)⟩, ⟨78, true, (240833/1000000)⟩, ⟨27, true, (13357/62500)⟩, ⟨168, true, (77567/500000)⟩, ⟨68, true, (146963/1000000)⟩, ⟨369, true, (146487/1000000)⟩, ⟨367, true, (29503/250000)⟩, ⟨389, true, (3099/25000)⟩, ⟨469, true, (32537/250000)⟩, ⟨178, true, (189939/1000000)⟩, ⟨127, true, (178179/1000000)⟩, ⟨18, true, (122449/1000000)⟩, ⟨14, true, (147483/1000000)⟩, ⟨13, true, (11469/100000)⟩, ⟨138, true, (5457/40000)⟩, ⟨235, true, (44263/125000)⟩, ⟨189, true, (202511/500000)⟩, ⟨169, true, (85913/250000)⟩, ⟨489, true, (156003/500000)⟩, ⟨145, true, (158501/500000)⟩, ⟨234, true, (184701/500000)⟩, ⟨89, true, (219487/500000)⟩, ⟨457, true, (65501/500000)⟩, ⟨136, true, (109571/500000)⟩, ⟨236, true, (91701/500000)⟩, ⟨36, true, (178389/1000000)⟩, ⟨67, true, (83131/500000)⟩, ⟨56, false, (134871/200000)⟩, ⟨179, true, (125843/1000000)⟩, ⟨134, false, (689733/1000000)⟩, ⟨123, true, (342947/1000000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨238, false, (284757835407/1000000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25, 28, 29, 33, 34, 35, 36, 43, 47, 51, 52, 53, 54, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 79, [23, 65, 74, 76, 33, 25, 50], ⟨357, true, (1859/12500)⟩⟩, ⟨.polynomial 69, [24, 7, 79, 71, 34, 67, 33], ⟨268, true, (201081/1000000)⟩⟩, ⟨.polynomial 71, [17, 61, 69, 26, 83, 23, 44], ⟨47, true, (121097/1000000)⟩⟩, ⟨.polynomial 80, [26, 22, 81, 13, 36, 24, 35], ⟨289, true, (93539/200000)⟩⟩, ⟨.polynomial 31, [9, 87, 80], ⟨25, true, (12491/31250)⟩⟩, ⟨.polynomial 72, [33, 6, 78], ⟨34, true, (401019/1000000)⟩⟩, ⟨.polynomial 32, [3, 89, 31], ⟨45, true, (345099/1000000)⟩⟩, ⟨.polynomial 33, [8, 14, 73], ⟨48, true, (369593/1000000)⟩⟩]
def state23 : List Endpoint := [⟨48, true, (369593/1000000)⟩, ⟨45, true, (345099/1000000)⟩, ⟨34, true, (401019/1000000)⟩, ⟨25, true, (12491/31250)⟩, ⟨289, true, (93539/200000)⟩, ⟨47, true, (121097/1000000)⟩, ⟨268, true, (201081/1000000)⟩, ⟨357, true, (1859/12500)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 35, [12, 11, 67], ⟨89, true, (445339/1000000)⟩⟩, ⟨.polynomial 37, [85, 22, 74], ⟨125, true, (364179/1000000)⟩⟩, ⟨.polynomial 73, [83, 19, 47], ⟨347, true, (78101/250000)⟩⟩, ⟨.polynomial 38, [84, 19, 22], ⟨349, true, (73927/200000)⟩⟩, ⟨.polynomial 39, [52, 78, 18], ⟨148, true, (207029/500000)⟩⟩, ⟨.polynomial 40, [80, 13, 44], ⟨149, true, (2583/8000)⟩⟩, ⟨.polynomial 41, [26, 45, 73], ⟨189, true, (204391/500000)⟩⟩, ⟨.polynomial 44, [38], ⟨123, true, (184701/500000)⟩⟩]
def state24 : List Endpoint := [⟨123, true, (184701/500000)⟩, ⟨189, true, (204391/500000)⟩, ⟨149, true, (2583/8000)⟩, ⟨148, true, (207029/500000)⟩, ⟨349, true, (73927/200000)⟩, ⟨347, true, (78101/250000)⟩, ⟨125, true, (364179/1000000)⟩, ⟨89, true, (445339/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 45, [38], ⟨134, false, (341499/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [47, 19, 46, 100, 97, 81, 37], ⟨179, true, (127567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [72, 91, 95, 45, 13, 104, 11], ⟨56, true, (192169/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [73, 92, 96, 46, 3, 2], ⟨136, false, (20623/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [74, 93, 97, 47, 33, 59, 87], ⟨167, true, (31209/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [70, 87, 19, 98, 108, 36, 35], ⟨16, true, (5797/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [71, 88, 20, 99, 98, 47, 56], ⟨567, true, (29971/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [6, 63, 49, 96, 80, 79, 107], ⟨56, false, (26701/40000)⟩⟩]
def state25 : List Endpoint := [⟨56, false, (26701/40000)⟩, ⟨567, true, (29971/250000)⟩, ⟨16, true, (5797/50000)⟩, ⟨167, true, (31209/250000)⟩, ⟨136, false, (20623/50000)⟩, ⟨56, true, (192169/500000)⟩, ⟨179, true, (127567/1000000)⟩, ⟨134, false, (341499/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [7, 64, 50, 97, 77, 75, 14], ⟨256, false, (281689/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [8, 65, 51, 98, 13, 11], ⟨469, true, (133761/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 66, 52, 99, 72, 70], ⟨169, false, (524763/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [72, 92, 94, 52, 21, 113, 43], ⟨37, true, (256593/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [73, 93, 95, 53, 29, 9, 6], ⟨67, true, (10751/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [74, 94, 96, 54, 52, 47, 13], ⟨237, true, (90357/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [75, 95, 97, 55, 108, 20], ⟨127, true, (35637/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [76, 96, 98, 56, 78, 14], ⟨347, false, (125913/250000)⟩⟩]
def state26 : List Endpoint := [⟨347, false, (125913/250000)⟩, ⟨127, true, (35637/200000)⟩, ⟨237, true, (90357/250000)⟩, ⟨67, true, (10751/62500)⟩, ⟨37, true, (256593/1000000)⟩, ⟨169, false, (524763/1000000)⟩, ⟨469, true, (133761/1000000)⟩, ⟨256, false, (281689/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨347, false, (125913/250000)⟩, ⟨127, true, (35637/200000)⟩, ⟨237, true, (90357/250000)⟩, ⟨67, true, (10751/62500)⟩, ⟨37, true, (256593/1000000)⟩, ⟨169, false, (524763/1000000)⟩, ⟨469, true, (133761/1000000)⟩, ⟨256, false, (281689/500000)⟩, ⟨56, false, (26701/40000)⟩, ⟨567, true, (29971/250000)⟩, ⟨167, true, (31209/250000)⟩, ⟨136, false, (20623/50000)⟩, ⟨179, true, (127567/1000000)⟩, ⟨134, false, (341499/500000)⟩, ⟨123, true, (184701/500000)⟩, ⟨189, true, (204391/500000)⟩, ⟨148, true, (207029/500000)⟩, ⟨347, true, (78101/250000)⟩, ⟨89, true, (445339/1000000)⟩, ⟨48, true, (369593/1000000)⟩, ⟨34, true, (401019/1000000)⟩, ⟨25, true, (12491/31250)⟩, ⟨289, true, (93539/200000)⟩, ⟨357, true, (1859/12500)⟩, ⟨479, true, (3251/31250)⟩, ⟨46, true, (12963/100000)⟩, ⟨79, true, (55753/500000)⟩, ⟨369, true, (146487/1000000)⟩, ⟨389, true, (3099/25000)⟩, ⟨18, true, (122449/1000000)⟩, ⟨138, true, (5457/40000)⟩, ⟨145, true, (158501/500000)⟩, ⟨234, true, (184701/500000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨238, false, (284757835407/1000000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 19, 21, 23, 24, 26, 27, 28, 31, 32, 33, 35, 40, 42, 46, 49, 54, 55, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [43, 12, 24, 66, 19, 29, 18], ⟨78, true, (254027/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [44, 13, 25, 67, 72, 31, 29], ⟨378, true, (108811/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [45, 14, 26, 68, 18, 17], ⟨178, true, (97083/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [38, 64, 68, 39, 23, 7, 87], ⟨36, true, (2838/15625)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [39, 65, 69, 40, 36, 6, 82], ⟨236, true, (195393/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [40, 66, 70, 41, 78, 43, 35], ⟨136, true, (22501/100000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 66, 18, 16, 37, 74, 73], ⟨457, true, (66349/500000)⟩⟩, ⟨.polynomial 46, [21, 58], ⟨128, true, (326233/1000000)⟩⟩]
def state27 : List Endpoint := [⟨128, true, (326233/1000000)⟩, ⟨457, true, (66349/500000)⟩, ⟨136, true, (22501/100000)⟩, ⟨236, true, (195393/1000000)⟩, ⟨36, true, (2838/15625)⟩, ⟨178, true, (97083/500000)⟩, ⟨378, true, (108811/1000000)⟩, ⟨78, true, (254027/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [4, 33, 80], ⟨34, true, (202131/500000)⟩⟩, ⟨.polynomial 50, [8, 35, 67], ⟨89, true, (458533/1000000)⟩⟩, ⟨.polynomial 1, [5, 86, 82], ⟨234, true, (381393/1000000)⟩⟩, ⟨.polynomial 51, [86, 12, 75], ⟨125, true, (72837/200000)⟩⟩, ⟨.polynomial 74, [84, 39, 18], ⟨349, true, (5832/15625)⟩⟩, ⟨.polynomial 53, [6, 79, 77], ⟨145, true, (159349/500000)⟩⟩, ⟨.polynomial 2, [80, 38, 26], ⟨149, true, (324599/1000000)⟩⟩, ⟨.polynomial 55, [80, 21, 74], ⟨489, true, (319761/1000000)⟩⟩]
def state28 : List Endpoint := [⟨489, true, (319761/1000000)⟩, ⟨149, true, (324599/1000000)⟩, ⟨145, true, (159349/500000)⟩, ⟨349, true, (5832/15625)⟩, ⟨125, true, (72837/200000)⟩, ⟨234, true, (381393/1000000)⟩, ⟨89, true, (458533/1000000)⟩, ⟨34, true, (202131/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 56, [26, 28, 76], ⟨169, true, (345403/1000000)⟩⟩, ⟨.polynomial 57, [14, 29, 75], ⟨189, true, (414733/1000000)⟩⟩, ⟨.polynomial 58, [7, 88, 32, 92, 31], ⟨235, true, (74453/200000)⟩⟩, ⟨.polynomial 5, [33, 90, 97, 92, 72], ⟨138, true, (140549/1000000)⟩⟩, ⟨.polynomial 60, [9, 86, 97, 37, 33], ⟨247, true, (295347/1000000)⟩⟩, ⟨.polynomial 75, [10, 6, 98, 8, 34], ⟨249, true, (236041/500000)⟩⟩, ⟨.polynomial 10, [108, 7, 101, 99, 69], ⟨14, true, (74101/500000)⟩⟩, ⟨.polynomial 62, [109, 5, 102, 15, 70], ⟨18, true, (12817/100000)⟩⟩]
def state29 : List Endpoint := [⟨18, true, (12817/100000)⟩, ⟨14, true, (74101/500000)⟩, ⟨249, true, (236041/500000)⟩, ⟨247, true, (295347/1000000)⟩, ⟨138, true, (140549/1000000)⟩, ⟨235, true, (74453/200000)⟩, ⟨189, true, (414733/1000000)⟩, ⟨169, true, (345403/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 11, [101, 88, 12, 90, 68], ⟨127, true, (89093/500000)⟩⟩, ⟨.polynomial 63, [91, 7, 41, 37, 68], ⟨178, true, (195349/1000000)⟩⟩, ⟨.polynomial 64, [98, 9, 53, 65, 37], ⟨469, true, (17101/125000)⟩⟩, ⟨.polynomial 81, [105, 86, 49, 96, 64], ⟨389, true, (13157/100000)⟩⟩, ⟨.polynomial 67, [89, 17, 26, 104, 97, 7, 76], ⟨367, true, (7649/62500)⟩⟩, ⟨.polynomial 77, [98, 7, 88, 18, 1, 105, 77], ⟨369, true, (19183/125000)⟩⟩, ⟨.polynomial 78, [33, 101, 91, 21, 29, 102, 30], ⟨68, true, (38329/250000)⟩⟩, ⟨.polynomial 68, [41, 102, 92, 104, 5, 103, 31], ⟨168, true, (39347/250000)⟩⟩]
def state30 : List Endpoint := [⟨168, true, (39347/250000)⟩, ⟨68, true, (38329/250000)⟩, ⟨369, true, (19183/125000)⟩, ⟨367, true, (7649/62500)⟩, ⟨389, true, (13157/100000)⟩, ⟨469, true, (17101/125000)⟩, ⟨178, true, (195349/1000000)⟩, ⟨127, true, (89093/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨168, true, (39347/250000)⟩, ⟨68, true, (38329/250000)⟩, ⟨369, true, (19183/125000)⟩, ⟨367, true, (7649/62500)⟩, ⟨389, true, (13157/100000)⟩, ⟨469, true, (17101/125000)⟩, ⟨178, true, (195349/1000000)⟩, ⟨127, true, (89093/500000)⟩, ⟨18, true, (12817/100000)⟩, ⟨14, true, (74101/500000)⟩, ⟨138, true, (140549/1000000)⟩, ⟨235, true, (74453/200000)⟩, ⟨189, true, (414733/1000000)⟩, ⟨169, true, (345403/1000000)⟩, ⟨489, true, (319761/1000000)⟩, ⟨149, true, (324599/1000000)⟩, ⟨145, true, (159349/500000)⟩, ⟨234, true, (381393/1000000)⟩, ⟨89, true, (458533/1000000)⟩, ⟨457, true, (66349/500000)⟩, ⟨136, true, (22501/100000)⟩, ⟨236, true, (195393/1000000)⟩, ⟨36, true, (2838/15625)⟩, ⟨78, true, (254027/1000000)⟩, ⟨67, true, (10751/62500)⟩, ⟨256, false, (281689/500000)⟩, ⟨56, false, (26701/40000)⟩, ⟨567, true, (29971/250000)⟩, ⟨179, true, (127567/1000000)⟩, ⟨134, false, (341499/500000)⟩, ⟨123, true, (184701/500000)⟩, ⟨25, true, (12491/31250)⟩, ⟨357, true, (1859/12500)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨238, false, (284757835407/1000000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 21, 22, 25, 26, 27, 28, 31, 35, 39, 40, 41, 44, 45, 46, 53, 55, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 19, [31, 66, 75, 9, 82, 77, 44], ⟨27, true, (21471/100000)⟩⟩, ⟨.polynomial 20, [86, 67, 33, 10, 83, 74, 45], ⟨37, true, (52137/200000)⟩⟩, ⟨.polynomial 22, [84, 17, 64, 11, 83, 68, 46], ⟨79, true, (4499/40000)⟩⟩, ⟨.polynomial 27, [90, 71, 88, 79, 34, 75, 55], ⟨46, true, (130171/1000000)⟩⟩, ⟨.polynomial 29, [38, 67, 62, 20, 18, 68, 46], ⟨479, true, (21021/200000)⟩⟩, ⟨.polynomial 79, [22, 69, 78, 80, 35, 24, 54], ⟨357, true, (77367/500000)⟩⟩, ⟨.polynomial 69, [23, 6, 83, 75, 36, 71, 35], ⟨268, true, (210649/1000000)⟩⟩, ⟨.polynomial 71, [16, 65, 73, 25, 87, 21, 48], ⟨47, true, (999/8000)⟩⟩]
def state31 : List Endpoint := [⟨47, true, (999/8000)⟩, ⟨268, true, (210649/1000000)⟩, ⟨357, true, (77367/500000)⟩, ⟨479, true, (21021/200000)⟩, ⟨46, true, (130171/1000000)⟩, ⟨79, true, (4499/40000)⟩, ⟨37, true, (52137/200000)⟩, ⟨27, true, (21471/100000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 80, [25, 20, 85, 12, 38, 22, 37], ⟨289, true, (10141/20000)⟩⟩, ⟨.polynomial 31, [8, 91, 84], ⟨25, true, (40071/100000)⟩⟩, ⟨.polynomial 72, [32, 6, 82], ⟨34, true, (404803/1000000)⟩⟩, ⟨.polynomial 32, [3, 93, 30], ⟨45, true, (350573/1000000)⟩⟩, ⟨.polynomial 33, [8, 13, 77], ⟨48, true, (376487/1000000)⟩⟩, ⟨.polynomial 35, [36, 10, 71], ⟨89, true, (229751/500000)⟩⟩, ⟨.polynomial 37, [89, 21, 78], ⟨125, true, (182093/500000)⟩⟩, ⟨.polynomial 73, [87, 18, 51], ⟨347, true, (39597/125000)⟩⟩]
def state32 : List Endpoint := [⟨347, true, (39597/125000)⟩, ⟨125, true, (182093/500000)⟩, ⟨89, true, (229751/500000)⟩, ⟨48, true, (376487/1000000)⟩, ⟨45, true, (350573/1000000)⟩, ⟨34, true, (404803/1000000)⟩, ⟨25, true, (40071/100000)⟩, ⟨289, true, (10141/20000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 38, [88, 18, 21], ⟨349, true, (47909/125000)⟩⟩, ⟨.polynomial 39, [56, 82, 17], ⟨148, true, (52039/125000)⟩⟩, ⟨.polynomial 40, [84, 13, 46], ⟨149, true, (40709/125000)⟩⟩, ⟨.polynomial 41, [25, 47, 77], ⟨189, true, (103979/250000)⟩⟩, ⟨.polynomial 44, [37], ⟨123, true, (381393/1000000)⟩⟩, ⟨.polynomial 45, [37], ⟨134, false, (340651/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [48, 49, 46, 104, 101, 85, 35], ⟨179, true, (32041/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,6, true⟩, [77, 56, 46, 105, 80, 48, 16], ⟨267, false, (466539/1000000)⟩⟩]
def state33 : List Endpoint := [⟨267, false, (466539/1000000)⟩, ⟨179, true, (32041/250000)⟩, ⟨134, false, (340651/500000)⟩, ⟨123, true, (381393/1000000)⟩, ⟨189, true, (103979/250000)⟩, ⟨149, true, (40709/125000)⟩, ⟨148, true, (52039/125000)⟩, ⟨349, true, (47909/125000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [77, 96, 100, 45, 14, 109, 12], ⟨56, true, (388261/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [78, 97, 101, 46, 4, 3], ⟨136, false, (409423/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [79, 98, 102, 47, 33, 64, 92], ⟨167, true, (124837/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [75, 92, 20, 103, 113, 36, 35], ⟨16, true, (58979/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [76, 93, 21, 104, 103, 47, 61], ⟨567, true, (121091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [7, 68, 49, 101, 85, 84, 112], ⟨56, false, (83159/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [8, 69, 50, 102, 82, 80, 15], ⟨256, false, (562247/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [9, 70, 51, 103, 14, 12], ⟨469, true, (137797/1000000)⟩⟩]
def state34 : List Endpoint := [⟨469, true, (137797/1000000)⟩, ⟨256, false, (562247/1000000)⟩, ⟨56, false, (83159/125000)⟩, ⟨567, true, (121091/1000000)⟩, ⟨16, true, (58979/500000)⟩, ⟨167, true, (124837/1000000)⟩, ⟨136, false, (409423/1000000)⟩, ⟨56, true, (388261/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [10, 71, 52, 104, 77, 75], ⟨169, false, (261219/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [77, 97, 99, 52, 29, 8, 5], ⟨67, true, (174119/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [78, 98, 100, 53, 51, 45, 13], ⟨237, true, (94167/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [79, 99, 101, 54, 81, 13], ⟨347, false, (50263/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [79, 13, 31, 102, 23, 44, 22], ⟨78, true, (262063/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [80, 14, 32, 103, 19, 17], ⟨178, true, (19673/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [73, 99, 103, 74, 27, 36, 122], ⟨36, true, (22889/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [74, 100, 104, 75, 56, 4, 117], ⟨236, true, (20051/100000)⟩⟩]
def state35 : List Endpoint := [⟨236, true, (20051/100000)⟩, ⟨36, true, (22889/125000)⟩, ⟨178, true, (19673/100000)⟩, ⟨78, true, (262063/1000000)⟩, ⟨347, false, (50263/100000)⟩, ⟨237, true, (94167/250000)⟩, ⟨67, true, (174119/1000000)⟩, ⟨169, false, (261219/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨236, true, (20051/100000)⟩, ⟨36, true, (22889/125000)⟩, ⟨178, true, (19673/100000)⟩, ⟨78, true, (262063/1000000)⟩, ⟨347, false, (50263/100000)⟩, ⟨237, true, (94167/250000)⟩, ⟨67, true, (174119/1000000)⟩, ⟨169, false, (261219/500000)⟩, ⟨469, true, (137797/1000000)⟩, ⟨256, false, (562247/1000000)⟩, ⟨56, false, (83159/125000)⟩, ⟨567, true, (121091/1000000)⟩, ⟨167, true, (124837/1000000)⟩, ⟨136, false, (409423/1000000)⟩, ⟨267, false, (466539/1000000)⟩, ⟨179, true, (32041/250000)⟩, ⟨134, false, (340651/500000)⟩, ⟨123, true, (381393/1000000)⟩, ⟨148, true, (52039/125000)⟩, ⟨347, true, (39597/125000)⟩, ⟨25, true, (40071/100000)⟩, ⟨289, true, (10141/20000)⟩, ⟨357, true, (77367/500000)⟩, ⟨479, true, (21021/200000)⟩, ⟨46, true, (130171/1000000)⟩, ⟨79, true, (4499/40000)⟩, ⟨369, true, (19183/125000)⟩, ⟨367, true, (7649/62500)⟩, ⟨138, true, (140549/1000000)⟩, ⟨145, true, (159349/500000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨238, false, (284757835407/1000000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 22, 24, 30, 31, 34, 35, 36, 37, 42, 43, 50, 56, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [32, 58, 62, 33, 70, 35, 28], ⟨136, true, (3556/15625)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [8, 58, 16, 13, 30, 66, 65], ⟨457, true, (16647/125000)⟩⟩, ⟨.polynomial 46, [19, 50], ⟨128, true, (336823/1000000)⟩⟩, ⟨.polynomial 47, [4, 27, 72], ⟨34, true, (406283/1000000)⟩⟩, ⟨.polynomial 50, [7, 29, 59], ⟨89, true, (233769/500000)⟩⟩, ⟨.polynomial 1, [5, 78, 74], ⟨234, true, (38651/100000)⟩⟩, ⟨.polynomial 74, [75, 32, 14], ⟨349, true, (384261/1000000)⟩⟩, ⟨.polynomial 53, [5, 70, 68], ⟨145, true, (39897/125000)⟩⟩]
def state36 : List Endpoint := [⟨145, true, (39897/125000)⟩, ⟨349, true, (384261/1000000)⟩, ⟨234, true, (38651/100000)⟩, ⟨89, true, (233769/500000)⟩, ⟨34, true, (406283/1000000)⟩, ⟨128, true, (336823/1000000)⟩, ⟨457, true, (16647/125000)⟩, ⟨136, true, (3556/15625)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 2, [71, 31, 23], ⟨149, true, (326269/1000000)⟩⟩, ⟨.polynomial 55, [71, 17, 65], ⟨489, true, (323797/1000000)⟩⟩, ⟨.polynomial 56, [22, 25, 67], ⟨169, true, (346001/1000000)⟩⟩, ⟨.polynomial 57, [13, 26, 66], ⟨189, true, (208947/500000)⟩⟩, ⟨.polynomial 58, [6, 79, 29, 83, 28], ⟨235, true, (47451/125000)⟩⟩, ⟨.polynomial 5, [30, 81, 88, 83, 63], ⟨138, true, (142419/1000000)⟩⟩, ⟨.polynomial 82, [19, 80, 89, 41, 51], ⟨378, true, (22609/200000)⟩⟩, ⟨.polynomial 60, [9, 78, 89, 34, 31], ⟨247, true, (60039/200000)⟩⟩]
def state37 : List Endpoint := [⟨247, true, (60039/200000)⟩, ⟨378, true, (22609/200000)⟩, ⟨138, true, (142419/1000000)⟩, ⟨235, true, (47451/125000)⟩, ⟨189, true, (208947/500000)⟩, ⟨169, true, (346001/1000000)⟩, ⟨489, true, (323797/1000000)⟩, ⟨149, true, (326269/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 75, [10, 7, 90, 9, 32], ⟨249, true, (97049/200000)⟩⟩, ⟨.polynomial 10, [100, 8, 93, 91, 61], ⟨14, true, (14849/100000)⟩⟩, ⟨.polynomial 62, [101, 6, 94, 15, 62], ⟨18, true, (130549/1000000)⟩⟩, ⟨.polynomial 83, [36, 37, 93, 5, 35], ⟨128, true, (43037/125000)⟩⟩, ⟨.polynomial 63, [83, 8, 38, 35, 60], ⟨178, true, (197123/1000000)⟩⟩, ⟨.polynomial 64, [90, 10, 47, 57, 34], ⟨469, true, (140787/1000000)⟩⟩, ⟨.polynomial 81, [97, 78, 43, 88, 56], ⟨389, true, (28161/200000)⟩⟩, ⟨.polynomial 84, [40, 102, 58, 43, 28, 103, 76], ⟨127, true, (2813/15625)⟩⟩]
def state38 : List Endpoint := [⟨127, true, (2813/15625)⟩, ⟨389, true, (28161/200000)⟩, ⟨469, true, (140787/1000000)⟩, ⟨178, true, (197123/1000000)⟩, ⟨128, true, (43037/125000)⟩, ⟨18, true, (130549/1000000)⟩, ⟨14, true, (14849/100000)⟩, ⟨249, true, (97049/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 67, [82, 18, 9, 97, 90, 8, 69], ⟨367, true, (31149/250000)⟩⟩, ⟨.polynomial 77, [91, 8, 81, 19, 2, 98, 70], ⟨369, true, (631/4000)⟩⟩, ⟨.polynomial 78, [32, 94, 84, 22, 29, 95, 30], ⟨68, true, (77939/500000)⟩⟩, ⟨.polynomial 68, [39, 95, 85, 97, 6, 96, 31], ⟨168, true, (39509/250000)⟩⟩, ⟨.polynomial 19, [48, 91, 100, 10, 107, 102, 69], ⟨27, true, (42993/200000)⟩⟩, ⟨.polynomial 20, [111, 92, 51, 11, 108, 99, 70], ⟨37, true, (52537/200000)⟩⟩, ⟨.polynomial 22, [109, 21, 89, 12, 108, 93, 71], ⟨79, true, (3527/31250)⟩⟩, ⟨.polynomial 27, [115, 96, 113, 104, 51, 100, 80], ⟨46, true, (16287/125000)⟩⟩]
def state39 : List Endpoint := [⟨46, true, (16287/125000)⟩, ⟨79, true, (3527/31250)⟩, ⟨37, true, (52537/200000)⟩, ⟨27, true, (42993/200000)⟩, ⟨168, true, (39509/250000)⟩, ⟨68, true, (77939/500000)⟩, ⟨369, true, (631/4000)⟩, ⟨367, true, (31149/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 29, [63, 92, 87, 24, 22, 93, 71], ⟨479, true, (105617/1000000)⟩⟩, ⟨.polynomial 79, [27, 94, 103, 105, 50, 31, 79], ⟨357, true, (39333/250000)⟩⟩, ⟨.polynomial 69, [28, 6, 108, 100, 51, 96, 50], ⟨268, true, (214359/1000000)⟩⟩, ⟨.polynomial 71, [17, 90, 98, 30, 112, 25, 73], ⟨47, true, (7917/62500)⟩⟩, ⟨.polynomial 80, [30, 24, 110, 13, 53, 26, 52], ⟨289, true, (528321/1000000)⟩⟩, ⟨.polynomial 31, [8, 116, 109], ⟨25, true, (80193/200000)⟩⟩, ⟨.polynomial 72, [39, 6, 107], ⟨34, true, (50801/125000)⟩⟩, ⟨.polynomial 32, [3, 118, 37], ⟨45, true, (22053/62500)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (22053/62500)⟩, ⟨34, true, (50801/125000)⟩, ⟨25, true, (80193/200000)⟩, ⟨289, true, (528321/1000000)⟩, ⟨47, true, (7917/62500)⟩, ⟨268, true, (214359/1000000)⟩, ⟨357, true, (39333/250000)⟩, ⟨479, true, (105617/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨45, true, (22053/62500)⟩, ⟨34, true, (50801/125000)⟩, ⟨25, true, (80193/200000)⟩, ⟨289, true, (528321/1000000)⟩, ⟨268, true, (214359/1000000)⟩, ⟨357, true, (39333/250000)⟩, ⟨479, true, (105617/1000000)⟩, ⟨46, true, (16287/125000)⟩, ⟨79, true, (3527/31250)⟩, ⟨37, true, (52537/200000)⟩, ⟨168, true, (39509/250000)⟩, ⟨68, true, (77939/500000)⟩, ⟨369, true, (631/4000)⟩, ⟨367, true, (31149/250000)⟩, ⟨127, true, (2813/15625)⟩, ⟨469, true, (140787/1000000)⟩, ⟨178, true, (197123/1000000)⟩, ⟨128, true, (43037/125000)⟩, ⟨18, true, (130549/1000000)⟩, ⟨14, true, (14849/100000)⟩, ⟨138, true, (142419/1000000)⟩, ⟨235, true, (47451/125000)⟩, ⟨169, true, (346001/1000000)⟩, ⟨145, true, (39897/125000)⟩, ⟨234, true, (38651/100000)⟩, ⟨457, true, (16647/125000)⟩, ⟨136, true, (3556/15625)⟩, ⟨78, true, (262063/1000000)⟩, ⟨237, true, (94167/250000)⟩, ⟨67, true, (174119/1000000)⟩, ⟨256, false, (562247/1000000)⟩, ⟨56, false, (83159/125000)⟩, ⟨567, true, (121091/1000000)⟩, ⟨267, false, (466539/1000000)⟩, ⟨179, true, (32041/250000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 26, 27, 29, 32, 34, 38, 39, 43, 45, 46, 49, 50, 51, 54, 55, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 33, [7, 11, 66], ⟨48, true, (189587/500000)⟩⟩, ⟨.polynomial 35, [28, 9, 60], ⟨89, true, (467927/1000000)⟩⟩, ⟨.polynomial 37, [78, 16, 67], ⟨125, true, (22877/62500)⟩⟩, ⟨.polynomial 73, [76, 16, 41], ⟨347, true, (79747/250000)⟩⟩, ⟨.polynomial 38, [77, 16, 19], ⟨349, true, (391537/1000000)⟩⟩, ⟨.polynomial 39, [46, 71, 15], ⟨148, true, (1303/3125)⟩⟩, ⟨.polynomial 85, [72, 21, 66], ⟨489, true, (326787/1000000)⟩⟩, ⟨.polynomial 41, [23, 41, 66], ⟨189, true, (418287/1000000)⟩⟩]
def state41 : List Endpoint := [⟨189, true, (418287/1000000)⟩, ⟨489, true, (326787/1000000)⟩, ⟨148, true, (1303/3125)⟩, ⟨349, true, (391537/1000000)⟩, ⟨347, true, (79747/250000)⟩, ⟨125, true, (22877/62500)⟩, ⟨89, true, (467927/1000000)⟩, ⟨48, true, (189587/500000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 86, [36, 41], ⟨236, true, (25611/125000)⟩⟩, ⟨.polynomial 44, [33], ⟨123, true, (38651/100000)⟩⟩, ⟨.polynomial 45, [33], ⟨134, false, (85103/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [42, 43, 40, 94, 91, 75, 33], ⟨179, true, (128367/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,6, true⟩, [67, 47, 39, 95, 70, 42, 16], ⟨267, false, (465371/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [67, 86, 90, 4, 15, 99, 13], ⟨56, true, (389867/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [68, 87, 91, 5, 4, 3], ⟨136, false, (408297/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [69, 88, 92, 6, 29, 55, 82], ⟨167, true, (1001/8000)⟩⟩]
def state42 : List Endpoint := [⟨167, true, (1001/8000)⟩, ⟨136, false, (408297/1000000)⟩, ⟨56, true, (389867/1000000)⟩, ⟨267, false, (465371/1000000)⟩, ⟨179, true, (128367/1000000)⟩, ⟨134, false, (85103/125000)⟩, ⟨123, true, (38651/100000)⟩, ⟨236, true, (25611/125000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [66, 82, 20, 93, 103, 35, 34], ⟨16, true, (14847/125000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [67, 83, 21, 94, 93, 42, 52], ⟨567, true, (12151/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [7, 59, 44, 91, 75, 74, 102], ⟨56, false, (664357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [8, 60, 45, 92, 72, 71, 16], ⟨256, false, (17549/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 61, 46, 93, 67, 65], ⟨169, false, (521481/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 86, 88, 46, 28, 7, 4], ⟨67, true, (43739/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [68, 87, 89, 47, 46, 43, 12], ⟨237, true, (11967/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [69, 88, 90, 48, 71, 12], ⟨347, false, (251171/500000)⟩⟩]
def state43 : List Endpoint := [⟨347, false, (251171/500000)⟩, ⟨237, true, (11967/31250)⟩, ⟨67, true, (43739/250000)⟩, ⟨169, false, (521481/1000000)⟩, ⟨256, false, (17549/31250)⟩, ⟨56, false, (664357/1000000)⟩, ⟨567, true, (12151/100000)⟩, ⟨16, true, (14847/125000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [69, 12, 30, 91, 23, 42, 22], ⟨78, true, (66459/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [70, 13, 31, 92, 19, 17], ⟨178, true, (4939/25000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [63, 88, 92, 64, 27, 35, 111], ⟨36, true, (18379/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [64, 89, 93, 65, 101, 67, 47], ⟨136, true, (228751/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 89, 16, 12, 51, 97, 96], ⟨457, true, (26667/200000)⟩⟩, ⟨.polynomial 47, [2, 36, 102], ⟨34, true, (203543/500000)⟩⟩, ⟨.polynomial 50, [5, 38, 89], ⟨89, true, (4717/10000)⟩⟩, ⟨.polynomial 1, [22, 108, 104], ⟨234, true, (48861/125000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (48861/125000)⟩, ⟨89, true, (4717/10000)⟩, ⟨34, true, (203543/500000)⟩, ⟨457, true, (26667/200000)⟩, ⟨136, true, (228751/1000000)⟩, ⟨36, true, (18379/100000)⟩, ⟨178, true, (4939/25000)⟩, ⟨78, true, (66459/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨234, true, (48861/125000)⟩, ⟨89, true, (4717/10000)⟩, ⟨34, true, (203543/500000)⟩, ⟨457, true, (26667/200000)⟩, ⟨136, true, (228751/1000000)⟩, ⟨36, true, (18379/100000)⟩, ⟨178, true, (4939/25000)⟩, ⟨78, true, (66459/250000)⟩, ⟨347, false, (251171/500000)⟩, ⟨237, true, (11967/31250)⟩, ⟨67, true, (43739/250000)⟩, ⟨256, false, (17549/31250)⟩, ⟨56, false, (664357/1000000)⟩, ⟨567, true, (12151/100000)⟩, ⟨167, true, (1001/8000)⟩, ⟨136, false, (408297/1000000)⟩, ⟨267, false, (465371/1000000)⟩, ⟨179, true, (128367/1000000)⟩, ⟨134, false, (85103/125000)⟩, ⟨123, true, (38651/100000)⟩, ⟨489, true, (326787/1000000)⟩, ⟨148, true, (1303/3125)⟩, ⟨349, true, (391537/1000000)⟩, ⟨347, true, (79747/250000)⟩, ⟨25, true, (80193/200000)⟩, ⟨289, true, (528321/1000000)⟩, ⟨357, true, (39333/250000)⟩, ⟨479, true, (105617/1000000)⟩, ⟨369, true, (631/4000)⟩, ⟨367, true, (31149/250000)⟩, ⟨128, true, (43037/125000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨124, false, (108233869911/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 34, 35, 37, 38, 44, 45, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 53, [3, 63, 61], ⟨145, true, (63867/200000)⟩⟩, ⟨.polynomial 2, [64, 28, 18], ⟨149, true, (40873/125000)⟩⟩, ⟨.polynomial 56, [16, 19, 59], ⟨169, true, (86623/250000)⟩⟩, ⟨.polynomial 57, [9, 20, 58], ⟨189, true, (418927/1000000)⟩⟩, ⟨.polynomial 58, [4, 71, 23, 75, 22], ⟨235, true, (384337/1000000)⟩⟩, ⟨.polynomial 5, [24, 73, 80, 75, 55], ⟨138, true, (143217/1000000)⟩⟩, ⟨.polynomial 82, [15, 72, 81, 35, 44], ⟨378, true, (14371/125000)⟩⟩, ⟨.polynomial 60, [7, 70, 81, 30, 25], ⟨247, true, (302733/1000000)⟩⟩]
def state45 : List Endpoint := [⟨247, true, (302733/1000000)⟩, ⟨378, true, (14371/125000)⟩, ⟨138, true, (143217/1000000)⟩, ⟨235, true, (384337/1000000)⟩, ⟨189, true, (418927/1000000)⟩, ⟨169, true, (86623/250000)⟩, ⟨149, true, (40873/125000)⟩, ⟨145, true, (63867/200000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 75, [8, 6, 82, 30, 26], ⟨249, true, (493781/1000000)⟩⟩, ⟨.polynomial 10, [91, 7, 85, 83, 54], ⟨14, true, (74307/500000)⟩⟩, ⟨.polynomial 62, [92, 6, 86, 40, 55], ⟨18, true, (6601/50000)⟩⟩, ⟨.polynomial 87, [1, 71, 87, 10, 52], ⟨15, true, (93023/1000000)⟩⟩, ⟨.polynomial 83, [31, 33, 86, 6, 30], ⟨128, true, (174329/500000)⟩⟩, ⟨.polynomial 63, [76, 9, 34, 30, 54], ⟨178, true, (197687/1000000)⟩⟩, ⟨.polynomial 64, [83, 11, 42, 51, 29], ⟨469, true, (35757/250000)⟩⟩, ⟨.polynomial 81, [90, 71, 40, 81, 50], ⟨389, true, (145797/1000000)⟩⟩]
def state46 : List Endpoint := [⟨389, true, (145797/1000000)⟩, ⟨469, true, (35757/250000)⟩, ⟨178, true, (197687/1000000)⟩, ⟨128, true, (174329/500000)⟩, ⟨15, true, (93023/1000000)⟩, ⟨18, true, (6601/50000)⟩, ⟨14, true, (74307/500000)⟩, ⟨249, true, (493781/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 84, [35, 95, 52, 40, 25, 4, 69], ⟨127, true, (45333/250000)⟩⟩, ⟨.polynomial 67, [75, 17, 10, 90, 83, 9, 63], ⟨367, true, (125973/1000000)⟩⟩, ⟨.polynomial 77, [84, 9, 74, 18, 2, 91, 64], ⟨369, true, (8027/50000)⟩⟩, ⟨.polynomial 78, [29, 87, 77, 21, 26, 88, 27], ⟨68, true, (15697/100000)⟩⟩, ⟨.polynomial 68, [34, 88, 78, 90, 6, 89, 28], ⟨168, true, (31657/200000)⟩⟩, ⟨.polynomial 19, [45, 84, 93, 11, 100, 95, 63], ⟨27, true, (215041/1000000)⟩⟩, ⟨.polynomial 20, [103, 85, 48, 12, 101, 92, 64], ⟨37, true, (4118/15625)⟩⟩, ⟨.polynomial 22, [102, 21, 82, 13, 101, 86, 65], ⟨79, true, (113031/1000000)⟩⟩]
def state47 : List Endpoint := [⟨79, true, (113031/1000000)⟩, ⟨37, true, (4118/15625)⟩, ⟨27, true, (215041/1000000)⟩, ⟨168, true, (31657/200000)⟩, ⟨68, true, (15697/100000)⟩, ⟨369, true, (8027/50000)⟩, ⟨367, true, (125973/1000000)⟩, ⟨127, true, (45333/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 27, [107, 89, 105, 97, 48, 93, 73], ⟨46, true, (16291/125000)⟩⟩, ⟨.polynomial 29, [57, 85, 80, 24, 45, 86, 65], ⟨479, true, (4239/40000)⟩⟩, ⟨.polynomial 79, [26, 87, 96, 98, 45, 29, 73], ⟨357, true, (7933/50000)⟩⟩, ⟨.polynomial 69, [27, 6, 101, 93, 46, 89, 45], ⟨268, true, (13523/62500)⟩⟩, ⟨.polynomial 71, [18, 83, 91, 29, 105, 48, 67], ⟨47, true, (31913/250000)⟩⟩, ⟨.polynomial 80, [29, 25, 103, 13, 48, 49, 47], ⟨289, true, (108001/200000)⟩⟩, ⟨.polynomial 31, [8, 109, 102], ⟨25, true, (401041/1000000)⟩⟩, ⟨.polynomial 72, [36, 6, 100], ⟨34, true, (203559/500000)⟩⟩]
def state48 : List Endpoint := [⟨34, true, (203559/500000)⟩, ⟨25, true, (401041/1000000)⟩, ⟨289, true, (108001/200000)⟩, ⟨47, true, (31913/250000)⟩, ⟨268, true, (13523/62500)⟩, ⟨357, true, (7933/50000)⟩, ⟨479, true, (4239/40000)⟩, ⟨46, true, (16291/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 32, [3, 111, 35], ⟨45, true, (353987/1000000)⟩⟩, ⟨.polynomial 33, [8, 13, 95], ⟨48, true, (190149/500000)⟩⟩, ⟨.polynomial 35, [41, 10, 89], ⟨89, true, (471867/1000000)⟩⟩, ⟨.polynomial 37, [107, 18, 96], ⟨125, true, (91833/250000)⟩⟩, ⟨.polynomial 73, [105, 18, 70], ⟨347, true, (64073/200000)⟩⟩, ⟨.polynomial 38, [106, 18, 22], ⟨349, true, (49571/125000)⟩⟩, ⟨.polynomial 39, [75, 100, 17], ⟨148, true, (417209/1000000)⟩⟩, ⟨.polynomial 85, [101, 24, 95], ⟨489, true, (82257/250000)⟩⟩]
def state49 : List Endpoint := [⟨489, true, (82257/250000)⟩, ⟨148, true, (417209/1000000)⟩, ⟨349, true, (49571/125000)⟩, ⟨347, true, (64073/200000)⟩, ⟨125, true, (91833/250000)⟩, ⟨89, true, (471867/1000000)⟩, ⟨48, true, (190149/500000)⟩, ⟨45, true, (353987/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨489, true, (82257/250000)⟩, ⟨148, true, (417209/1000000)⟩, ⟨349, true, (49571/125000)⟩, ⟨347, true, (64073/200000)⟩, ⟨125, true, (91833/250000)⟩, ⟨89, true, (471867/1000000)⟩, ⟨48, true, (190149/500000)⟩, ⟨45, true, (353987/1000000)⟩, ⟨34, true, (203559/500000)⟩, ⟨25, true, (401041/1000000)⟩, ⟨289, true, (108001/200000)⟩, ⟨268, true, (13523/62500)⟩, ⟨357, true, (7933/50000)⟩, ⟨479, true, (4239/40000)⟩, ⟨46, true, (16291/125000)⟩, ⟨79, true, (113031/1000000)⟩, ⟨37, true, (4118/15625)⟩, ⟨369, true, (8027/50000)⟩, ⟨367, true, (125973/1000000)⟩, ⟨127, true, (45333/250000)⟩, ⟨178, true, (197687/1000000)⟩, ⟨128, true, (174329/500000)⟩, ⟨15, true, (93023/1000000)⟩, ⟨18, true, (6601/50000)⟩, ⟨14, true, (74307/500000)⟩, ⟨138, true, (143217/1000000)⟩, ⟨235, true, (384337/1000000)⟩, ⟨169, true, (86623/250000)⟩, ⟨145, true, (63867/200000)⟩, ⟨234, true, (48861/125000)⟩, ⟨457, true, (26667/200000)⟩, ⟨136, true, (228751/1000000)⟩, ⟨78, true, (66459/250000)⟩, ⟨237, true, (11967/31250)⟩, ⟨67, true, (43739/250000)⟩, ⟨256, false, (17549/31250)⟩, ⟨56, false, (664357/1000000)⟩, ⟨567, true, (12151/100000)⟩, ⟨267, false, (465371/1000000)⟩, ⟨179, true, (128367/1000000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 21, 22, 23, 26, 27, 28, 29, 30, 34, 35, 37, 39, 40, 43, 44, 47, 49, 50, 51, 52, 53, 56, 57, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 41, [20, 39, 63], ⟨189, true, (209527/500000)⟩⟩, ⟨.polynomial 86, [34, 39], ⟨236, true, (208739/1000000)⟩⟩, ⟨.polynomial 44, [31], ⟨123, true, (48861/125000)⟩⟩, ⟨.polynomial 45, [31], ⟨134, false, (136133/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [40, 41, 38, 91, 88, 72, 31], ⟨179, true, (25697/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,6, true⟩, [64, 45, 37, 92, 67, 40, 16], ⟨267, false, (464693/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [64, 83, 87, 4, 15, 95, 13], ⟨56, true, (195331/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [65, 84, 88, 5, 4, 3], ⟨136, false, (81501/200000)⟩⟩]
def state50 : List Endpoint := [⟨136, false, (81501/200000)⟩, ⟨56, true, (195331/500000)⟩, ⟨267, false, (464693/1000000)⟩, ⟨179, true, (25697/200000)⟩, ⟨134, false, (136133/200000)⟩, ⟨123, true, (48861/125000)⟩, ⟨236, true, (208739/1000000)⟩, ⟨189, true, (209527/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [66, 85, 89, 6, 27, 53, 79], ⟨167, true, (7833/62500)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [64, 79, 20, 90, 99, 33, 32], ⟨16, true, (29809/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [65, 80, 21, 91, 90, 40, 50], ⟨567, true, (60851/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [7, 57, 42, 88, 72, 71, 33], ⟨56, false, (165989/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [8, 58, 43, 89, 69, 68, 16], ⟨256, false, (561211/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 59, 44, 90, 65, 63], ⟨169, false, (26053/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [65, 83, 85, 44, 28, 7, 4], ⟨67, true, (175397/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [66, 84, 86, 45, 44, 41, 12], ⟨237, true, (193753/500000)⟩⟩]
def state51 : List Endpoint := [⟨237, true, (193753/500000)⟩, ⟨67, true, (175397/1000000)⟩, ⟨169, false, (26053/50000)⟩, ⟨256, false, (561211/1000000)⟩, ⟨56, false, (165989/250000)⟩, ⟨567, true, (60851/500000)⟩, ⟨16, true, (29809/250000)⟩, ⟨167, true, (7833/62500)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [67, 85, 87, 46, 69, 12], ⟨347, false, (251123/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [67, 12, 30, 88, 23, 40, 22], ⟨78, true, (53553/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [68, 13, 31, 89, 19, 17], ⟨178, true, (98943/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [61, 85, 89, 62, 27, 35, 107], ⟨36, true, (92043/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [62, 86, 90, 63, 98, 65, 45], ⟨136, true, (229249/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 86, 16, 12, 49, 94, 93], ⟨457, true, (33349/250000)⟩⟩, ⟨.polynomial 47, [2, 36, 99], ⟨34, true, (203707/500000)⟩⟩, ⟨.polynomial 48, [110, 5, 63], ⟨58, true, (3401/6250)⟩⟩]
def state52 : List Endpoint := [⟨58, true, (3401/6250)⟩, ⟨34, true, (203707/500000)⟩, ⟨457, true, (33349/250000)⟩, ⟨136, true, (229249/1000000)⟩, ⟨36, true, (92043/500000)⟩, ⟨178, true, (98943/500000)⟩, ⟨78, true, (53553/200000)⟩, ⟨347, false, (251123/500000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨58, true, (3401/6250)⟩, ⟨34, true, (203707/500000)⟩, ⟨457, true, (33349/250000)⟩, ⟨136, true, (229249/1000000)⟩, ⟨36, true, (92043/500000)⟩, ⟨178, true, (98943/500000)⟩, ⟨78, true, (53553/200000)⟩, ⟨347, false, (251123/500000)⟩, ⟨237, true, (193753/500000)⟩, ⟨67, true, (175397/1000000)⟩, ⟨256, false, (561211/1000000)⟩, ⟨56, false, (165989/250000)⟩, ⟨567, true, (60851/500000)⟩, ⟨167, true, (7833/62500)⟩, ⟨136, false, (81501/200000)⟩, ⟨267, false, (464693/1000000)⟩, ⟨179, true, (25697/200000)⟩, ⟨134, false, (136133/200000)⟩, ⟨123, true, (48861/125000)⟩, ⟨236, true, (208739/1000000)⟩, ⟨489, true, (82257/250000)⟩, ⟨148, true, (417209/1000000)⟩, ⟨349, true, (49571/125000)⟩, ⟨347, true, (64073/200000)⟩, ⟨25, true, (401041/1000000)⟩, ⟨289, true, (108001/200000)⟩, ⟨357, true, (7933/50000)⟩, ⟨479, true, (4239/40000)⟩, ⟨79, true, (113031/1000000)⟩, ⟨369, true, (8027/50000)⟩, ⟨367, true, (125973/1000000)⟩, ⟨128, true, (174329/500000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 33, 34, 36, 37, 39, 41, 42, 45, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.polynomial 50, [6, 28, 55], ⟨89, true, (118449/250000)⟩⟩, ⟨.polynomial 1, [20, 74, 70], ⟨234, true, (394739/1000000)⟩⟩, ⟨.polynomial 53, [4, 65, 63], ⟨145, true, (79849/250000)⟩⟩, ⟨.polynomial 2, [66, 30, 19], ⟨149, true, (16373/50000)⟩⟩, ⟨.polynomial 56, [17, 20, 61], ⟨169, true, (346813/1000000)⟩⟩, ⟨.polynomial 57, [10, 21, 60], ⟨189, true, (419371/1000000)⟩⟩, ⟨.polynomial 58, [4, 73, 24, 77, 23], ⟨235, true, (48541/125000)⟩⟩, ⟨.polynomial 5, [25, 75, 82, 77, 57], ⟨138, true, (143899/1000000)⟩⟩]
def state53 : List Endpoint := [⟨138, true, (143899/1000000)⟩, ⟨235, true, (48541/125000)⟩, ⟨189, true, (419371/1000000)⟩, ⟨169, true, (346813/1000000)⟩, ⟨149, true, (16373/50000)⟩, ⟨145, true, (79849/250000)⟩, ⟨234, true, (394739/1000000)⟩, ⟨89, true, (118449/250000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 82, [16, 74, 83, 38, 47], ⟨378, true, (116313/1000000)⟩⟩, ⟨.polynomial 60, [7, 72, 83, 32, 26], ⟨247, true, (304407/1000000)⟩⟩, ⟨.polynomial 75, [8, 6, 84, 32, 27], ⟨249, true, (124989/250000)⟩⟩, ⟨.polynomial 10, [93, 7, 87, 85, 57], ⟨14, true, (18587/125000)⟩⟩, ⟨.polynomial 62, [94, 6, 88, 43, 58], ⟨18, true, (33213/250000)⟩⟩, ⟨.polynomial 87, [1, 73, 89, 10, 55], ⟨15, true, (23263/250000)⟩⟩, ⟨.polynomial 83, [32, 35, 88, 6, 31], ⟨128, true, (352097/1000000)⟩⟩, ⟨.polynomial 63, [78, 9, 36, 31, 57], ⟨178, true, (197949/1000000)⟩⟩]
def state54 : List Endpoint := [⟨178, true, (197949/1000000)⟩, ⟨128, true, (352097/1000000)⟩, ⟨15, true, (23263/250000)⟩, ⟨18, true, (33213/250000)⟩, ⟨14, true, (18587/125000)⟩, ⟨249, true, (124989/250000)⟩, ⟨247, true, (304407/1000000)⟩, ⟨378, true, (116313/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 64, [85, 11, 45, 54, 30], ⟨469, true, (36129/250000)⟩⟩, ⟨.polynomial 81, [92, 73, 42, 83, 53], ⟨389, true, (74269/500000)⟩⟩, ⟨.polynomial 84, [36, 97, 55, 42, 26, 4, 71], ⟨127, true, (91163/500000)⟩⟩, ⟨.polynomial 67, [77, 17, 10, 92, 85, 9, 66], ⟨367, true, (127043/1000000)⟩⟩, ⟨.polynomial 77, [86, 9, 76, 18, 2, 93, 67], ⟨369, true, (162529/1000000)⟩⟩, ⟨.polynomial 78, [30, 89, 79, 22, 27, 90, 28], ⟨68, true, (157499/1000000)⟩⟩, ⟨.polynomial 68, [35, 90, 80, 92, 6, 91, 29], ⟨168, true, (158401/1000000)⟩⟩, ⟨.polynomial 19, [47, 86, 95, 11, 102, 97, 66], ⟨27, true, (6721/31250)⟩⟩]
def state55 : List Endpoint := [⟨27, true, (6721/31250)⟩, ⟨168, true, (158401/1000000)⟩, ⟨68, true, (157499/1000000)⟩, ⟨369, true, (162529/1000000)⟩, ⟨367, true, (127043/1000000)⟩, ⟨127, true, (91163/500000)⟩, ⟨389, true, (74269/500000)⟩, ⟨469, true, (36129/250000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 20, [105, 87, 50, 12, 103, 94, 67], ⟨37, true, (264001/1000000)⟩⟩, ⟨.polynomial 22, [104, 21, 84, 13, 103, 88, 68], ⟨79, true, (56571/500000)⟩⟩, ⟨.polynomial 27, [109, 91, 107, 99, 50, 95, 75], ⟨46, true, (65169/500000)⟩⟩, ⟨.polynomial 29, [60, 87, 82, 24, 47, 88, 68], ⟨479, true, (26559/250000)⟩⟩, ⟨.polynomial 69, [26, 5, 102, 94, 46, 90, 45], ⟨268, true, (10899/50000)⟩⟩, ⟨.polynomial 71, [17, 84, 92, 28, 106, 49, 69], ⟨47, true, (16031/125000)⟩⟩, ⟨.polynomial 80, [28, 24, 104, 12, 48, 50, 47], ⟨289, true, (548291/1000000)⟩⟩, ⟨.polynomial 31, [7, 110, 103], ⟨25, true, (25067/62500)⟩⟩]
def state56 : List Endpoint := [⟨25, true, (25067/62500)⟩, ⟨289, true, (548291/1000000)⟩, ⟨47, true, (16031/125000)⟩, ⟨268, true, (10899/50000)⟩, ⟨479, true, (26559/250000)⟩, ⟨46, true, (65169/500000)⟩, ⟨79, true, (56571/500000)⟩, ⟨37, true, (264001/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 72, [36, 5, 101], ⟨34, true, (6366/15625)⟩⟩, ⟨.polynomial 32, [3, 112, 35], ⟨45, true, (88661/250000)⟩⟩, ⟨.polynomial 33, [7, 12, 96], ⟨48, true, (380837/1000000)⟩⟩, ⟨.polynomial 35, [41, 9, 90], ⟨89, true, (473907/1000000)⟩⟩, ⟨.polynomial 37, [108, 17, 97], ⟨125, true, (184163/500000)⟩⟩, ⟨.polynomial 73, [106, 17, 72], ⟨347, true, (64287/200000)⟩⟩, ⟨.polynomial 38, [107, 17, 21], ⟨349, true, (80009/200000)⟩⟩, ⟨.polynomial 39, [77, 101, 16], ⟨148, true, (16693/40000)⟩⟩]
def state57 : List Endpoint := [⟨148, true, (16693/40000)⟩, ⟨349, true, (80009/200000)⟩, ⟨347, true, (64287/200000)⟩, ⟨125, true, (184163/500000)⟩, ⟨89, true, (473907/1000000)⟩, ⟨48, true, (380837/1000000)⟩, ⟨45, true, (88661/250000)⟩, ⟨34, true, (6366/15625)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨148, true, (16693/40000)⟩, ⟨349, true, (80009/200000)⟩, ⟨347, true, (64287/200000)⟩, ⟨125, true, (184163/500000)⟩, ⟨89, true, (473907/1000000)⟩, ⟨48, true, (380837/1000000)⟩, ⟨45, true, (88661/250000)⟩, ⟨34, true, (6366/15625)⟩, ⟨25, true, (25067/62500)⟩, ⟨289, true, (548291/1000000)⟩, ⟨268, true, (10899/50000)⟩, ⟨479, true, (26559/250000)⟩, ⟨46, true, (65169/500000)⟩, ⟨79, true, (56571/500000)⟩, ⟨37, true, (264001/1000000)⟩, ⟨369, true, (162529/1000000)⟩, ⟨367, true, (127043/1000000)⟩, ⟨127, true, (91163/500000)⟩, ⟨469, true, (36129/250000)⟩, ⟨178, true, (197949/1000000)⟩, ⟨128, true, (352097/1000000)⟩, ⟨15, true, (23263/250000)⟩, ⟨18, true, (33213/250000)⟩, ⟨14, true, (18587/125000)⟩, ⟨138, true, (143899/1000000)⟩, ⟨235, true, (48541/125000)⟩, ⟨169, true, (346813/1000000)⟩, ⟨145, true, (79849/250000)⟩, ⟨234, true, (394739/1000000)⟩, ⟨58, true, (3401/6250)⟩, ⟨457, true, (33349/250000)⟩, ⟨136, true, (229249/1000000)⟩, ⟨78, true, (53553/200000)⟩, ⟨237, true, (193753/500000)⟩, ⟨67, true, (175397/1000000)⟩, ⟨256, false, (561211/1000000)⟩, ⟨56, false, (165989/250000)⟩, ⟨567, true, (60851/500000)⟩, ⟨267, false, (464693/1000000)⟩, ⟨179, true, (25697/200000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 19, 20, 21, 23, 24, 25, 26, 27, 28, 32, 33, 35, 37, 38, 40, 42, 43, 46, 48, 49, 50, 51, 52, 55, 56, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 85, [70, 18, 64], ⟨489, true, (82629/250000)⟩⟩, ⟨.polynomial 41, [20, 40, 64], ⟨189, true, (209717/500000)⟩⟩, ⟨.polynomial 86, [35, 40], ⟨236, true, (211483/1000000)⟩⟩, ⟨.polynomial 44, [31], ⟨123, true, (394739/1000000)⟩⟩, ⟨.polynomial 45, [31], ⟨134, false, (170151/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [41, 42, 39, 92, 89, 73, 31], ⟨179, true, (128551/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,6, true⟩, [65, 46, 38, 93, 68, 41, 16], ⟨267, false, (464277/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [65, 84, 88, 4, 3, 2], ⟨136, false, (203431/500000)⟩⟩]
def state58 : List Endpoint := [⟨136, false, (203431/500000)⟩, ⟨267, false, (464277/1000000)⟩, ⟨179, true, (128551/1000000)⟩, ⟨134, false, (170151/250000)⟩, ⟨123, true, (394739/1000000)⟩, ⟨236, true, (211483/1000000)⟩, ⟨189, true, (209717/500000)⟩, ⟨489, true, (82629/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [66, 85, 89, 5, 25, 53, 79], ⟨167, true, (125483/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [64, 79, 19, 90, 17, 15, 38], ⟨56, true, (195701/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [65, 80, 20, 91, 100, 33, 32], ⟨16, true, (59773/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [66, 81, 21, 92, 91, 41, 51], ⟨567, true, (60917/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [7, 58, 43, 89, 73, 72, 33], ⟨56, false, (82973/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [8, 59, 44, 90, 70, 69, 16], ⟨256, false, (561/1000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 60, 45, 91, 66, 64], ⟨169, false, (520883/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [66, 84, 86, 45, 27, 5, 4], ⟨67, true, (175733/1000000)⟩⟩]
def state59 : List Endpoint := [⟨67, true, (175733/1000000)⟩, ⟨169, false, (520883/1000000)⟩, ⟨256, false, (561/1000)⟩, ⟨56, false, (82973/125000)⟩, ⟨567, true, (60917/500000)⟩, ⟨16, true, (59773/500000)⟩, ⟨56, true, (195701/500000)⟩, ⟨167, true, (125483/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [67, 85, 87, 46, 44, 41, 12], ⟨237, true, (39143/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [68, 86, 88, 47, 70, 12], ⟨347, false, (50221/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [68, 12, 29, 89, 23, 40, 22], ⟨78, true, (33599/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [69, 13, 30, 90, 19, 17], ⟨178, true, (49513/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [62, 86, 90, 63, 27, 34, 108], ⟨36, true, (46057/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [63, 87, 91, 64, 99, 66, 45], ⟨136, true, (9187/40000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [7, 87, 16, 13, 49, 95, 94], ⟨457, true, (133421/1000000)⟩⟩, ⟨.polynomial 47, [2, 35, 100], ⟨34, true, (203783/500000)⟩⟩]
def state60 : List Endpoint := [⟨34, true, (203783/500000)⟩, ⟨457, true, (133421/1000000)⟩, ⟨136, true, (9187/40000)⟩, ⟨36, true, (46057/250000)⟩, ⟨178, true, (49513/250000)⟩, ⟨78, true, (33599/125000)⟩, ⟨347, false, (50221/100000)⟩, ⟨237, true, (39143/100000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨34, true, (203783/500000)⟩, ⟨457, true, (133421/1000000)⟩, ⟨136, true, (9187/40000)⟩, ⟨178, true, (49513/250000)⟩, ⟨78, true, (33599/125000)⟩, ⟨347, false, (50221/100000)⟩, ⟨237, true, (39143/100000)⟩, ⟨67, true, (175733/1000000)⟩, ⟨256, false, (561/1000)⟩, ⟨56, false, (82973/125000)⟩, ⟨567, true, (60917/500000)⟩, ⟨167, true, (125483/1000000)⟩, ⟨136, false, (203431/500000)⟩, ⟨267, false, (464277/1000000)⟩, ⟨179, true, (128551/1000000)⟩, ⟨134, false, (170151/250000)⟩, ⟨123, true, (394739/1000000)⟩, ⟨236, true, (211483/1000000)⟩, ⟨489, true, (82629/250000)⟩, ⟨148, true, (16693/40000)⟩, ⟨349, true, (80009/200000)⟩, ⟨347, true, (64287/200000)⟩, ⟨25, true, (25067/62500)⟩, ⟨289, true, (548291/1000000)⟩, ⟨479, true, (26559/250000)⟩, ⟨79, true, (56571/500000)⟩, ⟨369, true, (162529/1000000)⟩, ⟨367, true, (127043/1000000)⟩, ⟨128, true, (352097/1000000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 32, 33, 35, 37, 39, 40, 44, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 48, [76, 4, 29], ⟨58, true, (545187/1000000)⟩⟩, ⟨.polynomial 50, [5, 26, 53], ⟨89, true, (237467/500000)⟩⟩, ⟨.polynomial 1, [19, 72, 68], ⟨234, true, (397483/1000000)⟩⟩, ⟨.polynomial 53, [4, 63, 61], ⟨145, true, (319421/1000000)⟩⟩, ⟨.polynomial 2, [64, 28, 18], ⟨149, true, (327787/1000000)⟩⟩, ⟨.polynomial 56, [16, 19, 59], ⟨169, true, (173517/500000)⟩⟩, ⟨.polynomial 57, [9, 20, 58], ⟨189, true, (419603/1000000)⟩⟩, ⟨.polynomial 58, [4, 71, 23, 75, 22], ⟨235, true, (39129/100000)⟩⟩]
def state61 : List Endpoint := [⟨235, true, (39129/100000)⟩, ⟨189, true, (419603/1000000)⟩, ⟨169, true, (173517/500000)⟩, ⟨149, true, (327787/1000000)⟩, ⟨145, true, (319421/1000000)⟩, ⟨234, true, (397483/1000000)⟩, ⟨89, true, (237467/500000)⟩, ⟨58, true, (545187/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 5, [24, 73, 80, 75, 55], ⟨138, true, (144499/1000000)⟩⟩, ⟨.polynomial 82, [15, 72, 81, 36, 45], ⟨378, true, (23489/200000)⟩⟩, ⟨.polynomial 60, [7, 70, 81, 31, 25], ⟨247, true, (152823/500000)⟩⟩, ⟨.polynomial 75, [8, 6, 82, 31, 26], ⟨249, true, (504231/1000000)⟩⟩, ⟨.polynomial 10, [90, 7, 85, 83, 55], ⟨14, true, (148753/1000000)⟩⟩, ⟨.polynomial 62, [91, 6, 86, 41, 56], ⟨18, true, (133487/1000000)⟩⟩, ⟨.polynomial 87, [1, 71, 87, 10, 53], ⟨15, true, (23267/250000)⟩⟩, ⟨.polynomial 83, [31, 34, 86, 6, 30], ⟨128, true, (177513/500000)⟩⟩]
def state62 : List Endpoint := [⟨128, true, (177513/500000)⟩, ⟨15, true, (23267/250000)⟩, ⟨18, true, (133487/1000000)⟩, ⟨14, true, (148753/1000000)⟩, ⟨249, true, (504231/1000000)⟩, ⟨247, true, (152823/500000)⟩, ⟨378, true, (23489/200000)⟩, ⟨138, true, (144499/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 63, [76, 9, 35, 30, 55], ⟨178, true, (99043/500000)⟩⟩, ⟨.polynomial 64, [83, 11, 43, 52, 29], ⟨469, true, (72803/500000)⟩⟩, ⟨.polynomial 81, [90, 71, 41, 81, 51], ⟨389, true, (150483/1000000)⟩⟩, ⟨.polynomial 84, [35, 95, 53, 41, 25, 4, 69], ⟨127, true, (183179/1000000)⟩⟩, ⟨.polynomial 67, [75, 17, 10, 90, 83, 9, 64], ⟨367, true, (799/6250)⟩⟩, ⟨.polynomial 77, [84, 9, 74, 18, 2, 91, 65], ⟨369, true, (81963/500000)⟩⟩, ⟨.polynomial 78, [29, 87, 77, 22, 26, 88, 27], ⟨68, true, (157791/1000000)⟩⟩, ⟨.polynomial 68, [34, 88, 78, 90, 6, 89, 28], ⟨168, true, (158467/1000000)⟩⟩]
def state63 : List Endpoint := [⟨168, true, (158467/1000000)⟩, ⟨68, true, (157791/1000000)⟩, ⟨369, true, (81963/500000)⟩, ⟨367, true, (799/6250)⟩, ⟨127, true, (183179/1000000)⟩, ⟨389, true, (150483/1000000)⟩, ⟨469, true, (72803/500000)⟩, ⟨178, true, (99043/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 19, [46, 84, 93, 11, 100, 95, 64], ⟨27, true, (215089/1000000)⟩⟩, ⟨.polynomial 22, [101, 20, 81, 12, 100, 85, 65], ⟨79, true, (56609/500000)⟩⟩, ⟨.polynomial 27, [105, 88, 103, 96, 48, 92, 72], ⟨46, true, (65171/500000)⟩⟩, ⟨.polynomial 29, [57, 84, 79, 23, 45, 85, 65], ⟨479, true, (13301/125000)⟩⟩, ⟨.polynomial 69, [25, 4, 99, 91, 44, 87, 43], ⟨268, true, (219203/1000000)⟩⟩, ⟨.polynomial 71, [16, 81, 89, 27, 103, 47, 66], ⟨47, true, (128609/1000000)⟩⟩, ⟨.polynomial 80, [27, 23, 101, 11, 46, 48, 45], ⟨289, true, (138603/250000)⟩⟩, ⟨.polynomial 31, [6, 107, 100], ⟨25, true, (401089/1000000)⟩⟩]
def state64 : List Endpoint := [⟨25, true, (401089/1000000)⟩, ⟨289, true, (138603/250000)⟩, ⟨47, true, (128609/1000000)⟩, ⟨268, true, (219203/1000000)⟩, ⟨479, true, (13301/125000)⟩, ⟨46, true, (65171/500000)⟩, ⟨79, true, (56609/500000)⟩, ⟨27, true, (215089/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 32, [2, 108, 33], ⟨45, true, (35503/100000)⟩⟩, ⟨.polynomial 33, [6, 10, 92], ⟨48, true, (381133/1000000)⟩⟩, ⟨.polynomial 35, [38, 8, 86], ⟨89, true, (47501/100000)⟩⟩, ⟨.polynomial 37, [104, 15, 93], ⟨125, true, (369179/1000000)⟩⟩, ⟨.polynomial 73, [102, 15, 68], ⟨347, true, (40279/125000)⟩⟩, ⟨.polynomial 38, [103, 15, 19], ⟨349, true, (100633/250000)⟩⟩, ⟨.polynomial 39, [73, 97, 14], ⟨148, true, (417391/1000000)⟩⟩, ⟨.polynomial 85, [98, 21, 92], ⟨489, true, (165803/500000)⟩⟩]
def state65 : List Endpoint := [⟨489, true, (165803/500000)⟩, ⟨148, true, (417391/1000000)⟩, ⟨349, true, (100633/250000)⟩, ⟨347, true, (40279/125000)⟩, ⟨125, true, (369179/1000000)⟩, ⟨89, true, (47501/100000)⟩, ⟨48, true, (381133/1000000)⟩, ⟨45, true, (35503/100000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨489, true, (165803/500000)⟩, ⟨148, true, (417391/1000000)⟩, ⟨349, true, (100633/250000)⟩, ⟨347, true, (40279/125000)⟩, ⟨125, true, (369179/1000000)⟩, ⟨89, true, (47501/100000)⟩, ⟨48, true, (381133/1000000)⟩, ⟨45, true, (35503/100000)⟩, ⟨25, true, (401089/1000000)⟩, ⟨289, true, (138603/250000)⟩, ⟨268, true, (219203/1000000)⟩, ⟨479, true, (13301/125000)⟩, ⟨46, true, (65171/500000)⟩, ⟨79, true, (56609/500000)⟩, ⟨369, true, (81963/500000)⟩, ⟨367, true, (799/6250)⟩, ⟨127, true, (183179/1000000)⟩, ⟨178, true, (99043/500000)⟩, ⟨128, true, (177513/500000)⟩, ⟨15, true, (23267/250000)⟩, ⟨18, true, (133487/1000000)⟩, ⟨14, true, (148753/1000000)⟩, ⟨138, true, (144499/1000000)⟩, ⟨235, true, (39129/100000)⟩, ⟨169, true, (173517/500000)⟩, ⟨145, true, (319421/1000000)⟩, ⟨234, true, (397483/1000000)⟩, ⟨58, true, (545187/1000000)⟩, ⟨457, true, (133421/1000000)⟩, ⟨136, true, (9187/40000)⟩, ⟨78, true, (33599/125000)⟩, ⟨237, true, (39143/100000)⟩, ⟨67, true, (175733/1000000)⟩, ⟨256, false, (561/1000)⟩, ⟨56, false, (82973/125000)⟩, ⟨567, true, (60917/500000)⟩, ⟨267, false, (464277/1000000)⟩, ⟨179, true, (128551/1000000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨478, false, (9897/20000)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨245, false, (1318317969/2000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 18, 19, 20, 23, 24, 25, 26, 27, 31, 32, 34, 36, 37, 39, 41, 42, 44, 46, 47, 48, 49, 50, 53, 54, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 41, [17, 37, 61], ⟨189, true, (419637/1000000)⟩⟩, ⟨.polynomial 86, [32, 37], ⟨236, true, (213783/1000000)⟩⟩, ⟨.polynomial 44, [28], ⟨123, true, (397483/1000000)⟩⟩, ⟨.polynomial 45, [28], ⟨134, false, (680579/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [38, 39, 36, 88, 86, 70, 28], ⟨179, true, (128591/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,6, true⟩, [62, 43, 35, 89, 65, 38, 15], ⟨267, false, (464003/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [62, 81, 85, 4, 3, 2], ⟨136, false, (406417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [63, 82, 86, 5, 23, 50, 76], ⟨167, true, (7851/62500)⟩⟩]
def state66 : List Endpoint := [⟨167, true, (7851/62500)⟩, ⟨136, false, (406417/1000000)⟩, ⟨267, false, (464003/1000000)⟩, ⟨179, true, (128591/1000000)⟩, ⟨134, false, (680579/1000000)⟩, ⟨123, true, (397483/1000000)⟩, ⟨236, true, (213783/1000000)⟩, ⟨189, true, (419637/1000000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [61, 76, 18, 87, 16, 15, 35], ⟨56, true, (391831/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [62, 77, 19, 88, 95, 30, 29], ⟨16, true, (5989/50000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [63, 78, 20, 89, 88, 38, 48], ⟨567, true, (60963/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [7, 55, 40, 86, 70, 69, 30], ⟨56, false, (331823/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,5, false⟩, [8, 56, 41, 87, 67, 66, 16], ⟨256, false, (560827/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [9, 57, 42, 88, 63, 61], ⟨169, false, (520737/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [63, 81, 83, 42, 26, 5, 4], ⟨67, true, (4399/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [64, 82, 84, 43, 41, 38, 12], ⟨237, true, (394287/1000000)⟩⟩]
def state67 : List Endpoint := [⟨237, true, (394287/1000000)⟩, ⟨67, true, (4399/25000)⟩, ⟨169, false, (520737/1000000)⟩, ⟨256, false, (560827/1000000)⟩, ⟨56, false, (331823/500000)⟩, ⟨567, true, (60963/500000)⟩, ⟨16, true, (5989/50000)⟩, ⟨56, true, (391831/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [65, 83, 85, 44, 67, 12], ⟨347, false, (251097/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [65, 12, 28, 86, 23, 37, 22], ⟨78, true, (33681/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [66, 13, 29, 87, 19, 17], ⟨178, true, (99073/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [59, 83, 87, 60, 95, 62, 41], ⟨136, true, (230049/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [6, 83, 15, 12, 45, 91, 90], ⟨457, true, (133437/1000000)⟩⟩, ⟨.polynomial 48, [105, 3, 59], ⟨58, true, (545843/1000000)⟩⟩, ⟨.polynomial 50, [4, 35, 83], ⟨89, true, (237833/500000)⟩⟩, ⟨.polynomial 1, [21, 102, 98], ⟨234, true, (399783/1000000)⟩⟩]
def state68 : List Endpoint := [⟨234, true, (399783/1000000)⟩, ⟨89, true, (237833/500000)⟩, ⟨58, true, (545843/1000000)⟩, ⟨457, true, (133437/1000000)⟩, ⟨136, true, (230049/1000000)⟩, ⟨178, true, (99073/500000)⟩, ⟨78, true, (33681/125000)⟩, ⟨347, false, (251097/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨234, true, (399783/1000000)⟩, ⟨89, true, (237833/500000)⟩, ⟨58, true, (545843/1000000)⟩, ⟨457, true, (133437/1000000)⟩, ⟨136, true, (230049/1000000)⟩, ⟨178, true, (99073/500000)⟩, ⟨78, true, (33681/125000)⟩, ⟨347, false, (251097/500000)⟩, ⟨237, true, (394287/1000000)⟩, ⟨67, true, (4399/25000)⟩, ⟨256, false, (560827/1000000)⟩, ⟨56, false, (331823/500000)⟩, ⟨567, true, (60963/500000)⟩, ⟨167, true, (7851/62500)⟩, ⟨136, false, (406417/1000000)⟩, ⟨267, false, (464003/1000000)⟩, ⟨179, true, (128591/1000000)⟩, ⟨134, false, (680579/1000000)⟩, ⟨123, true, (397483/1000000)⟩, ⟨489, true, (165803/500000)⟩, ⟨148, true, (417391/1000000)⟩, ⟨349, true, (100633/250000)⟩, ⟨347, true, (40279/125000)⟩, ⟨25, true, (401089/1000000)⟩, ⟨289, true, (138603/250000)⟩, ⟨479, true, (13301/125000)⟩, ⟨369, true, (81963/500000)⟩, ⟨367, true, (799/6250)⟩, ⟨128, true, (177513/500000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨467, true, (6337/62500)⟩, ⟨268, false, (99081/250000)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨235, false, (739383/1000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨135, true, (534493288991/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨345, true, (136449/1000000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨35, true, (542194738971/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 32, 33, 35, 38, 39, 42, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 53, [3, 58, 56], ⟨145, true, (319437/1000000)⟩⟩, ⟨.polynomial 2, [59, 26, 17], ⟨149, true, (327999/1000000)⟩⟩, ⟨.polynomial 56, [15, 18, 54], ⟨169, true, (347207/1000000)⟩⟩, ⟨.polynomial 57, [8, 19, 53], ⟨189, true, (419737/1000000)⟩⟩, ⟨.polynomial 58, [4, 66, 22, 70, 21], ⟨235, true, (393661/1000000)⟩⟩, ⟨.polynomial 82, [13, 66, 75, 32, 40], ⟨378, true, (1848/15625)⟩⟩, ⟨.polynomial 60, [6, 64, 75, 28, 23], ⟨247, true, (153297/500000)⟩⟩, ⟨.polynomial 75, [7, 5, 76, 28, 24], ⟨249, true, (253713/500000)⟩⟩]
def state69 : List Endpoint := [⟨249, true, (253713/500000)⟩, ⟨247, true, (153297/500000)⟩, ⟨378, true, (1848/15625)⟩, ⟨235, true, (393661/1000000)⟩, ⟨189, true, (419737/1000000)⟩, ⟨169, true, (347207/1000000)⟩, ⟨149, true, (327999/1000000)⟩, ⟨145, true, (319437/1000000)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 10, [83, 6, 79, 77, 50], ⟨14, true, (14879/100000)⟩⟩, ⟨.polynomial 62, [84, 5, 80, 37, 51], ⟨18, true, (2094/15625)⟩⟩, ⟨.polynomial 87, [1, 65, 81, 9, 48], ⟨15, true, (46539/500000)⟩⟩, ⟨.polynomial 63, [69, 7, 31, 27, 49], ⟨178, true, (99083/500000)⟩⟩, ⟨.polynomial 64, [76, 9, 38, 46, 26], ⟨469, true, (1171/8000)⟩⟩, ⟨.polynomial 81, [83, 64, 37, 74, 45], ⟨389, true, (151919/1000000)⟩⟩, ⟨.polynomial 84, [32, 87, 47, 37, 22, 3, 62], ⟨127, true, (183791/1000000)⟩⟩, ⟨.polynomial 67, [68, 15, 9, 83, 76, 8, 58], ⟨367, true, (5139/40000)⟩⟩]
def state70 : List Endpoint := [⟨367, true, (5139/40000)⟩, ⟨127, true, (183791/1000000)⟩, ⟨389, true, (151919/1000000)⟩, ⟨469, true, (1171/8000)⟩, ⟨178, true, (99083/500000)⟩, ⟨15, true, (46539/500000)⟩, ⟨18, true, (2094/15625)⟩, ⟨14, true, (14879/100000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 77, [77, 8, 67, 16, 2, 84, 59], ⟨369, true, (33001/200000)⟩⟩, ⟨.polynomial 68, [30, 80, 70, 82, 5, 81, 24], ⟨168, true, (158511/1000000)⟩⟩, ⟨.polynomial 19, [41, 76, 85, 9, 91, 87, 57], ⟨27, true, (2151/10000)⟩⟩, ⟨.polynomial 27, [95, 79, 93, 87, 42, 83, 63], ⟨46, true, (16293/125000)⟩⟩, ⟨.polynomial 29, [50, 75, 70, 19, 39, 76, 57], ⟨479, true, (53267/500000)⟩⟩, ⟨.polynomial 69, [21, 3, 90, 82, 39, 78, 38], ⟨268, true, (220147/1000000)⟩⟩, ⟨.polynomial 71, [13, 72, 80, 23, 94, 41, 58], ⟨47, true, (6443/50000)⟩⟩, ⟨.polynomial 31, [4, 96, 90], ⟨25, true, (4011/10000)⟩⟩]
def state71 : List Endpoint := [⟨25, true, (4011/10000)⟩, ⟨47, true, (6443/50000)⟩, ⟨268, true, (220147/1000000)⟩, ⟨479, true, (53267/500000)⟩, ⟨46, true, (16293/125000)⟩, ⟨27, true, (2151/10000)⟩, ⟨168, true, (158511/1000000)⟩, ⟨369, true, (33001/200000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 32, [1, 97, 27], ⟨45, true, (355297/1000000)⟩⟩, ⟨.polynomial 73, [89, 9, 56], ⟨347, true, (322867/1000000)⟩⟩, ⟨.polynomial 39, [60, 83, 8], ⟨148, true, (83487/200000)⟩⟩, ⟨.polynomial 85, [84, 14, 78], ⟨489, true, (2659/8000)⟩⟩, ⟨.polynomial 41, [16, 44, 78], ⟨189, true, (419757/1000000)⟩⟩, ⟨.polynomial 86, [37, 44], ⟨236, true, (215449/1000000)⟩⟩, ⟨.polynomial 44, [30], ⟨123, true, (399783/1000000)⟩⟩, ⟨.polynomial 45, [30], ⟨134, false, (680563/1000000)⟩⟩]
def state72 : List Endpoint := [⟨134, false, (680563/1000000)⟩, ⟨123, true, (399783/1000000)⟩, ⟨236, true, (215449/1000000)⟩, ⟨189, true, (419757/1000000)⟩, ⟨489, true, (2659/8000)⟩, ⟨148, true, (83487/200000)⟩, ⟨347, true, (322867/1000000)⟩, ⟨45, true, (355297/1000000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨134, false, (680563/1000000)⟩, ⟨123, true, (399783/1000000)⟩, ⟨236, true, (215449/1000000)⟩, ⟨189, true, (419757/1000000)⟩, ⟨489, true, (2659/8000)⟩, ⟨148, true, (83487/200000)⟩, ⟨347, true, (322867/1000000)⟩, ⟨45, true, (355297/1000000)⟩, ⟨25, true, (4011/10000)⟩, ⟨268, true, (220147/1000000)⟩, ⟨479, true, (53267/500000)⟩, ⟨46, true, (16293/125000)⟩, ⟨369, true, (33001/200000)⟩, ⟨367, true, (5139/40000)⟩, ⟨127, true, (183791/1000000)⟩, ⟨15, true, (46539/500000)⟩, ⟨18, true, (2094/15625)⟩, ⟨14, true, (14879/100000)⟩, ⟨235, true, (393661/1000000)⟩, ⟨169, true, (347207/1000000)⟩, ⟨145, true, (319437/1000000)⟩, ⟨234, true, (399783/1000000)⟩, ⟨58, true, (545843/1000000)⟩, ⟨457, true, (133437/1000000)⟩, ⟨136, true, (230049/1000000)⟩, ⟨78, true, (33681/125000)⟩, ⟨67, true, (4399/25000)⟩, ⟨256, false, (560827/1000000)⟩, ⟨56, false, (331823/500000)⟩, ⟨567, true, (60963/500000)⟩, ⟨578, true, (36679/200000)⟩, ⟨478, true, (8981/31250)⟩, ⟨137, true, (106021/500000)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (28987793823/62500000000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨234, false, (37284866541/62500000000)⟩, ⟨58, false, (874739/1000000)⟩, ⟨45, false, (329270461969/500000000000)⟩, ⟨35, false, (863551/1000000)⟩, ⟨26, false, (123498353573/250000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 15, 16, 17, 21, 22, 23, 27, 29, 31, 32, 34, 35, 36, 38, 41, 42, 43, 44, 61, 62, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 99, 100, 101, 102, 103, 105, 107, 108] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [28, 29, 26, 67, 66, 52, 19], ⟨179, true, (128623/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,6, true⟩, [44, 31, 26, 68, 47, 28, 10], ⟨267, false, (57973/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [44, 62, 65, 4, 3, 2], ⟨136, false, (12689/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,7, true⟩, [45, 63, 66, 5, 17, 35, 58], ⟨167, true, (125711/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,5, true⟩, [45, 58, 13, 67, 12, 11, 26], ⟨56, true, (196059/500000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 0,1, true⟩, [46, 59, 14, 68, 73, 22, 21], ⟨16, true, (29991/250000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [47, 60, 15, 69, 68, 29, 36], ⟨567, true, (24399/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,5, false⟩, [7, 40, 31, 67, 52, 51, 22], ⟨56, false, (82941/125000)⟩⟩]
def state73 : List Endpoint := [⟨56, false, (82941/125000)⟩, ⟨567, true, (24399/200000)⟩, ⟨16, true, (29991/250000)⟩, ⟨56, true, (196059/500000)⟩, ⟨167, true, (125711/1000000)⟩, ⟨136, false, (12689/31250)⟩, ⟨267, false, (57973/125000)⟩, ⟨179, true, (128623/1000000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [8, 41, 32, 68, 46, 44], ⟨169, false, (520611/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 62, 64, 32, 20, 4, 3], ⟨67, true, (2752/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [47, 63, 65, 33, 31, 28, 11], ⟨237, true, (24789/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [48, 64, 66, 34, 50, 11], ⟨347, false, (100437/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 1,8, false⟩, [48, 11, 22, 67, 17, 15], ⟨178, true, (198211/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [4, 62, 12, 9, 33, 70, 69], ⟨457, true, (133449/1000000)⟩⟩, ⟨.polynomial 1, [16, 77, 74], ⟨234, true, (401449/1000000)⟩⟩, ⟨.polynomial 53, [1, 70, 68], ⟨145, true, (319449/1000000)⟩⟩]
def state74 : List Endpoint := [⟨145, true, (319449/1000000)⟩, ⟨234, true, (401449/1000000)⟩, ⟨457, true, (133449/1000000)⟩, ⟨178, true, (198211/1000000)⟩, ⟨347, false, (100437/200000)⟩, ⟨237, true, (24789/62500)⟩, ⟨67, true, (2752/15625)⟩, ⟨169, false, (520611/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨145, true, (319449/1000000)⟩, ⟨234, true, (401449/1000000)⟩, ⟨178, true, (198211/1000000)⟩, ⟨347, false, (100437/200000)⟩, ⟨237, true, (24789/62500)⟩, ⟨67, true, (2752/15625)⟩, ⟨56, false, (82941/125000)⟩, ⟨567, true, (24399/200000)⟩, ⟨167, true, (125711/1000000)⟩, ⟨136, false, (12689/31250)⟩, ⟨267, false, (57973/125000)⟩, ⟨179, true, (128623/1000000)⟩, ⟨134, false, (680563/1000000)⟩, ⟨123, true, (399783/1000000)⟩, ⟨489, true, (2659/8000)⟩, ⟨148, true, (83487/200000)⟩, ⟨347, true, (322867/1000000)⟩, ⟨25, true, (4011/10000)⟩, ⟨479, true, (53267/500000)⟩, ⟨369, true, (33001/200000)⟩, ⟨367, true, (5139/40000)⟩, ⟨478, true, (8981/31250)⟩, ⟨146, true, (41481/250000)⟩, ⟨236, false, (205279/500000)⟩, ⟨158, false, (819216673859/1000000000000)⟩, ⟨149, false, (46783/100000)⟩, ⟨145, false, (46783/100000)⟩, ⟨129, false, (537641004551/1000000000000)⟩, ⟨248, false, (74617711509/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (53217/100000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (53217/100000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 3, 4, 5, 6, 8, 9, 12, 13, 14, 15, 16, 17, 20, 21, 22, 24, 26, 28, 29, 47, 49, 50, 51, 52, 53, 56, 57, 63, 64, 65, 66, 67, 68, 69, 70, 71, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 2, [37, 18, 11], ⟨149, true, (328157/1000000)⟩⟩, ⟨.polynomial 56, [9, 12, 32], ⟨169, true, (173667/500000)⟩⟩, ⟨.polynomial 57, [4, 13, 31], ⟨189, true, (209917/500000)⟩⟩, ⟨.polynomial 82, [7, 41, 48, 23, 26], ⟨378, true, (23789/200000)⟩⟩, ⟨.polynomial 60, [5, 41, 48, 20, 16], ⟨247, true, (153663/500000)⟩⟩, ⟨.polynomial 10, [53, 4, 51, 49, 32], ⟨14, true, (148817/1000000)⟩⟩, ⟨.polynomial 63, [43, 3, 21, 17, 31], ⟨178, true, (99113/500000)⟩⟩, ⟨.polynomial 64, [47, 5, 26, 29, 16], ⟨469, true, (73489/500000)⟩⟩]
def state75 : List Endpoint := [⟨469, true, (73489/500000)⟩, ⟨178, true, (99113/500000)⟩, ⟨14, true, (148817/1000000)⟩, ⟨247, true, (153663/500000)⟩, ⟨378, true, (23789/200000)⟩, ⟨189, true, (209917/500000)⟩, ⟨169, true, (173667/500000)⟩, ⟨149, true, (328157/1000000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 67, [40, 9, 4, 51, 46, 3, 36], ⟨367, true, (128953/1000000)⟩⟩, ⟨.polynomial 68, [17, 48, 41, 50, 2, 49, 12], ⟨168, true, (158543/1000000)⟩⟩, ⟨.polynomial 19, [27, 47, 52, 4, 57, 54, 36], ⟨27, true, (53777/250000)⟩⟩, ⟨.polynomial 29, [32, 45, 40, 11, 25, 46, 35], ⟨479, true, (53311/500000)⟩⟩, ⟨.polynomial 69, [13, 2, 56, 50, 25, 48, 24], ⟨268, true, (220873/1000000)⟩⟩, ⟨.polynomial 31, [2, 60, 55], ⟨25, true, (100277/250000)⟩⟩, ⟨.polynomial 88, [57, 1, 50], ⟨248, true, (406873/1000000)⟩⟩, ⟨.polynomial 40, [52, 3, 26], ⟨149, true, (65649/200000)⟩⟩]
def state76 : List Endpoint := [⟨149, true, (65649/200000)⟩, ⟨248, true, (406873/1000000)⟩, ⟨25, true, (100277/250000)⟩, ⟨268, true, (220873/1000000)⟩, ⟨479, true, (53311/500000)⟩, ⟨27, true, (53777/250000)⟩, ⟨168, true, (158543/1000000)⟩, ⟨367, true, (128953/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨149, true, (65649/200000)⟩, ⟨248, true, (406873/1000000)⟩, ⟨25, true, (100277/250000)⟩, ⟨268, true, (220873/1000000)⟩, ⟨168, true, (158543/1000000)⟩, ⟨367, true, (128953/1000000)⟩, ⟨469, true, (73489/500000)⟩, ⟨169, true, (173667/500000)⟩, ⟨145, true, (319449/1000000)⟩, ⟨234, true, (401449/1000000)⟩, ⟨237, true, (24789/62500)⟩, ⟨67, true, (2752/15625)⟩, ⟨56, false, (82941/125000)⟩, ⟨567, true, (24399/200000)⟩, ⟨267, false, (57973/125000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 6, 7, 8, 14, 16, 17, 20, 21, 22, 23, 26, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56, 58, 59, 61, 62, 63, 64, 65] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 85, [22, 6, 16], ⟨489, true, (166489/500000)⟩⟩, ⟨.polynomial 86, [11, 15], ⟨236, true, (216811/1000000)⟩⟩, ⟨.polynomial 44, [11], ⟨123, true, (401449/1000000)⟩⟩, ⟨.polynomial 45, [11], ⟨134, false, (680551/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [16, 17, 15, 34, 33, 24, 11], ⟨179, true, (128647/1000000)⟩⟩]
def state77 : List Endpoint := [⟨179, true, (128647/1000000)⟩, ⟨134, false, (680551/1000000)⟩, ⟨123, true, (401449/1000000)⟩, ⟨236, true, (216811/1000000)⟩, ⟨489, true, (166489/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-401449/1000000),[])]
def factor5 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-401449/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-406873/1000000),[])]
def factor7 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((680551/1000000),[])]
def factor9 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-166489/500000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-65649/200000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-216811/1000000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[2, 9]), (-1,[7, 8]), (1,[2, 7]), ((-128953/1000000),[])]
def factor17 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor20 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7]), ((-220873/1000000),[])]
def factor22 : Polynomial := [(1,[5]),(-1,[3])]
def factor23 : Polynomial := [(1,[2]),(-1,[4])]
def factor24 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
namespace CoordinateRelation32
def rel : Relation := Relation.quad (4,5,7,8) [6] false
end CoordinateRelation32
def factor32 : Polynomial := [(1,[4, 9]), (-1,[3, 4]), (-1,[8]), ((551/1000),[]), (1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (4,5,9,8) [6] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (-1,[10, 13]), (1,[3, 10]), (1,[11, 12]), (-1,[11])]
def factor34 : Polynomial := [(1,[8, 13]), (-1,[5, 8]), (-1,[9, 12]), (1,[5, 12]), ((-128647/1000000),[])]
def factor35 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-158543/1000000),[])]
def factor36 : Polynomial := [(1,[10, 13]), (-1,[9, 10]), (-1,[8, 13]), (-1,[11, 12]), (1,[8, 11]), (1,[9, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12]), ((-93/1000),[])]
def factor38 : Polynomial := [(1,[1]), (-1,[0, 1]), (1,[0, 4]), ((-100277/250000),[])]
def factor39 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor40 : Polynomial := [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1]), ((-93/1000),[])]
namespace CoordinateRelation41
def rel : Relation := Relation.quad (4,5,9,1) [7] false
end CoordinateRelation41
def factor41 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[12]), ((551/1000),[]), (1,[5, 12]), (-1,[5])]
namespace CoordinateRelation42
def rel : Relation := Relation.quad (4,9,7,8) [6] false
end CoordinateRelation42
def factor42 : Polynomial := [(1,[8, 11]), (-1,[11]), (-1,[9, 10]), (1,[3, 10]), (-1,[8, 13]), (1,[13]), (1,[9, 12]), (-1,[3, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (401449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((401449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (401449/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((401449/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (406873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((406873/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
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
  · have he := hb (⟨134, false, (680551/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((680551/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (166489/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((166489/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (65649/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((65649/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (216811/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((216811/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨367, true, (128953/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,7) true hs (by decide) (by decide +kernel)
    change (((128953/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨268, true, (220873/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,8) false hs (by decide) (by decide +kernel)
    change (((220873/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,7,8) [6] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (4,5,9,8) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation33.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation33.rel.index facts true).getD [] = (CoordinateRelation33.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.rel.terms) hs (by decide +kernel) hr
    unfold factor33
    norm_num [CoordinateRelation33.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨179, true, (128647/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,9) true hs (by decide) (by decide +kernel)
    change (((128647/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,9)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (158543/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((158543/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨25, true, (100277/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,5) true hs (by decide) (by decide +kernel)
    change (((100277/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,5)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,9,1) [7] false (by decide +kernel)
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

def terminalBox : Box := [((48439/200000),(89773/250000)), ((193973/1000000),(51303/200000)), ((709071/1000000),(419187/500000)), ((332359/500000),(27769/40000)), ((332359/500000),(141193/200000)), ((332359/500000),(173669/250000)), ((779953/1000000),(816313/1000000)), ((410077/1000000),(446113/1000000)), ((13981/31250),(118709/250000)), ((140779/200000),(148857/200000)), ((891607/1000000),(951007/1000000)), ((67683/500000),(89153/500000)), ((60933/200000),(183397/500000)), ((970493/1000000),1)]

def box0 : Box := [((6289/50000),(569221/1000000)), ((62127/500000),(365989/1000000)), ((77727/125000),(863551/1000000)), ((271507/500000),(50427/62500)), ((265659/500000),(863551/1000000)), ((271507/500000),(874241/1000000)), ((253069/500000),(863561/1000000)), ((49677/200000),(57499/100000)), ((4416/15625),(292267/500000)), ((124849/200000),(874791/1000000)), ((368647/500000),1), ((25159/200000),(385129/1000000)), ((62127/500000),(55423/100000)), ((84649/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(6289/50000)⟩, ⟨1,1,true,(62127/500000)⟩, ⟨2,12,true,(62127/500000)⟩, ⟨3,11,true,(25159/200000)⟩, ⟨4,1,false,(365989/1000000)⟩, ⟨4,2,true,(77727/125000)⟩, ⟨4,3,true,(271507/500000)⟩, ⟨5,5,true,(271507/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((6289/50000),(569221/1000000)), ((62127/500000),(365989/1000000)), ((77727/125000),(215861/250000)), ((147599/250000),(764201/1000000)), ((265659/500000),(863551/1000000)), ((271507/500000),(193179/250000)), ((253069/500000),(863561/1000000)), ((49677/200000),(57499/100000)), ((4416/15625),(292267/500000)), ((124849/200000),(874791/1000000)), ((159209/200000),1), ((25159/200000),(342231/1000000)), ((62127/500000),(110751/200000)), ((84649/100000),1)]
def cutGroup1 : List Cut := [⟨6,3,true,(147599/250000)⟩, ⟨6,10,true,(382539/500000)⟩, ⟨6,11,false,(342231/1000000)⟩, ⟨7,2,false,(215861/250000)⟩, ⟨7,10,true,(159209/200000)⟩, ⟨8,3,false,(764201/1000000)⟩, ⟨9,12,false,(110751/200000)⟩, ⟨10,5,false,(193179/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((6289/50000),(569221/1000000)), ((62127/500000),(365989/1000000)), ((77727/125000),(215861/250000)), ((147599/250000),(764201/1000000)), ((265659/500000),(863551/1000000)), ((271507/500000),(193179/250000)), ((8124/15625),(422247/500000)), ((73327/250000),(57499/100000)), ((4416/15625),(292267/500000)), ((124849/200000),(174147/200000)), ((159209/200000),1), ((25159/200000),(342231/1000000)), ((62127/500000),(110751/200000)), ((438573/500000),1)]
def cutGroup2 : List Cut := [⟨10,13,true,(438573/500000)⟩, ⟨11,7,true,(73327/250000)⟩, ⟨12,6,false,(34173/40000)⟩, ⟨13,6,false,(422247/500000)⟩, ⟨14,9,false,(174841/200000)⟩, ⟨15,9,false,(174147/200000)⟩, ⟨16,6,true,(515961/1000000)⟩, ⟨17,6,true,(8124/15625)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((125813/1000000),(569221/1000000)), ((62127/500000),(365989/1000000)), ((77727/125000),(215861/250000)), ((147599/250000),(764201/1000000)), ((265659/500000),(215861/250000)), ((147599/250000),(193179/250000)), ((582069/1000000),(422247/500000)), ((317973/1000000),(522307/1000000)), ((157393/500000),(292267/500000)), ((129881/200000),(174147/200000)), ((159209/200000),1), ((25159/200000),(342231/1000000)), ((62127/500000),(110751/200000)), ((438573/500000),1)]
def cutGroup3 : List Cut := [⟨18,9,true,(129881/200000)⟩, ⟨19,8,true,(157393/500000)⟩, ⟨20,6,true,(582069/1000000)⟩, ⟨20,7,false,(522307/1000000)⟩, ⟨21,7,true,(317973/1000000)⟩, ⟨22,5,true,(147599/250000)⟩, ⟨23,4,false,(215861/250000)⟩, ⟨24,0,true,(125813/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((125813/1000000),(518611/1000000)), ((143761/1000000),(365989/1000000)), ((77727/125000),(854321/1000000)), ((147599/250000),(764201/1000000)), ((147599/250000),(854321/1000000)), ((147599/250000),(193179/250000)), ((582069/1000000),(422247/500000)), ((317973/1000000),(522307/1000000)), ((157393/500000),(292267/500000)), ((129881/200000),(174147/200000)), ((159209/200000),1), ((125813/1000000),(40899/125000)), ((143761/1000000),(110751/200000)), ((438573/500000),1)]
def cutGroup4 : List Cut := [⟨25,11,true,(125813/1000000)⟩, ⟨26,2,false,(854321/1000000)⟩, ⟨27,4,false,(854321/1000000)⟩, ⟨28,12,true,(143761/1000000)⟩, ⟨29,0,false,(518611/1000000)⟩, ⟨29,1,true,(143761/1000000)⟩, ⟨30,4,true,(147599/250000)⟩, ⟨31,11,false,(40899/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((65441/500000),(518611/1000000)), ((144897/1000000),(329003/1000000)), ((134043/200000),(854321/1000000)), ((147599/250000),(764201/1000000)), ((147599/250000),(854321/1000000)), ((147599/250000),(193179/250000)), ((582069/1000000),(422247/500000)), ((317973/1000000),(522307/1000000)), ((157393/500000),(540169/1000000)), ((129881/200000),(174147/200000)), ((159209/200000),1), ((32773/250000),(40899/125000)), ((144897/1000000),(256843/500000)), ((438573/500000),1)]
def cutGroup5 : List Cut := [⟨32,8,false,(540169/1000000)⟩, ⟨33,12,false,(256843/500000)⟩, ⟨0,0,true,(65441/500000)⟩, ⟨1,1,true,(144897/1000000)⟩, ⟨2,12,true,(144897/1000000)⟩, ⟨3,11,true,(32773/250000)⟩, ⟨4,1,false,(329003/1000000)⟩, ⟨4,2,true,(134043/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((65441/500000),(518611/1000000)), ((144897/1000000),(329003/1000000)), ((134043/200000),(426553/500000)), ((606909/1000000),(724913/1000000)), ((147599/250000),(854321/1000000)), ((147599/250000),(739101/1000000)), ((582069/1000000),(422247/500000)), ((317973/1000000),(522307/1000000)), ((157393/500000),(540169/1000000)), ((129881/200000),(174147/200000)), ((424241/500000),1), ((32773/250000),(4506/15625)), ((144897/1000000),(509453/1000000)), ((438573/500000),1)]
def cutGroup6 : List Cut := [⟨6,3,true,(606909/1000000)⟩, ⟨6,10,true,(411999/500000)⟩, ⟨6,11,false,(4506/15625)⟩, ⟨7,2,false,(426553/500000)⟩, ⟨7,10,true,(424241/500000)⟩, ⟨8,3,false,(724913/1000000)⟩, ⟨9,12,false,(509453/1000000)⟩, ⟨10,5,false,(739101/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((65441/500000),(518611/1000000)), ((144897/1000000),(329003/1000000)), ((134043/200000),(426553/500000)), ((606909/1000000),(724913/1000000)), ((147599/250000),(854321/1000000)), ((147599/250000),(739101/1000000)), ((627467/1000000),(415327/500000)), ((317973/1000000),(522307/1000000)), ((317943/1000000),(540169/1000000)), ((129881/200000),(205071/250000)), ((424241/500000),1), ((32773/250000),(4506/15625)), ((144897/1000000),(509453/1000000)), ((921033/1000000),1)]
def cutGroup7 : List Cut := [⟨10,13,true,(921033/1000000)⟩, ⟨12,6,false,(210847/250000)⟩, ⟨13,6,false,(415327/500000)⟩, ⟨14,9,false,(217227/250000)⟩, ⟨34,8,true,(317943/1000000)⟩, ⟨15,9,false,(205071/250000)⟩, ⟨16,6,true,(292729/500000)⟩, ⟨17,6,true,(627467/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((65441/500000),(518611/1000000)), ((144897/1000000),(329003/1000000)), ((134043/200000),(426553/500000)), ((606909/1000000),(724913/1000000)), ((147599/250000),(854321/1000000)), ((147599/250000),(739101/1000000)), ((659619/1000000),(415327/500000)), ((337209/1000000),(29537/62500)), ((401729/1000000),(540169/1000000)), ((344323/500000),(400763/500000)), ((424241/500000),1), ((32773/250000),(4506/15625)), ((144897/1000000),(509453/1000000)), ((921033/1000000),1)]
def cutGroup8 : List Cut := [⟨17,7,true,(161901/500000)⟩, ⟨35,7,true,(327597/1000000)⟩, ⟨18,9,true,(344323/500000)⟩, ⟨19,8,true,(401729/1000000)⟩, ⟨19,9,false,(400763/500000)⟩, ⟨20,6,true,(659619/1000000)⟩, ⟨20,7,false,(29537/62500)⟩, ⟨21,7,true,(337209/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((131317/1000000),(518611/1000000)), ((144897/1000000),(329003/1000000)), ((134043/200000),(13177/15625)), ((606909/1000000),(724913/1000000)), ((147599/250000),(13177/15625)), ((606909/1000000),(739101/1000000)), ((672333/1000000),(415327/500000)), ((337209/1000000),(29537/62500)), ((401729/1000000),(540169/1000000)), ((344323/500000),(400763/500000)), ((424241/500000),1), ((131317/1000000),(4506/15625)), ((21087/125000),(509453/1000000)), ((921033/1000000),1)]
def cutGroup9 : List Cut := [⟨36,12,true,(21087/125000)⟩, ⟨37,6,true,(672333/1000000)⟩, ⟨22,5,true,(606909/1000000)⟩, ⟨23,4,false,(426553/500000)⟩, ⟨24,0,true,(131317/1000000)⟩, ⟨25,11,true,(131317/1000000)⟩, ⟨26,2,false,(13177/15625)⟩, ⟨27,4,false,(13177/15625)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((140193/1000000),(456429/1000000)), ((76507/500000),(329003/1000000)), ((134043/200000),(13177/15625)), ((606909/1000000),(724913/1000000)), ((606909/1000000),(13177/15625)), ((606909/1000000),(739101/1000000)), ((672333/1000000),(415327/500000)), ((337209/1000000),(29537/62500)), ((401729/1000000),(499537/1000000)), ((344323/500000),(400763/500000)), ((424241/500000),1), ((131317/1000000),(136667/500000)), ((21087/125000),(481963/1000000)), ((921033/1000000),1)]
def cutGroup10 : List Cut := [⟨29,0,false,(456429/1000000)⟩, ⟨29,1,true,(76507/500000)⟩, ⟨30,4,true,(606909/1000000)⟩, ⟨32,8,false,(499537/1000000)⟩, ⟨32,11,false,(136667/500000)⟩, ⟨33,12,false,(481963/1000000)⟩, ⟨0,0,true,(134721/1000000)⟩, ⟨38,0,true,(140193/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((140193/1000000),(456429/1000000)), ((77641/500000),(289539/1000000)), ((709071/1000000),(421153/500000)), ((9638/15625),(724913/1000000)), ((606909/1000000),(13177/15625)), ((606909/1000000),(739101/1000000)), ((672333/1000000),(415327/500000)), ((337209/1000000),(29537/62500)), ((401729/1000000),(499537/1000000)), ((344323/500000),(400763/500000)), ((109257/125000),1), ((27033/200000),(121623/500000)), ((21087/125000),(481963/1000000)), ((921033/1000000),1)]
def cutGroup11 : List Cut := [⟨1,1,true,(77641/500000)⟩, ⟨3,11,true,(27033/200000)⟩, ⟨4,1,false,(289539/1000000)⟩, ⟨4,2,true,(709071/1000000)⟩, ⟨6,3,true,(9638/15625)⟩, ⟨6,10,true,(109257/125000)⟩, ⟨6,11,false,(121623/500000)⟩, ⟨7,2,false,(421153/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((140193/1000000),(456429/1000000)), ((77641/500000),(289539/1000000)), ((709071/1000000),(421153/500000)), ((9638/15625),(710767/1000000)), ((606909/1000000),(13177/15625)), ((606909/1000000),(721643/1000000)), ((685409/1000000),(816313/1000000)), ((337209/1000000),(29537/62500)), ((401729/1000000),(499537/1000000)), ((344323/500000),(797519/1000000)), ((891607/1000000),1), ((27033/200000),(121623/500000)), ((21087/125000),(23799/50000)), ((936827/1000000),1)]
def cutGroup12 : List Cut := [⟨7,10,true,(891607/1000000)⟩, ⟨8,3,false,(710767/1000000)⟩, ⟨9,12,false,(23799/50000)⟩, ⟨10,5,false,(721643/1000000)⟩, ⟨10,13,true,(936827/1000000)⟩, ⟨13,6,false,(816313/1000000)⟩, ⟨15,9,false,(797519/1000000)⟩, ⟨16,6,true,(685409/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((48439/200000),(456429/1000000)), ((77641/500000),(289539/1000000)), ((709071/1000000),(421153/500000)), ((9638/15625),(710767/1000000)), ((606909/1000000),(141193/200000)), ((606909/1000000),(721643/1000000)), ((380491/500000),(816313/1000000)), ((410077/1000000),(29537/62500)), ((401729/1000000),(61561/125000)), ((140779/200000),(797519/1000000)), ((891607/1000000),1), ((27033/200000),(209033/1000000)), ((117361/500000),(23799/50000)), ((936827/1000000),1)]
def cutGroup13 : List Cut := [⟨17,6,true,(380491/500000)⟩, ⟨17,7,true,(410077/1000000)⟩, ⟨17,8,false,(61561/125000)⟩, ⟨17,11,false,(209033/1000000)⟩, ⟨39,12,true,(117361/500000)⟩, ⟨18,9,true,(140779/200000)⟩, ⟨19,0,true,(48439/200000)⟩, ⟨19,4,false,(141193/200000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((48439/200000),(456429/1000000)), ((77641/500000),(51303/200000)), ((709071/1000000),(421153/500000)), ((332359/500000),(710767/1000000)), ((159481/250000),(141193/200000)), ((606909/1000000),(721643/1000000)), ((386743/500000),(816313/1000000)), ((410077/1000000),(446113/1000000)), ((13981/31250),(61561/125000)), ((140779/200000),(148857/200000)), ((891607/1000000),1), ((27033/200000),(209033/1000000)), ((60933/200000),(23799/50000)), ((936827/1000000),1)]
def cutGroup14 : List Cut := [⟨19,8,true,(13981/31250)⟩, ⟨19,9,false,(148857/200000)⟩, ⟨20,1,false,(51303/200000)⟩, ⟨20,3,true,(332359/500000)⟩, ⟨20,6,true,(386743/500000)⟩, ⟨20,7,false,(446113/1000000)⟩, ⟨40,4,true,(159481/250000)⟩, ⟨36,12,true,(60933/200000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def box15 : Box := [((48439/200000),(89773/250000)), ((77641/500000),(51303/200000)), ((709071/1000000),(419187/500000)), ((332359/500000),(710767/1000000)), ((159481/250000),(141193/200000)), ((332359/500000),(721643/1000000)), ((779953/1000000),(816313/1000000)), ((410077/1000000),(446113/1000000)), ((13981/31250),(61561/125000)), ((140779/200000),(148857/200000)), ((891607/1000000),(951007/1000000)), ((67683/500000),(38427/200000)), ((60933/200000),(79681/200000)), ((936827/1000000),1)]
def cutGroup15 : List Cut := [⟨37,6,true,(779953/1000000)⟩, ⟨37,10,false,(951007/1000000)⟩, ⟨37,11,false,(38427/200000)⟩, ⟨37,12,false,(79681/200000)⟩, ⟨22,5,true,(332359/500000)⟩, ⟨25,11,true,(67683/500000)⟩, ⟨26,2,false,(419187/500000)⟩, ⟨29,0,false,(89773/250000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some box15 := by
  decide +kernel

def box16 : Box := [((48439/200000),(89773/250000)), ((193973/1000000),(51303/200000)), ((709071/1000000),(419187/500000)), ((332359/500000),(27769/40000)), ((332359/500000),(141193/200000)), ((332359/500000),(173669/250000)), ((779953/1000000),(816313/1000000)), ((410077/1000000),(446113/1000000)), ((13981/31250),(478629/1000000)), ((140779/200000),(148857/200000)), ((891607/1000000),(951007/1000000)), ((67683/500000),(38427/200000)), ((60933/200000),(183397/500000)), ((970493/1000000),1)]
def cutGroup16 : List Cut := [⟨29,1,true,(193973/1000000)⟩, ⟨30,3,false,(141193/200000)⟩, ⟨30,4,true,(332359/500000)⟩, ⟨41,3,false,(27769/40000)⟩, ⟨41,5,false,(173669/250000)⟩, ⟨41,12,false,(183397/500000)⟩, ⟨41,13,true,(970493/1000000)⟩, ⟨32,8,false,(478629/1000000)⟩]
theorem cutCheck16 : refineBox coordinateFactors box15 cutGroup16 = some box16 := by
  decide +kernel

def cutGroup17 : List Cut := [⟨32,11,false,(184241/1000000)⟩, ⟨42,8,false,(118709/250000)⟩, ⟨42,11,false,(89153/500000)⟩]
theorem cutCheck17 : refineBox coordinateFactors box16 cutGroup17 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state77, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  have hbox := refineBox_sound hbox hf cutCheck16
  have hbox := refineBox_sound hbox hf cutCheck17
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hBEP hBFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hkept69 := retain_endpoints hstate68 retainChecked69
  have hstate69 := replayWithCorners_sound hs hx hr hkept69 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  exact coordinate_bounds p hbox hs hstate77


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) false, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-307940974457/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-405144696077/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((-125630081419/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,6) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((-46417446703/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-186463165953/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-444945263479/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,6,9) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-388310978533/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (0,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-2644988699/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (0,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-7435429557/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,4,7) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-6458650243/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,5,6) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-453129562139/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,1,6) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-304988795677/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,1,7) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-20077659987/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,6,8) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-458796019407/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (2,6,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-204055069557/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (2,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-51582893423/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (2,7,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (3,5,6) false) := by
    apply Bracket.fact_intro (3,5,6) false
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 true
            [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((4123114507/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (3,5,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-40244745479/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (3,5,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-6748155583/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (3,6,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : False := by
  have hp := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 true
      [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9])] ((14733978371/200000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hn := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 false
      [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((590391959/10000000000))
      (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
      (by decide +kernel) (by decide +kernel) hbox
  have hm := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change (93/1000:ℝ) ≤ |sarea (W 3) (W 7) (W 9)| at hm
  norm_num [vertices,sixConfig,nConfig] at hm hp hn
  rw [le_abs] at hm
  rcases hm with h | h <;> linarith only [h,hp,hn]


end Stage2

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hBEP hBFQ
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hBEP hBFQ
  exact Stage2.excluded p hc hbox hEHQ hAFP hAFQ hBEP hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmmmp
