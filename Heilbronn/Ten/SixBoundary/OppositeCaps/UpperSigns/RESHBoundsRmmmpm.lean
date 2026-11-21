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

/-! The scalar contradiction of the RE/SH route BoundsRmmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmmpm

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

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,3,7) false, Bracket.fact (5,2,7) false, Bracket.fact (0,4,6) false, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (7,9,0) true, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,4) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (2,5,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (2,4,6) true :: Bracket.fact (2,5,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) false hBFP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩]) ht0 (by rfl)
  let tb13 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,2,4) true) :: (Bracket.fact (7,2,8) true) :: tb8
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht8 (by rfl)
  have hf13 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht13 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht13 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb14 := (Bracket.fact (8,9,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht14 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht14 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb15 := (Bracket.fact (8,9,6) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (4,1,6) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hp : InTriangle (W 7) (W 0) (W 4) (W 5) := ⟨Bracket.read_sound (b := (0,4,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (4,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 0) (W 4) (W 5) := by
      intro hq
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb17 := (Bracket.fact (0,4,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,2,7) false) := by
    have hp : InTriangle (W 6) (W 5) (W 2) (W 4) := ⟨Bracket.read_sound (b := (5,2,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (2,4,6)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,5,6)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 5) (W 2) (W 4) := by
      intro hq
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (4,5,7)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (5,2,7) false
    exact h
  let tb18 := (Bracket.fact (5,2,7) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb21 := (Bracket.fact (6,3,9) false) :: (Bracket.fact (5,7,8) true) :: (Bracket.fact (5,3,7) false) :: tb18
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    applyTrace_sound (steps := [(⟨5,0,2,3,7⟩, Bracket.fact (5,3,7) false), (⟨5,0,2,7,8⟩, Bracket.fact (5,7,8) true), (⟨6,0,3,8,9⟩, Bracket.fact (6,3,9) false)]) ht18 (by decide +kernel)
  exact ht21

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨45, false, (69/100)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (279/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨239, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,1,8) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (0,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,4) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((31657/55000))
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (1,[137, 45]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (1,[178, 45]), (-1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (-1,[57, 124]), (1,[27, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.six 4 1 0 5 7 8
def clause : Clause := [[(-1,[57, 148]), (-1,[578, 14]), (1,[78, 145]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.six 4 1 2 3 8 9
def clause : Clause := [[(-1,[238, 149]), (-1,[389, 124]), (1,[289, 134]), (-1,[239, 148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.six 8 9 2 4 1 6
def clause : Clause := [[(-1,[124, 689]), (-1,[146, 289]), (1,[126, 489]), (-1,[246, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(1,[25]), (-1,[57]), (-1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C9

namespace C10
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C10

namespace C11
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.fan (0,2,5) 7
def clause : Clause := [[(1,[25]), (-1,[27]), (-1,[257]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.fan (0,8,9) 7
def clause : Clause := [[(1,[89]), (-1,[78]), (-1,[789]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 4 0 6 8 9
def clause : Clause := [[(1,[68, 349]), (-1,[689, 34]), (-1,[89, 346]), (-1,[69, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 1 4 7 8 9
def clause : Clause := [[(-1,[478, 159]), (-1,[789, 145]), (-1,[489, 157]), (1,[479, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 2 4 1 7
def clause : Clause := [[(-1,[124, 57]), (-1,[147, 25]), (1,[127, 45]), (-1,[247, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 4 0 6 8 9
def clause : Clause := [[(1,[68, 249]), (-1,[689, 24]), (-1,[89, 246]), (-1,[69, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 4 1 6 8 9
def clause : Clause := [[(1,[168, 249]), (-1,[689, 124]), (-1,[189, 246]), (-1,[169, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportPent (9,6,8,3,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (9,6,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C10.terms (by
      have h := p.upper_area.1
      norm_num [C10.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,8,3,1) false (by decide +kernel) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,6,3,2,1) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 35, 59, 54, 10], ⟨14, true, (22731/200000)⟩⟩, ⟨.polynomial 1, [49, 64, 38, 73, 47, 66, 16], ⟨137, true, (38003/250000)⟩⟩, ⟨.polynomial 2, [39, 64, 34, 67, 38, 65, 17], ⟨178, true, (112813/1000000)⟩⟩, ⟨.polynomial 3, [80, 40, 53, 2, 66, 57, 8], ⟨27, true, (132019/1000000)⟩⟩, ⟨.polynomial 4, [67, 40, 30, 3, 66, 41, 9], ⟨78, true, (108523/1000000)⟩⟩, ⟨.polynomial 5, [61, 40, 47, 59, 60, 41, 13], ⟨289, true, (104239/1000000)⟩⟩, ⟨.polynomial 6, [60, 27, 44, 0, 59, 30, 7], ⟨126, true, (13077/125000)⟩⟩, ⟨.polynomial 7, [3, 70, 57], ⟨25, true, (318019/1000000)⟩⟩]
def state0 : List Endpoint := [⟨25, true, (318019/1000000)⟩, ⟨126, true, (13077/125000)⟩, ⟨289, true, (104239/1000000)⟩, ⟨78, true, (108523/1000000)⟩, ⟨27, true, (132019/1000000)⟩, ⟨178, true, (112813/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨14, true, (22731/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [3, 65, 28], ⟨89, true, (294523/1000000)⟩⟩, ⟨.polynomial 9, [41, 13], ⟨578, true, (18123/125000)⟩⟩, ⟨.polynomial 10, [51], ⟨134, false, (721/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,5, false⟩, [30, 64, 78, 86, 29, 26], ⟨56, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 0,9, false⟩, [31, 65, 79, 87, 29, 26], ⟨69, false, (345327/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 2,4, true⟩, [31, 63, 76, 9, 32, 26], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [30, 61, 81, 84, 75, 12, 51], ⟨167, true, (49769/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [3, 42, 73, 78, 74, 43, 40], ⟨179, true, (60987/500000)⟩⟩]
def state1 : List Endpoint := [⟨179, true, (60987/500000)⟩, ⟨167, true, (49769/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨69, false, (345327/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨134, false, (721/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨89, true, (294523/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [3, 38, 73, 74, 84, 56, 55], ⟨457, true, (23609/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [29, 55, 10, 70, 27, 19], ⟨169, false, (51451/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 0,1, true⟩, [4, 52, 67, 71, 94, 17, 79], ⟨16, true, (96217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [24, 48, 56, 2, 97, 11, 95], ⟨27, true, (15941/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [25, 49, 57, 3, 93, 92, 91], ⟨37, true, (88301/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [26, 50, 58, 4, 88, 85, 2], ⟨67, true, (1933/15625)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [27, 51, 59, 5, 31, 11], ⟨347, false, (36313/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [25, 7, 54, 60, 89, 83, 14], ⟨78, true, (164977/1000000)⟩⟩]
def state2 : List Endpoint := [⟨78, true, (164977/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨67, true, (1933/15625)⟩, ⟨37, true, (88301/500000)⟩, ⟨27, true, (15941/100000)⟩, ⟨16, true, (96217/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨457, true, (23609/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨78, true, (164977/1000000)⟩, ⟨347, false, (36313/62500)⟩, ⟨67, true, (1933/15625)⟩, ⟨37, true, (88301/500000)⟩, ⟨27, true, (15941/100000)⟩, ⟨169, false, (51451/100000)⟩, ⟨179, true, (60987/500000)⟩, ⟨167, true, (49769/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨56, false, (597/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨178, true, (112813/1000000)⟩, ⟨137, true, (38003/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨34, true, (279/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 14, 21, 22, 24, 25, 26, 27, 29, 30, 31, 33, 34, 35, 39, 43, 44, 45, 46, 47, 51, 52, 53, 54, 55, 56, 57, 58, 61, 62, 63, 64, 65, 67, 68, 69, 71, 72, 74, 75, 76, 77, 78, 81, 83, 84, 85, 87, 89, 91, 93, 95, 97, 98, 100, 102, 103] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [15, 6, 33, 37, 16, 14], ⟨478, false, (293881/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,2, false⟩, [0, 29, 36, 37, 65, 5, 63], ⟨26, true, (66469/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [1, 30, 37, 38, 63, 5, 61], ⟨36, true, (67829/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 31, 38, 39, 49, 15, 46], ⟨136, true, (19347/125000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [9, 31, 10, 11, 45, 44, 43], ⟨457, true, (6331/50000)⟩⟩, ⟨.polynomial 11, [3, 63, 55], ⟨24, true, (159469/500000)⟩⟩, ⟨.polynomial 12, [10, 62, 53], ⟨25, true, (34541/100000)⟩⟩, ⟨.polynomial 13, [4, 65, 52], ⟨34, true, (160829/500000)⟩⟩]
def state3 : List Endpoint := [⟨34, true, (160829/500000)⟩, ⟨25, true, (34541/100000)⟩, ⟨24, true, (159469/500000)⟩, ⟨457, true, (6331/50000)⟩, ⟨136, true, (19347/125000)⟩, ⟨36, true, (67829/500000)⟩, ⟨26, true, (66469/500000)⟩, ⟨478, false, (293881/500000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 14, [64, 10, 37], ⟨56, true, (19357/62500)⟩⟩, ⟨.polynomial 15, [11, 61, 36], ⟨69, true, (19357/62500)⟩⟩, ⟨.polynomial 16, [10, 62, 35], ⟨89, true, (350977/1000000)⟩⟩, ⟨.polynomial 17, [6, 48, 42], ⟨145, true, (15631/50000)⟩⟩, ⟨.polynomial 18, [49, 45, 18], ⟨149, true, (153987/500000)⟩⟩, ⟨.polynomial 19, [20, 19, 40], ⟨169, true, (19657/62500)⟩⟩, ⟨.polynomial 20, [25, 20, 39], ⟨189, true, (327787/1000000)⟩⟩, ⟨.polynomial 0, [78, 2, 68, 66, 36], ⟨14, true, (1849/15625)⟩⟩]
def state4 : List Endpoint := [⟨14, true, (1849/15625)⟩, ⟨189, true, (327787/1000000)⟩, ⟨169, true, (19657/62500)⟩, ⟨149, true, (153987/500000)⟩, ⟨145, true, (15631/50000)⟩, ⟨89, true, (350977/1000000)⟩, ⟨69, true, (19357/62500)⟩, ⟨56, true, (19357/62500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 21, [42, 8, 5, 61, 6, 60, 35], ⟨68, true, (54423/500000)⟩⟩, ⟨.polynomial 22, [43, 63, 2, 62, 3, 61, 36], ⟨168, true, (23639/200000)⟩⟩, ⟨.polynomial 23, [52, 48, 43, 6, 50, 49, 31], ⟨479, true, (96467/1000000)⟩⟩, ⟨.polynomial 24, [77, 2, 54], ⟨48, true, (147423/500000)⟩⟩, ⟨.polynomial 25, [58, 55, 2], ⟨148, true, (60839/200000)⟩⟩, ⟨.polynomial 26, [55, 29], ⟨248, true, (116181/1000000)⟩⟩, ⟨.polynomial 10, [10], ⟨134, false, (34369/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [32, 52, 25, 79, 76, 53, 9], ⟨179, true, (63753/500000)⟩⟩]
def state5 : List Endpoint := [⟨179, true, (63753/500000)⟩, ⟨134, false, (34369/50000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨148, true, (60839/200000)⟩, ⟨48, true, (147423/500000)⟩, ⟨479, true, (96467/1000000)⟩, ⟨168, true, (23639/200000)⟩, ⟨68, true, (54423/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [1, 62, 20, 69, 89, 18, 87], ⟨26, true, (71937/500000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [26, 61, 67, 70, 85, 9, 80], ⟨16, true, (19411/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [43, 57, 63, 21, 20, 19, 89], ⟨27, true, (170289/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 58, 64, 22, 85, 18, 1], ⟨67, true, (128907/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [45, 59, 65, 23, 48, 5], ⟨347, false, (558253/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [44, 5, 10, 66, 9, 83, 18], ⟨78, true, (44849/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [45, 6, 11, 67, 46, 44], ⟨478, false, (23221/40000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 59, 66, 67, 77, 43, 74], ⟨136, true, (77773/500000)⟩⟩]
def state6 : List Endpoint := [⟨136, true, (77773/500000)⟩, ⟨478, false, (23221/40000)⟩, ⟨78, true, (44849/250000)⟩, ⟨347, false, (558253/1000000)⟩, ⟨67, true, (128907/1000000)⟩, ⟨27, true, (170289/1000000)⟩, ⟨16, true, (19411/200000)⟩, ⟨26, true, (71937/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def kept7 : List Endpoint := [⟨136, true, (77773/500000)⟩, ⟨78, true, (44849/250000)⟩, ⟨347, false, (558253/1000000)⟩, ⟨67, true, (128907/1000000)⟩, ⟨27, true, (170289/1000000)⟩, ⟨26, true, (71937/500000)⟩, ⟨179, true, (63753/500000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨148, true, (60839/200000)⟩, ⟨479, true, (96467/1000000)⟩, ⟨145, true, (15631/50000)⟩, ⟨169, false, (51451/100000)⟩, ⟨167, true, (49769/500000)⟩, ⟨56, false, (597/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨137, true, (38003/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked7 : references state6 [0, 2, 3, 4, 5, 7, 8, 10, 11, 13, 20, 37, 39, 41, 42, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 95, 97] = some kept7 := by decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [11, 29, 6, 12, 10, 41, 40], ⟨457, true, (132697/1000000)⟩⟩, ⟨.polynomial 11, [6, 59, 51], ⟨24, true, (164937/500000)⟩⟩, ⟨.polynomial 12, [6, 58, 49], ⟨25, true, (356289/1000000)⟩⟩, ⟨.polynomial 14, [59, 6, 34], ⟨56, true, (314907/1000000)⟩⟩, ⟨.polynomial 27, [60, 5, 18], ⟨58, true, (20869/50000)⟩⟩, ⟨.polynomial 15, [8, 57, 34], ⟨69, true, (314907/1000000)⟩⟩, ⟨.polynomial 16, [7, 58, 33], ⟨89, true, (91349/250000)⟩⟩, ⟨.polynomial 17, [6, 45, 40], ⟨145, true, (318697/1000000)⟩⟩]
def state7 : List Endpoint := [⟨145, true, (318697/1000000)⟩, ⟨89, true, (91349/250000)⟩, ⟨69, true, (314907/1000000)⟩, ⟨58, true, (20869/50000)⟩, ⟨56, true, (314907/1000000)⟩, ⟨25, true, (356289/1000000)⟩, ⟨24, true, (164937/500000)⟩, ⟨457, true, (132697/1000000)⟩] ++ kept7
theorem checked7 : replayWithCorners facts clauses kept7 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 18, [46, 17, 14], ⟨149, true, (316973/1000000)⟩⟩, ⟨.polynomial 19, [21, 15, 38], ⟨169, true, (80011/250000)⟩⟩, ⟨.polynomial 0, [70, 1, 63, 61, 33], ⟨14, true, (11979/100000)⟩⟩, ⟨.polynomial 28, [62, 67, 49, 8, 60, 68, 36], ⟨127, true, (14283/100000)⟩⟩, ⟨.polynomial 2, [50, 7, 47, 69, 20, 68, 37], ⟨178, true, (6743/50000)⟩⟩, ⟨.polynomial 29, [41, 11, 6, 63, 7, 20, 37], ⟨68, true, (14439/125000)⟩⟩, ⟨.polynomial 23, [49, 46, 41, 6, 48, 47, 30], ⟨479, true, (4857/50000)⟩⟩, ⟨.polynomial 24, [73, 1, 51], ⟨48, true, (37689/125000)⟩⟩]
def state8 : List Endpoint := [⟨48, true, (37689/125000)⟩, ⟨479, true, (4857/50000)⟩, ⟨68, true, (14439/125000)⟩, ⟨178, true, (6743/50000)⟩, ⟨127, true, (14283/100000)⟩, ⟨14, true, (11979/100000)⟩, ⟨169, true, (80011/250000)⟩, ⟨149, true, (316973/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 10, [8], ⟨134, false, (681303/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [43, 67, 75, 22, 72, 5, 55], ⟨167, true, (24929/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [31, 49, 21, 74, 71, 50, 8], ⟨179, true, (8023/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [2, 58, 19, 64, 80, 17, 79], ⟨26, true, (147079/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [22, 57, 62, 65, 79, 9, 75], ⟨16, true, (48731/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [41, 54, 59, 20, 19, 18, 81], ⟨27, true, (86907/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [42, 55, 60, 21, 80, 18, 1], ⟨67, true, (129883/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [43, 56, 61, 22, 45, 6], ⟨347, false, (27707/50000)⟩⟩]
def state9 : List Endpoint := [⟨347, false, (27707/50000)⟩, ⟨67, true, (129883/1000000)⟩, ⟨27, true, (86907/500000)⟩, ⟨16, true, (48731/500000)⟩, ⟨26, true, (147079/1000000)⟩, ⟨179, true, (8023/62500)⟩, ⟨167, true, (24929/250000)⟩, ⟨134, false, (681303/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [42, 5, 9, 62, 8, 78, 17], ⟨78, true, (36703/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [43, 6, 10, 63, 44, 42], ⟨478, false, (579397/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 56, 62, 63, 72, 41, 69], ⟨136, true, (38917/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [38, 56, 8, 9, 19, 68, 67], ⟨457, true, (26759/200000)⟩⟩, ⟨.polynomial 11, [8, 86, 78], ⟨24, true, (333079/1000000)⟩⟩, ⟨.polynomial 12, [7, 85, 76], ⟨25, true, (179907/500000)⟩⟩, ⟨.polynomial 14, [86, 7, 61], ⟨56, true, (315883/1000000)⟩⟩, ⟨.polynomial 15, [8, 83, 60], ⟨69, true, (315883/1000000)⟩⟩]
def state10 : List Endpoint := [⟨69, true, (315883/1000000)⟩, ⟨56, true, (315883/1000000)⟩, ⟨25, true, (179907/500000)⟩, ⟨24, true, (333079/1000000)⟩, ⟨457, true, (26759/200000)⟩, ⟨136, true, (38917/250000)⟩, ⟨478, false, (579397/1000000)⟩, ⟨78, true, (36703/200000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 16, [7, 84, 59], ⟨89, true, (73903/200000)⟩⟩, ⟨.polynomial 17, [5, 71, 66], ⟨145, true, (63959/200000)⟩⟩, ⟨.polynomial 18, [72, 19, 15], ⟨149, true, (79627/250000)⟩⟩, ⟨.polynomial 19, [17, 16, 64], ⟨169, true, (80271/250000)⟩⟩, ⟨.polynomial 20, [23, 17, 63], ⟨189, true, (89057/250000)⟩⟩, ⟨.polynomial 0, [97, 2, 90, 88, 60], ⟨14, true, (60019/500000)⟩⟩, ⟨.polynomial 28, [89, 94, 76, 8, 87, 95, 63], ⟨127, true, (28661/200000)⟩⟩, ⟨.polynomial 29, [67, 10, 6, 89, 7, 46, 63], ⟨68, true, (116419/1000000)⟩⟩]
def state11 : List Endpoint := [⟨68, true, (116419/1000000)⟩, ⟨127, true, (28661/200000)⟩, ⟨14, true, (60019/500000)⟩, ⟨189, true, (89057/250000)⟩, ⟨169, true, (80271/250000)⟩, ⟨149, true, (79627/250000)⟩, ⟨145, true, (63959/200000)⟩, ⟨89, true, (73903/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨68, true, (116419/1000000)⟩, ⟨127, true, (28661/200000)⟩, ⟨14, true, (60019/500000)⟩, ⟨189, true, (89057/250000)⟩, ⟨169, true, (80271/250000)⟩, ⟨145, true, (63959/200000)⟩, ⟨89, true, (73903/200000)⟩, ⟨56, true, (315883/1000000)⟩, ⟨25, true, (179907/500000)⟩, ⟨24, true, (333079/1000000)⟩, ⟨457, true, (26759/200000)⟩, ⟨136, true, (38917/250000)⟩, ⟨347, false, (27707/50000)⟩, ⟨67, true, (129883/1000000)⟩, ⟨26, true, (147079/1000000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨137, true, (38003/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨345, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 16, 17, 20, 47, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 30, [32, 55, 3, 54, 4, 15, 28], ⟨168, true, (12539/100000)⟩⟩, ⟨.polynomial 23, [40, 37, 32, 6, 39, 38, 21], ⟨479, true, (48631/500000)⟩⟩, ⟨.polynomial 24, [64, 2, 42], ⟨48, true, (302419/1000000)⟩⟩, ⟨.polynomial 25, [46, 43, 2], ⟨148, true, (31139/100000)⟩⟩, ⟨.polynomial 10, [9], ⟨134, false, (136041/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [35, 59, 67, 19, 64, 6, 47], ⟨167, true, (4989/50000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [23, 41, 19, 66, 63, 42, 10], ⟨179, true, (12853/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [2, 50, 18, 56, 72, 16, 71], ⟨26, true, (147943/1000000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (147943/1000000)⟩, ⟨179, true, (12853/100000)⟩, ⟨167, true, (4989/50000)⟩, ⟨134, false, (136041/200000)⟩, ⟨148, true, (31139/100000)⟩, ⟨48, true, (302419/1000000)⟩, ⟨479, true, (48631/500000)⟩, ⟨168, true, (12539/100000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [20, 49, 54, 57, 71, 10, 67], ⟨16, true, (97537/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [33, 46, 51, 19, 18, 17, 73], ⟨27, true, (174901/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [34, 47, 52, 20, 72, 17, 1], ⟨67, true, (130067/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [35, 48, 53, 21, 37, 6], ⟨347, false, (138349/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [34, 5, 10, 54, 9, 70, 18], ⟨78, true, (92221/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [35, 6, 11, 55, 36, 34], ⟨478, false, (115837/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 48, 54, 55, 64, 33, 61], ⟨136, true, (155691/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [31, 48, 8, 9, 20, 60, 59], ⟨457, true, (66997/500000)⟩⟩]
def state13 : List Endpoint := [⟨457, true, (66997/500000)⟩, ⟨136, true, (155691/1000000)⟩, ⟨478, false, (115837/200000)⟩, ⟨78, true, (92221/500000)⟩, ⟨347, false, (138349/250000)⟩, ⟨67, true, (130067/1000000)⟩, ⟨27, true, (174901/1000000)⟩, ⟨16, true, (97537/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 11, [8, 78, 70], ⟨24, true, (333943/1000000)⟩⟩, ⟨.polynomial 12, [7, 77, 68], ⟨25, true, (360901/1000000)⟩⟩, ⟨.polynomial 14, [78, 7, 53], ⟨56, true, (316067/1000000)⟩⟩, ⟨.polynomial 27, [79, 6, 37], ⟨58, true, (211213/500000)⟩⟩, ⟨.polynomial 15, [9, 76, 53], ⟨69, true, (316067/1000000)⟩⟩, ⟨.polynomial 16, [8, 77, 52], ⟨89, true, (185221/500000)⟩⟩, ⟨.polynomial 17, [6, 64, 59], ⟨145, true, (159997/500000)⟩⟩, ⟨.polynomial 18, [65, 21, 16], ⟨149, true, (39849/125000)⟩⟩]
def state14 : List Endpoint := [⟨149, true, (39849/125000)⟩, ⟨145, true, (159997/500000)⟩, ⟨89, true, (185221/500000)⟩, ⟨69, true, (316067/1000000)⟩, ⟨58, true, (211213/500000)⟩, ⟨56, true, (316067/1000000)⟩, ⟨25, true, (360901/1000000)⟩, ⟨24, true, (333943/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 19, [18, 17, 57], ⟨169, true, (32131/100000)⟩⟩, ⟨.polynomial 0, [89, 1, 82, 80, 52], ⟨14, true, (30021/250000)⟩⟩, ⟨.polynomial 28, [81, 86, 68, 8, 79, 87, 55], ⟨127, true, (143451/1000000)⟩⟩, ⟨.polynomial 2, [69, 7, 66, 88, 23, 87, 56], ⟨178, true, (136509/1000000)⟩⟩, ⟨.polynomial 29, [60, 11, 6, 82, 7, 43, 56], ⟨68, true, (116633/1000000)⟩⟩, ⟨.polynomial 23, [68, 65, 60, 6, 67, 66, 49], ⟨479, true, (24321/250000)⟩⟩, ⟨.polynomial 24, [92, 1, 70], ⟨48, true, (302633/1000000)⟩⟩, ⟨.polynomial 10, [8], ⟨134, false, (340003/500000)⟩⟩]
def state15 : List Endpoint := [⟨134, false, (340003/500000)⟩, ⟨48, true, (302633/1000000)⟩, ⟨479, true, (24321/250000)⟩, ⟨68, true, (116633/1000000)⟩, ⟨178, true, (136509/1000000)⟩, ⟨127, true, (143451/1000000)⟩, ⟨14, true, (30021/250000)⟩, ⟨169, true, (32131/100000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [62, 86, 94, 24, 91, 5, 74], ⟨167, true, (99799/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [50, 68, 22, 93, 90, 69, 8], ⟨179, true, (25713/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [2, 77, 19, 83, 99, 17, 98], ⟨26, true, (29633/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [23, 76, 81, 84, 98, 9, 94], ⟨16, true, (97551/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [60, 73, 78, 20, 19, 18, 100], ⟨27, true, (10951/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 74, 79, 21, 99, 18, 1], ⟨67, true, (130101/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [62, 75, 80, 22, 64, 6], ⟨347, false, (276631/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [61, 5, 9, 81, 8, 97, 17], ⟨78, true, (46163/250000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (46163/250000)⟩, ⟨347, false, (276631/500000)⟩, ⟨67, true, (130101/1000000)⟩, ⟨27, true, (10951/62500)⟩, ⟨16, true, (97551/1000000)⟩, ⟨26, true, (29633/200000)⟩, ⟨179, true, (25713/200000)⟩, ⟨167, true, (99799/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨78, true, (46163/250000)⟩, ⟨347, false, (276631/500000)⟩, ⟨67, true, (130101/1000000)⟩, ⟨27, true, (10951/62500)⟩, ⟨26, true, (29633/200000)⟩, ⟨179, true, (25713/200000)⟩, ⟨167, true, (99799/1000000)⟩, ⟨479, true, (24321/250000)⟩, ⟨178, true, (136509/1000000)⟩, ⟨145, true, (159997/500000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨137, true, (38003/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 10, 12, 17, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [17, 5, 7, 36, 18, 16], ⟨478, false, (28957/50000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 29, 35, 36, 45, 15, 42], ⟨136, true, (9731/62500)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [13, 29, 7, 8, 11, 41, 40], ⟨457, true, (13403/100000)⟩⟩, ⟨.polynomial 11, [7, 59, 51], ⟨24, true, (66833/200000)⟩⟩, ⟨.polynomial 12, [7, 58, 49], ⟨25, true, (5644/15625)⟩⟩, ⟨.polynomial 14, [59, 7, 34], ⟨56, true, (316101/1000000)⟩⟩, ⟨.polynomial 15, [8, 56, 33], ⟨69, true, (316101/1000000)⟩⟩, ⟨.polynomial 16, [7, 57, 32], ⟨89, true, (92663/250000)⟩⟩]
def state17 : List Endpoint := [⟨89, true, (92663/250000)⟩, ⟨69, true, (316101/1000000)⟩, ⟨56, true, (316101/1000000)⟩, ⟨25, true, (5644/15625)⟩, ⟨24, true, (66833/200000)⟩, ⟨457, true, (13403/100000)⟩, ⟨136, true, (9731/62500)⟩, ⟨478, false, (28957/50000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 17, [5, 44, 39], ⟨145, true, (32003/100000)⟩⟩, ⟨.polynomial 18, [45, 16, 14], ⟨149, true, (318849/1000000)⟩⟩, ⟨.polynomial 19, [16, 15, 37], ⟨169, true, (80341/250000)⟩⟩, ⟨.polynomial 20, [19, 16, 36], ⟨189, true, (179037/500000)⟩⟩, ⟨.polynomial 0, [70, 2, 63, 61, 33], ⟨14, true, (120093/1000000)⟩⟩, ⟨.polynomial 28, [62, 67, 49, 8, 60, 68, 36], ⟨127, true, (71747/500000)⟩⟩, ⟨.polynomial 29, [40, 10, 6, 62, 7, 24, 36], ⟨68, true, (29171/250000)⟩⟩, ⟨.polynomial 30, [41, 64, 3, 63, 4, 25, 37], ⟨168, true, (125623/1000000)⟩⟩]
def state18 : List Endpoint := [⟨168, true, (125623/1000000)⟩, ⟨68, true, (29171/250000)⟩, ⟨127, true, (71747/500000)⟩, ⟨14, true, (120093/1000000)⟩, ⟨189, true, (179037/500000)⟩, ⟨169, true, (80341/250000)⟩, ⟨149, true, (318849/1000000)⟩, ⟨145, true, (32003/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 23, [49, 46, 41, 7, 48, 47, 31], ⟨479, true, (12161/125000)⟩⟩, ⟨.polynomial 24, [73, 2, 51], ⟨48, true, (75671/250000)⟩⟩, ⟨.polynomial 25, [55, 52, 2], ⟨148, true, (311623/1000000)⟩⟩, ⟨.polynomial 10, [10], ⟨134, false, (67997/100000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [44, 68, 76, 24, 73, 6, 56], ⟨167, true, (19961/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [33, 50, 23, 75, 72, 51, 10], ⟨179, true, (64287/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [2, 59, 20, 65, 81, 18, 80], ⟨26, true, (7411/50000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [24, 58, 63, 66, 80, 10, 76], ⟨16, true, (48777/500000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (48777/500000)⟩, ⟨26, true, (7411/50000)⟩, ⟨179, true, (64287/500000)⟩, ⟨167, true, (19961/200000)⟩, ⟨134, false, (67997/100000)⟩, ⟨148, true, (311623/1000000)⟩, ⟨48, true, (75671/250000)⟩, ⟨479, true, (12161/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [43, 55, 60, 21, 20, 19, 82], ⟨27, true, (175303/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [44, 56, 61, 22, 81, 19, 1], ⟨67, true, (32527/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [43, 4, 9, 62, 8, 78, 18], ⟨78, true, (184701/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [44, 5, 10, 63, 45, 43], ⟨478, false, (72391/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 56, 62, 63, 72, 42, 69], ⟨136, true, (155697/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [40, 56, 7, 8, 20, 68, 67], ⟨457, true, (33509/250000)⟩⟩, ⟨.polynomial 11, [7, 86, 78], ⟨24, true, (16711/50000)⟩⟩, ⟨.polynomial 12, [6, 85, 76], ⟨25, true, (361303/1000000)⟩⟩]
def state20 : List Endpoint := [⟨25, true, (361303/1000000)⟩, ⟨24, true, (16711/50000)⟩, ⟨457, true, (33509/250000)⟩, ⟨136, true, (155697/1000000)⟩, ⟨478, false, (72391/125000)⟩, ⟨78, true, (184701/1000000)⟩, ⟨67, true, (32527/250000)⟩, ⟨27, true, (175303/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨25, true, (361303/1000000)⟩, ⟨24, true, (16711/50000)⟩, ⟨457, true, (33509/250000)⟩, ⟨136, true, (155697/1000000)⟩, ⟨78, true, (184701/1000000)⟩, ⟨67, true, (32527/250000)⟩, ⟨16, true, (48777/500000)⟩, ⟨26, true, (7411/50000)⟩, ⟨179, true, (64287/500000)⟩, ⟨167, true, (19961/200000)⟩, ⟨148, true, (311623/1000000)⟩, ⟨479, true, (12161/125000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨169, false, (51451/100000)⟩, ⟨56, false, (597/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨137, true, (38003/250000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 5, 6, 8, 9, 10, 11, 13, 15, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 14, [52, 5, 30], ⟨56, true, (79027/250000)⟩⟩, ⟨.polynomial 27, [53, 5, 16], ⟨58, true, (84537/200000)⟩⟩, ⟨.polynomial 15, [7, 50, 30], ⟨69, true, (79027/250000)⟩⟩, ⟨.polynomial 16, [7, 51, 29], ⟨89, true, (370701/1000000)⟩⟩, ⟨.polynomial 17, [6, 40, 36], ⟨145, true, (80009/250000)⟩⟩, ⟨.polynomial 19, [14, 13, 33], ⟨169, true, (321379/1000000)⟩⟩, ⟨.polynomial 28, [53, 58, 42, 6, 51, 59, 30], ⟨127, true, (28701/200000)⟩⟩, ⟨.polynomial 2, [43, 5, 40, 60, 17, 59, 31], ⟨178, true, (2134/15625)⟩⟩]
def state21 : List Endpoint := [⟨178, true, (2134/15625)⟩, ⟨127, true, (28701/200000)⟩, ⟨169, true, (321379/1000000)⟩, ⟨145, true, (80009/250000)⟩, ⟨89, true, (370701/1000000)⟩, ⟨69, true, (79027/250000)⟩, ⟨58, true, (84537/200000)⟩, ⟨56, true, (79027/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 29, [35, 9, 4, 54, 5, 20, 31], ⟨68, true, (14587/125000)⟩⟩, ⟨.polynomial 24, [63, 0, 43], ⟨48, true, (37837/125000)⟩⟩, ⟨.polynomial 10, [5], ⟨134, false, (169991/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [36, 57, 65, 18, 62, 4, 47], ⟨167, true, (99807/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [26, 42, 17, 64, 61, 43, 6], ⟨179, true, (2009/15625)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [2, 50, 16, 55, 69, 14, 68], ⟨26, true, (74117/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [34, 46, 50, 16, 68, 13, 20], ⟨67, true, (130109/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [33, 2, 26, 51, 5, 65, 11], ⟨78, true, (23089/125000)⟩⟩]
def state22 : List Endpoint := [⟨78, true, (23089/125000)⟩, ⟨67, true, (130109/1000000)⟩, ⟨26, true, (74117/500000)⟩, ⟨179, true, (2009/15625)⟩, ⟨167, true, (99807/1000000)⟩, ⟨134, false, (169991/250000)⟩, ⟨48, true, (37837/125000)⟩, ⟨68, true, (14587/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 4,8, false⟩, [34, 3, 27, 52, 35, 33], ⟨478, false, (4633/8000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 46, 51, 52, 60, 33, 57], ⟨136, true, (77849/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 4,5, false⟩, [31, 46, 5, 6, 13, 57, 56], ⟨457, true, (134037/1000000)⟩⟩, ⟨.polynomial 11, [5, 73, 65], ⟨24, true, (167117/500000)⟩⟩, ⟨.polynomial 15, [5, 68, 48], ⟨69, true, (316109/1000000)⟩⟩, ⟨.polynomial 16, [5, 69, 47], ⟨89, true, (46339/125000)⟩⟩, ⟨.polynomial 17, [3, 58, 54], ⟨145, true, (320037/1000000)⟩⟩, ⟨.polynomial 19, [11, 10, 51], ⟨169, true, (321383/1000000)⟩⟩]
def state23 : List Endpoint := [⟨169, true, (321383/1000000)⟩, ⟨145, true, (320037/1000000)⟩, ⟨89, true, (46339/125000)⟩, ⟨69, true, (316109/1000000)⟩, ⟨24, true, (167117/500000)⟩, ⟨457, true, (134037/1000000)⟩, ⟨136, true, (77849/500000)⟩, ⟨478, false, (4633/8000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨169, true, (321383/1000000)⟩, ⟨145, true, (320037/1000000)⟩, ⟨89, true, (46339/125000)⟩, ⟨69, true, (316109/1000000)⟩, ⟨24, true, (167117/500000)⟩, ⟨136, true, (77849/500000)⟩, ⟨67, true, (130109/1000000)⟩, ⟨179, true, (2009/15625)⟩, ⟨167, true, (99807/1000000)⟩, ⟨178, true, (2134/15625)⟩, ⟨16, true, (48777/500000)⟩, ⟨479, true, (12161/125000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨56, false, (597/1000)⟩, ⟨578, true, (18123/125000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 6, 9, 11, 12, 16, 30, 35, 36, 38, 39, 42, 45, 46, 47, 48, 50, 51, 52, 54, 55, 57, 58, 60, 61, 65, 66, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 20, [9, 7, 20], ⟨189, true, (44769/125000)⟩⟩, ⟨.polynomial 29, [22, 5, 3, 33, 4, 13, 19], ⟨68, true, (58349/500000)⟩⟩, ⟨.polynomial 30, [23, 35, 1, 34, 2, 14, 20], ⟨168, true, (62817/500000)⟩⟩, ⟨.polynomial 24, [42, 1, 29], ⟨48, true, (151349/500000)⟩⟩, ⟨.polynomial 25, [32, 30, 1], ⟨148, true, (155817/500000)⟩⟩, ⟨.polynomial 31, [5, 21], ⟨369, true, (52307/500000)⟩⟩, ⟨.polynomial 10, [7], ⟨134, false, (679963/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [20, 30, 13, 44, 42, 31, 7], ⟨179, true, (128577/1000000)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (128577/1000000)⟩, ⟨134, false, (679963/1000000)⟩, ⟨369, true, (52307/500000)⟩, ⟨148, true, (155817/500000)⟩, ⟨48, true, (151349/500000)⟩, ⟨168, true, (62817/500000)⟩, ⟨68, true, (58349/500000)⟩, ⟨189, true, (44769/125000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [1, 36, 13, 38, 49, 12, 48], ⟨26, true, (148237/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,8, false⟩, [24, 1, 20, 36, 5, 45, 11], ⟨78, true, (36943/200000)⟩⟩, ⟨.polynomial 11, [1, 49, 42], ⟨24, true, (334237/1000000)⟩⟩, ⟨.polynomial 27, [48, 1, 25], ⟨58, true, (422699/1000000)⟩⟩, ⟨.polynomial 16, [2, 46, 32], ⟨89, true, (74143/200000)⟩⟩, ⟨.polynomial 18, [40, 24, 5], ⟨149, true, (63773/200000)⟩⟩, ⟨.polynomial 19, [22, 6, 36], ⟨169, true, (40173/125000)⟩⟩, ⟨.polynomial 2, [42, 3, 40, 53, 10, 52, 34], ⟨178, true, (136579/1000000)⟩⟩]
def state25 : List Endpoint := [⟨178, true, (136579/1000000)⟩, ⟨169, true, (40173/125000)⟩, ⟨149, true, (63773/200000)⟩, ⟨89, true, (74143/200000)⟩, ⟨58, true, (422699/1000000)⟩, ⟨24, true, (334237/1000000)⟩, ⟨78, true, (36943/200000)⟩, ⟨26, true, (148237/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨178, true, (136579/1000000)⟩, ⟨169, true, (40173/125000)⟩, ⟨149, true, (63773/200000)⟩, ⟨89, true, (74143/200000)⟩, ⟨24, true, (334237/1000000)⟩, ⟨179, true, (128577/1000000)⟩, ⟨369, true, (52307/500000)⟩, ⟨148, true, (155817/500000)⟩, ⟨69, true, (316109/1000000)⟩, ⟨16, true, (48777/500000)⟩, ⟨248, true, (116181/1000000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 5, 8, 10, 11, 19, 26, 28, 33, 34, 36, 37, 41, 42, 43, 44, 45, 47, 48, 50, 55] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 29, [14, 4, 3, 21, 8, 10, 12], ⟨68, true, (116699/1000000)⟩⟩, ⟨.polynomial 24, [24, 0, 17], ⟨48, true, (302699/1000000)⟩⟩, ⟨.polynomial 32, [2, 7, 15], ⟨189, true, (89539/250000)⟩⟩, ⟨.polynomial 33, [4, 14], ⟨269, true, (1757/12500)⟩⟩]
def state26 : List Endpoint := [⟨269, true, (1757/12500)⟩, ⟨189, true, (89539/250000)⟩, ⟨48, true, (302699/1000000)⟩, ⟨68, true, (116699/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-302699/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-155817/500000),[])]
def factor3 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-89539/250000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-63773/200000),[])]
def factor5 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-48777/500000),[])]
def factor6 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-279/1000),[])]
def factor7 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-136579/1000000),[])]
def factor8 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-52307/500000),[])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] false
end CoordinateRelation14
def factor14 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((32/125),[]), (-1,[11]), (-1,[5, 10]), (1,[3, 10])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-1757/12500),[])]
def factor16 : Polynomial := [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨48, true, (302699/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((302699/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨148, true, (155817/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((155817/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (89539/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((89539/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (63773/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((63773/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (48777/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((48777/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (136579/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((136579/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (52307/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((52307/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,1,8) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation14.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation14.rel.index facts true).getD [] = (CoordinateRelation14.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation14.rel.terms) hs (by decide +kernel) hr
    unfold factor14
    norm_num [CoordinateRelation14.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨269, true, (1757/12500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((1757/12500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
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

def terminalBox : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((1077/4000),(220/251)), ((31/251),(74633/100000)), ((140243/1000000),(164073/250000)), ((258709/500000),(220/251)), ((611627/1000000),1), ((31/251),(516207/1000000)), ((31/251),(31657/55000)), ((743283/1000000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((25911/200000),(220/251)), ((31/251),(220/251)), ((31/251),(164073/250000)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(558181/1000000)), ((31/251),(31657/55000)), ((743283/1000000),1)]
def cutGroup0 : List Cut := [⟨0,11,false,(143449/250000)⟩, ⟨1,10,true,(611627/1000000)⟩, ⟨2,11,false,(564861/1000000)⟩, ⟨3,13,true,(304687/500000)⟩, ⟨4,13,true,(743283/1000000)⟩, ⟨5,6,true,(25911/200000)⟩, ⟨6,8,false,(164073/250000)⟩, ⟨6,11,false,(558181/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(31657/55000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((52233/200000),(220/251)), ((31/251),(74633/100000)), ((140243/1000000),(164073/250000)), ((258709/500000),(220/251)), ((611627/1000000),1), ((31/251),(516207/1000000)), ((31/251),(31657/55000)), ((743283/1000000),1)]
def cutGroup1 : List Cut := [⟨7,9,true,(145911/500000)⟩, ⟨8,9,true,(258709/500000)⟩, ⟨9,6,true,(25367/100000)⟩, ⟨10,8,true,(140243/1000000)⟩, ⟨11,7,false,(156699/200000)⟩, ⟨12,7,false,(74633/100000)⟩, ⟨13,6,true,(52233/200000)⟩, ⟨14,11,false,(516207/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def cutGroup2 : List Cut := [⟨15,6,true,(52813/200000)⟩, ⟨16,6,true,(1077/4000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state26, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hBEP hBFP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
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
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hkept26 := retain_endpoints hstate25 retainChecked26
  have hstate26 := replayWithCorners_sound hs hx hr hkept26 checked26
  exact coordinate_bounds p hs hstate26


end Stage0

theorem bounds_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6)))
    (hBFP : OrientHolds false (Bracket.eval W (2,5,6))) : Stage0.terminalBox.Holds (coords a h b c e f X) := by
  exact Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hBEP hBFP

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.BoundsRmmmpm
