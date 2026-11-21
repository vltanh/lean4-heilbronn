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

/-! The scalar contradiction of the RE/SH route rmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmppm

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (9,2,6) true, Bracket.fact (4,1,6) true, Bracket.fact (8,9,6) false, Bracket.fact (6,9,0) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,6,4) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) true, Bracket.fact (0,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  have hbox := p.coarseBox_holds hP hQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) true :: Bracket.fact (0,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) true hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,6,4) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central false, .hull 4, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,2,8) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 2, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,2,4) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩]) ht16 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 7) (V 4) (V 6) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 4 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 1 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,9,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (4,1,6) true
    change 0 < sarea (W 4) (W 1) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (4,1,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    change 0 < sarea (W 9) (W 2) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,2,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,2,6) false) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,6) false hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (2,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
          [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (9,2,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht21 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht21 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (9,3,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨347, false, (48400/63001)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,7) true (48400/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 7 true
              [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3])] ((48400/63001))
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
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,1,9) false (5983173/13805000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 9 false
              [(1,[5, 12]), (-1,[0, 12])] ((5983173/13805000))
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
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(-1,[34, 478]), (-1,[47, 348]), (1,[48, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,2,4,5,7⟩
def clause : Clause := [[(-1,[124, 157]), (-1,[125, 147]), (1,[127, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (-1,[57, 147]), (1,[17, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (1,[17, 479]), (-1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨9,0,3,1,6⟩
def clause : Clause := [[(-1,[39, 169]), (-1,[19, 369]), (1,[69, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(-1,[145, 79]), (-1,[159, 47]), (1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 9 5 1 6 7
def clause : Clause := [[(-1,[156, 79]), (-1,[167, 59]), (1,[567, 19]), (-1,[157, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 5 0 1 7 9
def clause : Clause := [[(-1,[17, 359]), (-1,[179, 35]), (-1,[79, 135]), (1,[19, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(1,[257, 149]), (-1,[579, 124]), (-1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 5 8 0 1 7 9
def clause : Clause := [[(-1,[17, 589]), (-1,[179, 58]), (-1,[79, 158]), (1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 8 9 0 4 1 6
def clause : Clause := [[(-1,[14, 689]), (-1,[146, 89]), (1,[16, 489]), (-1,[46, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(1,[14]), (-1,[16]), (-1,[46]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,6,9)
def clause : Clause := [[(-1,[46]), (-1,[69]), (1,[49]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.supportPent (1,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C33

namespace C34
def rel : Relation := Relation.supportPent (9,6,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C34

namespace C35
def rel : Relation := Relation.supportPent (9,8,3,2,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C36

namespace C37
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C37

namespace C38
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((249/1000),[]), (-1,[(3,8,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [((249/1000),[]), (-1,[(1,0,2)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (0,1,4,8,3) false (1156/625)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,4,1) 6
def clause : Clause := [[(1,[14]), (-1,[46]), (-1,[146]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,1,9) 7
def clause : Clause := [[(1,[129]), (-1,[127]), (-1,[179]), (-1,[279])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,4,5,7⟩
def clause : Clause := [[(-1,[14, 157]), (-1,[15, 147]), (1,[17, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨9,0,4,5,7⟩
def clause : Clause := [[(-1,[49, 579]), (1,[59, 479]), (-1,[79, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 0 4 3 1 6 9
def clause : Clause := [[(1,[136, 49]), (-1,[169, 34]), (-1,[369, 14]), (-1,[139, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 0 4 1 6 8 9
def clause : Clause := [[(1,[168, 49]), (-1,[689, 14]), (-1,[189, 46]), (-1,[169, 48])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 0 7 3 1 6 9
def clause : Clause := [[(-1,[136, 79]), (-1,[169, 37]), (-1,[369, 17]), (1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.six 2 8 0 3 4 1
def clause : Clause := [[(1,[34, 128]), (-1,[134, 28]), (-1,[14, 238]), (-1,[13, 248])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 8 3 1 6 9
def clause : Clause := [[(1,[136, 289]), (-1,[169, 238]), (-1,[369, 128]), (-1,[139, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(1,[57, 149]), (-1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(-1,[34, 168]), (1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(-1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 6 9 0 3 4 1
def clause : Clause := [[(-1,[34, 169]), (1,[134, 69]), (-1,[14, 369]), (-1,[13, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 7 9 0 4 5 1
def clause : Clause := [[(-1,[45, 179]), (-1,[145, 79]), (1,[15, 479]), (-1,[14, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(1,[15, 789]), (-1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 8 9 0 3 4 1
def clause : Clause := [[(-1,[34, 189]), (1,[134, 89]), (-1,[14, 389]), (-1,[13, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (4,5,1,8)
def clause : Clause := [[(-1,[145]), (-1,[148]), (1,[458]), (1,[158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C83

namespace C84
def rel : Relation := Relation.quad (4,5,9,8) [6] true
def clause : Clause := [(rel.index facts true).getD []]
end C84

namespace C85
def rel : Relation := Relation.supportPent (0,3,8,6,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C85

namespace C86
def rel : Relation := Relation.supportPent (1,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

namespace C87
def terms : SignedPoly := earSupportTerms (0,3,4,7,1) true (1776889/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C87

namespace C88
def rel : Relation := Relation.fan (0,4,9) 6
def clause : Clause := [[(1,[49]), (-1,[46]), (-1,[469]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(1,[136, 389]), (-1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨9,0,2,1,7⟩
def clause : Clause := [[(-1,[29, 179]), (1,[19, 279]), (-1,[79, 129])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨9,0,1,6,7⟩
def clause : Clause := [[(1,[19, 679]), (-1,[69, 179]), (-1,[79, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨9,2,5,1,8⟩
def clause : Clause := [[(1,[259, 189]), (-1,[129, 589]), (-1,[289, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨9,3,5,1,8⟩
def clause : Clause := [[(1,[359, 189]), (-1,[139, 589]), (-1,[389, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 0 9 4 5 1 7
def clause : Clause := [[(-1,[145, 79]), (-1,[157, 49]), (-1,[147, 59]), (1,[457, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 5 1 0 7 8 9
def clause : Clause := [[(-1,[78, 159]), (1,[789, 15]), (-1,[89, 157]), (-1,[79, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 6 7 0 3 4 1
def clause : Clause := [[(-1,[34, 167]), (1,[134, 67]), (-1,[14, 367]), (-1,[13, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (0,2,3,1)
def clause : Clause := [[(-1,[23]), (-1,[13]), (1,[12]), (1,[123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (0,2,4,1)
def clause : Clause := [[(-1,[24]), (-1,[14]), (1,[12]), (1,[124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,2,1,9)
def clause : Clause := [[(1,[12]), (-1,[19]), (-1,[29]), (1,[129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,3,4,1)
def clause : Clause := [[(-1,[34]), (-1,[14]), (1,[13]), (1,[134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.supportPent (9,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C112

namespace C113
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨3,0,4,1,8⟩
def clause : Clause := [[(1,[34, 138]), (-1,[13, 348]), (-1,[38, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(1,[14, 469]), (-1,[46, 149]), (-1,[49, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (-1,[124, 79]), (1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 8 9 2 3 4 1
def clause : Clause := [[(-1,[234, 189]), (1,[134, 289]), (-1,[124, 389]), (-1,[123, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨3,0,1,8,9⟩
def clause : Clause := [[(-1,[13, 389]), (-1,[38, 139]), (1,[39, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def terms : SignedPoly := earSupportTerms (2,3,4,7,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C123

namespace C124
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨3,2,4,7,8⟩
def clause : Clause := [[(1,[234, 378]), (-1,[237, 348]), (-1,[238, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨9,0,5,7,8⟩
def clause : Clause := [[(1,[59, 789]), (-1,[79, 589]), (-1,[89, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨9,3,1,6,8⟩
def clause : Clause := [[(-1,[139, 689]), (1,[369, 189]), (-1,[389, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 5 1 3 6 8 9
def clause : Clause := [[(-1,[368, 159]), (-1,[689, 135]), (-1,[389, 156]), (1,[369, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (-1,[134, 79]), (1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(1,[17]), (1,[78]), (-1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [[(-1,[457]), (-1,[478]), (1,[458]), (1,[578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (4,7,8,9)
def clause : Clause := [[(1,[478]), (-1,[489]), (1,[479]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.supportPent (1,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C136

namespace C137
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨4,0,6,7,8⟩
def clause : Clause := [[(-1,[46, 478]), (1,[47, 468]), (-1,[48, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (1,[47, 137]), (-1,[17, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (-1,[134, 57]), (1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 1 6 0 3 4 8
def clause : Clause := [[(-1,[34, 168]), (-1,[348, 16]), (1,[48, 136]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.six 1 7 0 6 8 9
def clause : Clause := [[(-1,[68, 179]), (-1,[689, 17]), (-1,[89, 167]), (1,[69, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.six 8 9 0 3 1 6
def clause : Clause := [[(-1,[13, 689]), (1,[136, 89]), (-1,[16, 389]), (-1,[36, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨0,3,4,1,8⟩
def clause : Clause := [[(1,[34, 18]), (-1,[13, 48]), (-1,[38, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨0,3,1,6,8⟩
def clause : Clause := [[(-1,[13, 68]), (1,[36, 18]), (-1,[38, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨4,0,3,6,7⟩
def clause : Clause := [[(-1,[34, 467]), (-1,[46, 347]), (1,[47, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(1,[136, 89]), (-1,[169, 38]), (-1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.six 3 8 0 1 7 9
def clause : Clause := [[(-1,[17, 389]), (-1,[179, 38]), (-1,[79, 138]), (1,[19, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.six 4 6 0 3 1 8
def clause : Clause := [[(-1,[13, 468]), (-1,[138, 46]), (1,[18, 346]), (-1,[38, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 5 1 0 4 7 9
def clause : Clause := [[(-1,[47, 159]), (1,[479, 15]), (-1,[79, 145]), (-1,[49, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 1 7 0 3 6 9
def clause : Clause := [[(-1,[36, 179]), (-1,[369, 17]), (1,[69, 137]), (-1,[39, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 1 8 0 5 7 9
def clause : Clause := [[(1,[57, 189]), (-1,[579, 18]), (-1,[79, 158]), (-1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (1,[89, 367]), (-1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.supportPent (6,0,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨0,2,3,6,8⟩
def clause : Clause := [[(-1,[23, 68]), (-1,[26, 38]), (1,[28, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.plucker ⟨1,0,3,6,8⟩
def clause : Clause := [[(-1,[13, 168]), (-1,[16, 138]), (1,[18, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.plucker ⟨1,0,6,8,9⟩
def clause : Clause := [[(1,[16, 189]), (-1,[18, 169]), (-1,[19, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(-1,[36, 167]), (-1,[16, 367]), (1,[67, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (-1,[16, 369]), (1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(-1,[16, 689]), (-1,[68, 169]), (1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (-1,[268, 169]), (1,[269, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.plucker ⟨8,0,2,3,6⟩
def clause : Clause := [[(-1,[28, 368]), (1,[38, 268]), (-1,[68, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.plucker ⟨8,0,3,1,6⟩
def clause : Clause := [[(-1,[38, 168]), (-1,[18, 368]), (1,[68, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C174

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,6,3,2,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,8,3,2,1) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C36.terms (by simpa [C36.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C37.terms (by
      have h := p.upper_area.1
      norm_num [C37.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C38.terms (by
      have h := p.upper_area.2
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 2) (by decide) hO
      change sarea (W 3) (W 8) (W 4) < 249/1000 at hcap
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 7) (by decide) hO
      change sarea (W 1) (W 0) (W 2) < 249/1000 at hcap
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 0 1 4 8 3 false (66/125) (66/125) (38/125) (1156/625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,1,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,4) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,4,8) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,1,8) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,8) [6] true (by decide +kernel),
    support_pent_clause p.domain hs (0,3,8,6,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 0 3 4 7 1 true (501/1000) (66/125) (38/125) (1776889/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (0,3,4) true (501/1000) (190743992899/759275000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (0,3,4) true (190743992899/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-190743992899/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (3,4,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,7,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,7,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 2 3 4 7 1 true (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,7) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,7,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,7,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel true (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel false (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel true (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel true (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel false (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel false (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel true (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,0,2,3,8) true (by decide +kernel) (by decide +kernel),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel true (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel true (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel true (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel true (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel false (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel true (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 69, 27], ⟨17, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [6, 45, 37], ⟨457, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [91, 79, 88, 85, 26], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 3, [86, 74, 0, 77, 19], ⟨39, true, (7711/40000)⟩⟩, ⟨.polynomial 4, [88, 43, 82, 60, 13], ⟨48, true, (7813/62500)⟩⟩, ⟨.polynomial 5, [71, 41, 67, 49, 10], ⟨127, true, (22731/200000)⟩⟩, ⟨.polynomial 6, [64, 42, 61, 50, 11], ⟨137, true, (137151/1000000)⟩⟩, ⟨.polynomial 7, [85, 43, 82, 51, 6], ⟨457, true, (69917/500000)⟩⟩]
def state0 : List Endpoint := [⟨457, true, (69917/500000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨127, true, (22731/200000)⟩, ⟨48, true, (7813/62500)⟩, ⟨39, true, (7711/40000)⟩, ⟨13, true, (11851/125000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [86, 35, 77, 52, 7], ⟨479, true, (69917/500000)⟩⟩, ⟨.polynomial 9, [5, 38, 80, 59, 15], ⟨69, true, (3611/31250)⟩⟩, ⟨.polynomial 10, [58, 79, 44, 88, 56, 83, 13], ⟨57, true, (21037/200000)⟩⟩, ⟨.polynomial 11, [48, 80, 41, 85, 47, 1, 25], ⟨567, true, (52309/500000)⟩⟩, ⟨.polynomial 12, [37, 70, 38, 69, 41, 68, 20], ⟨168, true, (54427/500000)⟩⟩, ⟨.polynomial 13, [86, 66, 40, 96, 82, 68, 27], ⟨357, true, (101049/500000)⟩⟩, ⟨.polynomial 14, [46, 80, 74, 62, 75, 58, 17], ⟨257, true, (128681/1000000)⟩⟩, ⟨.polynomial 15, [66, 58, 40, 73, 64, 60, 19], ⟨369, true, (98363/1000000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (98363/1000000)⟩, ⟨257, true, (128681/1000000)⟩, ⟨357, true, (101049/500000)⟩, ⟨168, true, (54427/500000)⟩, ⟨567, true, (52309/500000)⟩, ⟨57, true, (21037/200000)⟩, ⟨69, true, (3611/31250)⟩, ⟨479, true, (69917/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [99, 55, 70, 94, 98, 8, 25], ⟨58, true, (51209/250000)⟩⟩, ⟨.polynomial 17, [90, 48, 44, 0, 86, 52, 31], ⟨578, true, (123777/1000000)⟩⟩, ⟨.polynomial 18, [101, 47, 95, 2, 15, 51, 25], ⟨69, true, (176467/1000000)⟩⟩, ⟨.polynomial 19, [102, 46, 74, 88, 16, 51, 35], ⟨379, true, (13297/100000)⟩⟩, ⟨.polynomial 20, [103, 46, 97, 69, 17, 51, 27], ⟨89, true, (4369/25000)⟩⟩, ⟨.polynomial 21, [101, 46, 66, 0, 100, 47, 23], ⟨16, true, (18983/200000)⟩⟩, ⟨.polynomial 22, [101, 0, 67], ⟨14, true, (56183/200000)⟩⟩, ⟨.polynomial 23, [102, 4, 63], ⟨49, true, (362467/1000000)⟩⟩]
def state2 : List Endpoint := [⟨49, true, (362467/1000000)⟩, ⟨14, true, (56183/200000)⟩, ⟨16, true, (18983/200000)⟩, ⟨89, true, (4369/25000)⟩, ⟨379, true, (13297/100000)⟩, ⟨69, true, (176467/1000000)⟩, ⟨578, true, (123777/1000000)⟩, ⟨58, true, (51209/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [13, 97, 60], ⟨15, true, (58237/200000)⟩⟩, ⟨.polynomial 25, [10, 19, 61], ⟨125, true, (41917/125000)⟩⟩, ⟨.polynomial 26, [83, 10, 66], ⟨349, true, (284363/1000000)⟩⟩, ⟨.polynomial 27, [13, 20, 63], ⟨135, true, (432249/1000000)⟩⟩, ⟨.polynomial 28, [20, 72, 64], ⟨145, true, (162917/500000)⟩⟩, ⟨.polynomial 29, [74, 70, 16], ⟨148, true, (147427/500000)⟩⟩, ⟨.polynomial 30, [74, 21, 57], ⟨149, true, (162917/500000)⟩⟩, ⟨.polynomial 31, [67, 19, 61], ⟨156, true, (145309/500000)⟩⟩]
def state3 : List Endpoint := [⟨156, true, (145309/500000)⟩, ⟨149, true, (162917/500000)⟩, ⟨148, true, (147427/500000)⟩, ⟨145, true, (162917/500000)⟩, ⟨135, true, (432249/1000000)⟩, ⟨349, true, (284363/1000000)⟩, ⟨125, true, (41917/125000)⟩, ⟨15, true, (58237/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [68, 14, 60], ⟨158, true, (309777/1000000)⟩⟩, ⟨.polynomial 33, [99, 37], ⟨128, true, (112021/1000000)⟩⟩, ⟨.polynomial 34, [63, 44], ⟨269, true, (122023/1000000)⟩⟩, ⟨.polynomial 35, [61, 45], ⟨289, true, (122023/1000000)⟩⟩, ⟨.polynomial 36, [11], ⟨13, true, (58237/200000)⟩⟩, ⟨.polynomial 37, [8], ⟨134, false, (337083/500000)⟩⟩, ⟨.polynomial 38, [10], ⟨345, false, (567751/1000000)⟩⟩, ⟨.polynomial 39, [], ⟨348, false, (249/1000)⟩⟩]
def state4 : List Endpoint := [⟨348, false, (249/1000)⟩, ⟨345, false, (567751/1000000)⟩, ⟨134, false, (337083/500000)⟩, ⟨13, true, (58237/200000)⟩, ⟨289, true, (122023/1000000)⟩, ⟨269, true, (122023/1000000)⟩, ⟨128, true, (112021/1000000)⟩, ⟨158, true, (309777/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [], ⟨458, false, (249/1000)⟩⟩, ⟨.polynomial 41, [], ⟨12, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 6, 7,9, true⟩, [61, 89, 118, 121, 111, 33, 74], ⟨679, true, (6207/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [61, 88, 21, 122, 6, 5], ⟨136, false, (471673/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 1,9, false⟩, [62, 89, 22, 123, 58, 47], ⟨169, false, (243467/500000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 2,8, false⟩, [62, 85, 26, 124, 130, 108, 9], ⟨268, true, (19243/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,3, true⟩, [60, 73, 115, 119, 68, 66], ⟨37, false, (124149/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,8, true⟩, [61, 74, 116, 120, 62, 60], ⟨78, false, (132383/200000)⟩⟩]
def state5 : List Endpoint := [⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨268, true, (19243/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨136, false, (471673/1000000)⟩, ⟨679, true, (6207/62500)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨268, true, (19243/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨136, false, (471673/1000000)⟩, ⟨679, true, (6207/62500)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨345, false, (567751/1000000)⟩, ⟨134, false, (337083/500000)⟩, ⟨13, true, (58237/200000)⟩, ⟨289, true, (122023/1000000)⟩, ⟨269, true, (122023/1000000)⟩, ⟨128, true, (112021/1000000)⟩, ⟨158, true, (309777/1000000)⟩, ⟨156, true, (145309/500000)⟩, ⟨149, true, (162917/500000)⟩, ⟨148, true, (147427/500000)⟩, ⟨145, true, (162917/500000)⟩, ⟨135, true, (432249/1000000)⟩, ⟨349, true, (284363/1000000)⟩, ⟨125, true, (41917/125000)⟩, ⟨49, true, (362467/1000000)⟩, ⟨14, true, (56183/200000)⟩, ⟨89, true, (4369/25000)⟩, ⟨379, true, (13297/100000)⟩, ⟨58, true, (51209/250000)⟩, ⟨369, true, (98363/1000000)⟩, ⟨168, true, (54427/500000)⟩, ⟨57, true, (21037/200000)⟩, ⟨48, true, (7813/62500)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (31657/55000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨18, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 31, 32, 35, 37, 43, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 78, 79, 80, 81, 82, 84, 86, 88, 89, 90, 92, 93, 94, 97, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 124, 126, 127, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [46, 57, 87, 91, 101, 22, 81], ⟨257, true, (997/6250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,1, false⟩, [47, 58, 88, 92, 101, 43], ⟨127, false, (308611/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,8, false⟩, [48, 59, 89, 93, 101, 16, 14], ⟨278, true, (103309/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [49, 60, 90, 94, 100, 23, 77], ⟨357, true, (236911/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [50, 61, 91, 95, 99, 23, 74], ⟨457, true, (182873/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [51, 62, 92, 96, 28, 22], ⟨479, true, (29539/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [52, 63, 93, 97, 98, 22, 67], ⟨567, true, (33851/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [53, 64, 94, 98, 34, 22, 66], ⟨578, true, (163513/1000000)⟩⟩]
def state6 : List Endpoint := [⟨578, true, (163513/1000000)⟩, ⟨567, true, (33851/250000)⟩, ⟨479, true, (29539/200000)⟩, ⟨457, true, (182873/1000000)⟩, ⟨357, true, (236911/1000000)⟩, ⟨278, true, (103309/1000000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨257, true, (997/6250)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [54, 65, 95, 99, 96, 37, 63], ⟨678, true, (96401/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [55, 66, 96, 100, 34, 65], ⟨789, true, (97367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [51, 75, 38, 87, 21, 34, 99], ⟨16, true, (140287/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [50, 74, 79, 6, 109, 108, 22], ⟨37, true, (291901/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [51, 75, 80, 7, 62, 61], ⟨47, false, (621147/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [52, 76, 81, 8, 44, 40, 103], ⟨78, true, (116241/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [53, 77, 82, 9, 98, 36], ⟨127, true, (122757/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [54, 78, 83, 10, 24, 25], ⟨347, false, (137011/250000)⟩⟩]
def state7 : List Endpoint := [⟨347, false, (137011/250000)⟩, ⟨127, true, (122757/1000000)⟩, ⟨78, true, (116241/1000000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨37, true, (291901/1000000)⟩, ⟨16, true, (140287/500000)⟩, ⟨789, true, (97367/1000000)⟩, ⟨678, true, (96401/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [55, 79, 84, 11, 94, 36], ⟨137, true, (8651/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [56, 80, 85, 12, 87, 54], ⟨479, false, (93639/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [57, 81, 86, 13, 36, 33], ⟨178, true, (97693/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 0,7, true⟩, [55, 74, 84, 85, 112, 5, 106], ⟨67, true, (120103/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,7, true⟩, [56, 75, 85, 86, 102, 17, 100], ⟨267, true, (29607/250000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,1, true⟩, [24, 26, 78, 79, 10, 110], ⟨17, true, (106873/1000000)⟩⟩, ⟨.polynomial 42, [33, 74], ⟨18, true, (20057/100000)⟩⟩, ⟨.polynomial 43, [117, 12, 92], ⟨14, true, (233287/500000)⟩⟩]
def state8 : List Endpoint := [⟨14, true, (233287/500000)⟩, ⟨18, true, (20057/100000)⟩, ⟨17, true, (106873/1000000)⟩, ⟨267, true, (29607/250000)⟩, ⟨67, true, (120103/1000000)⟩, ⟨178, true, (97693/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨137, true, (8651/62500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 44, [118, 4, 91], ⟨47, true, (306103/1000000)⟩⟩, ⟨.polynomial 44, [12, 119, 92], ⟨67, false, (435147/1000000)⟩⟩, ⟨.polynomial 45, [56, 4, 89], ⟨15, true, (152529/500000)⟩⟩, ⟨.polynomial 0, [5, 114, 84], ⟨19, true, (292873/1000000)⟩⟩, ⟨.polynomial 46, [111, 7, 95], ⟨247, true, (76107/250000)⟩⟩, ⟨.polynomial 47, [112, 42, 94], ⟨249, true, (308023/1000000)⟩⟩, ⟨.polynomial 48, [29, 15, 93], ⟨125, true, (375277/1000000)⟩⟩, ⟨.polynomial 49, [16, 111, 88], ⟨129, true, (308757/1000000)⟩⟩]
def state9 : List Endpoint := [⟨129, true, (308757/1000000)⟩, ⟨125, true, (375277/1000000)⟩, ⟨249, true, (308023/1000000)⟩, ⟨247, true, (76107/250000)⟩, ⟨19, true, (292873/1000000)⟩, ⟨15, true, (152529/500000)⟩, ⟨67, false, (435147/1000000)⟩, ⟨47, true, (306103/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨129, true, (308757/1000000)⟩, ⟨125, true, (375277/1000000)⟩, ⟨249, true, (308023/1000000)⟩, ⟨247, true, (76107/250000)⟩, ⟨19, true, (292873/1000000)⟩, ⟨15, true, (152529/500000)⟩, ⟨67, false, (435147/1000000)⟩, ⟨47, true, (306103/1000000)⟩, ⟨14, true, (233287/500000)⟩, ⟨18, true, (20057/100000)⟩, ⟨178, true, (97693/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨137, true, (8651/62500)⟩, ⟨347, false, (137011/250000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨37, true, (291901/1000000)⟩, ⟨16, true, (140287/500000)⟩, ⟨789, true, (97367/1000000)⟩, ⟨678, true, (96401/1000000)⟩, ⟨578, true, (163513/1000000)⟩, ⟨567, true, (33851/250000)⟩, ⟨479, true, (29539/200000)⟩, ⟨457, true, (182873/1000000)⟩, ⟨357, true, (236911/1000000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨257, true, (997/6250)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨268, true, (19243/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨136, false, (471673/1000000)⟩, ⟨679, true, (6207/62500)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (337083/500000)⟩, ⟨13, true, (58237/200000)⟩, ⟨349, true, (284363/1000000)⟩, ⟨49, true, (362467/1000000)⟩, ⟨379, true, (13297/100000)⟩, ⟨369, true, (98363/1000000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 53, 55, 58, 60, 64, 65, 66, 67, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 89, 90, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 115, 116, 117, 118, 119, 124, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 50, [23, 12, 66], ⟨135, true, (468327/1000000)⟩⟩, ⟨.polynomial 51, [13, 40, 63], ⟨139, true, (182193/500000)⟩⟩, ⟨.polynomial 1, [24, 73, 68], ⟨145, true, (368873/1000000)⟩⟩, ⟨.polynomial 52, [74, 24, 65], ⟨149, true, (66739/200000)⟩⟩, ⟨.polynomial 53, [74, 73, 22], ⟨478, true, (282401/1000000)⟩⟩, ⟨.polynomial 54, [71, 25, 68], ⟨156, true, (80351/250000)⟩⟩, ⟨.polynomial 55, [72, 25, 16], ⟨158, true, (177103/500000)⟩⟩, ⟨.polynomial 56, [70, 69, 38], ⟨169, true, (4458/15625)⟩⟩]
def state10 : List Endpoint := [⟨169, true, (4458/15625)⟩, ⟨158, true, (177103/500000)⟩, ⟨156, true, (80351/250000)⟩, ⟨478, true, (282401/1000000)⟩, ⟨149, true, (66739/200000)⟩, ⟨145, true, (368873/1000000)⟩, ⟨139, true, (182193/500000)⟩, ⟨135, true, (468327/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 57, [18, 70, 25], ⟨189, true, (14403/50000)⟩⟩, ⟨.polynomial 4, [102, 4, 16, 87, 22], ⟨48, true, (90697/500000)⟩⟩, ⟨.polynomial 58, [96, 5, 13, 88, 23], ⟨248, true, (99581/1000000)⟩⟩, ⟨.polynomial 59, [19, 77, 16, 82, 58], ⟨17, true, (31169/250000)⟩⟩, ⟨.polynomial 5, [96, 78, 13, 83, 59], ⟨127, true, (129211/1000000)⟩⟩, ⟨.polynomial 6, [93, 79, 12, 84, 60], ⟨137, true, (28849/200000)⟩⟩, ⟨.polynomial 60, [29, 76, 101, 0, 56], ⟨379, true, (81973/500000)⟩⟩, ⟨.polynomial 61, [86, 34, 10, 81, 56], ⟨178, true, (106447/1000000)⟩⟩]
def state11 : List Endpoint := [⟨178, true, (106447/1000000)⟩, ⟨379, true, (81973/500000)⟩, ⟨137, true, (28849/200000)⟩, ⟨127, true, (129211/1000000)⟩, ⟨17, true, (31169/250000)⟩, ⟨248, true, (99581/1000000)⟩, ⟨48, true, (90697/500000)⟩, ⟨189, true, (14403/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [54, 80, 103, 89, 27], ⟨59, true, (113089/1000000)⟩⟩, ⟨.polynomial 63, [19, 82, 17, 90, 62], ⟨259, true, (12457/125000)⟩⟩, ⟨.polynomial 64, [55, 82, 3, 91, 29], ⟨359, true, (6957/62500)⟩⟩, ⟨.polynomial 65, [11, 112, 59, 27, 17, 108, 74], ⟨136, true, (3609/20000)⟩⟩, ⟨.polynomial 66, [81, 28, 11, 109, 12, 10, 75], ⟨168, true, (36319/250000)⟩⟩, ⟨.polynomial 67, [1, 108, 13, 36, 61, 9, 69], ⟨67, true, (81397/500000)⟩⟩, ⟨.polynomial 68, [102, 116, 30, 107, 58, 11, 82], ⟨128, true, (133271/1000000)⟩⟩, ⟨.polynomial 69, [15, 108, 63, 0, 21, 51, 53], ⟨289, true, (158377/1000000)⟩⟩]
def state12 : List Endpoint := [⟨289, true, (158377/1000000)⟩, ⟨128, true, (133271/1000000)⟩, ⟨67, true, (81397/500000)⟩, ⟨168, true, (36319/250000)⟩, ⟨136, true, (3609/20000)⟩, ⟨359, true, (6957/62500)⟩, ⟨259, true, (12457/125000)⟩, ⟨59, true, (113089/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 70, [88, 32, 111, 21, 7, 95, 69], ⟨57, true, (7663/50000)⟩⟩, ⟨.polynomial 15, [100, 21, 86, 105, 99, 97, 71], ⟨369, true, (105119/1000000)⟩⟩, ⟨.polynomial 16, [118, 21, 103, 33, 117, 48, 39], ⟨58, true, (150837/500000)⟩⟩, ⟨.polynomial 71, [120, 6, 35, 102, 63, 96, 62], ⟨68, true, (79333/500000)⟩⟩, ⟨.polynomial 72, [36, 89, 24, 0, 32, 97, 83], ⟨168, true, (14723/100000)⟩⟩, ⟨.polynomial 73, [122, 21, 37, 3, 65, 97, 64], ⟨69, true, (54809/250000)⟩⟩, ⟨.polynomial 19, [122, 92, 29, 117, 66, 94, 84], ⟨379, true, (166829/1000000)⟩⟩, ⟨.polynomial 74, [121, 93, 28, 118, 39, 95, 85], ⟨479, true, (78519/500000)⟩⟩]
def state13 : List Endpoint := [⟨479, true, (78519/500000)⟩, ⟨379, true, (166829/1000000)⟩, ⟨69, true, (54809/250000)⟩, ⟨168, true, (14723/100000)⟩, ⟨68, true, (79333/500000)⟩, ⟨58, true, (150837/500000)⟩, ⟨369, true, (105119/1000000)⟩, ⟨57, true, (7663/50000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨479, true, (78519/500000)⟩, ⟨379, true, (166829/1000000)⟩, ⟨69, true, (54809/250000)⟩, ⟨168, true, (14723/100000)⟩, ⟨68, true, (79333/500000)⟩, ⟨58, true, (150837/500000)⟩, ⟨369, true, (105119/1000000)⟩, ⟨57, true, (7663/50000)⟩, ⟨289, true, (158377/1000000)⟩, ⟨67, true, (81397/500000)⟩, ⟨359, true, (6957/62500)⟩, ⟨259, true, (12457/125000)⟩, ⟨59, true, (113089/1000000)⟩, ⟨178, true, (106447/1000000)⟩, ⟨137, true, (28849/200000)⟩, ⟨127, true, (129211/1000000)⟩, ⟨17, true, (31169/250000)⟩, ⟨189, true, (14403/50000)⟩, ⟨169, true, (4458/15625)⟩, ⟨158, true, (177103/500000)⟩, ⟨156, true, (80351/250000)⟩, ⟨145, true, (368873/1000000)⟩, ⟨67, false, (435147/1000000)⟩, ⟨14, true, (233287/500000)⟩, ⟨18, true, (20057/100000)⟩, ⟨479, false, (93639/250000)⟩, ⟨347, false, (137011/250000)⟩, ⟨47, false, (621147/1000000)⟩, ⟨37, true, (291901/1000000)⟩, ⟨16, true, (140287/500000)⟩, ⟨357, true, (236911/1000000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨257, true, (997/6250)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨134, false, (337083/500000)⟩, ⟨13, true, (58237/200000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 16, 18, 19, 20, 23, 24, 25, 26, 29, 38, 40, 41, 43, 45, 46, 47, 48, 55, 56, 57, 58, 59, 61, 64, 65, 66, 67, 68, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 75, [19, 83, 24, 61, 5, 59, 52], ⟨789, true, (120683/1000000)⟩⟩, ⟨.polynomial 76, [90, 18, 24, 72, 41, 65, 40], ⟨89, true, (292209/1000000)⟩⟩, ⟨.polynomial 77, [87, 11, 69], ⟨47, true, (174397/500000)⟩⟩, ⟨.polynomial 23, [88, 5, 68], ⟨49, true, (101309/250000)⟩⟩, ⟨.polynomial 24, [11, 20, 67], ⟨15, true, (46367/125000)⟩⟩, ⟨.polynomial 78, [21, 88, 64], ⟨19, true, (77669/250000)⟩⟩, ⟨.polynomial 25, [38, 21, 69], ⟨125, true, (381731/1000000)⟩⟩, ⟨.polynomial 26, [83, 13, 72], ⟨349, true, (291119/1000000)⟩⟩]
def state14 : List Endpoint := [⟨349, true, (291119/1000000)⟩, ⟨125, true, (381731/1000000)⟩, ⟨19, true, (77669/250000)⟩, ⟨15, true, (46367/125000)⟩, ⟨49, true, (101309/250000)⟩, ⟨47, true, (174397/500000)⟩, ⟨89, true, (292209/1000000)⟩, ⟨789, true, (120683/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [34, 9, 33], ⟨349, false, (755771/1000000)⟩⟩, ⟨.polynomial 27, [39, 23, 72], ⟨135, true, (118539/250000)⟩⟩, ⟨.polynomial 80, [24, 11, 69], ⟨139, true, (202037/500000)⟩⟩, ⟨.polynomial 81, [32, 48, 55], ⟨148, false, (719457/1000000)⟩⟩, ⟨.polynomial 29, [81, 78, 15], ⟨148, true, (33323/100000)⟩⟩, ⟨.polynomial 30, [81, 13, 72], ⟨149, true, (171519/500000)⟩⟩, ⟨.polynomial 82, [27, 73, 13], ⟨189, true, (32013/100000)⟩⟩, ⟨.polynomial 83, [52], ⟨158, true, (99/200)⟩⟩]
def state15 : List Endpoint := [⟨158, true, (99/200)⟩, ⟨189, true, (32013/100000)⟩, ⟨149, true, (171519/500000)⟩, ⟨148, true, (33323/100000)⟩, ⟨148, false, (719457/1000000)⟩, ⟨139, true, (202037/500000)⟩, ⟨135, true, (118539/250000)⟩, ⟨349, false, (755771/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 84, [53], ⟨589, true, (1/5)⟩⟩, ⟨.polynomial 85, [45, 39], ⟨36, true, (20967/125000)⟩⟩, ⟨.polynomial 86, [7, 53], ⟨136, true, (10587/50000)⟩⟩, ⟨.polynomial 36, [14], ⟨13, true, (46367/125000)⟩⟩, ⟨.polynomial 37, [41], ⟨134, false, (631127/1000000)⟩⟩, ⟨.polynomial 38, [11], ⟨345, false, (131461/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [76, 91, 51, 107, 2, 1], ⟨136, false, (53677/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, false⟩, [50, 90, 32, 108, 76, 106], ⟨69, false, (71759/125000)⟩⟩]
def state16 : List Endpoint := [⟨69, false, (71759/125000)⟩, ⟨136, false, (53677/125000)⟩, ⟨345, false, (131461/250000)⟩, ⟨134, false, (631127/1000000)⟩, ⟨13, true, (46367/125000)⟩, ⟨136, true, (10587/50000)⟩, ⟨36, true, (20967/125000)⟩, ⟨589, true, (1/5)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 5,9, false⟩, [51, 91, 33, 109, 36, 94, 85], ⟨569, true, (96007/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [76, 84, 108, 41, 117, 18, 36], ⟨257, true, (6931/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [77, 85, 109, 42, 114, 16, 36], ⟨357, true, (64089/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [78, 86, 110, 43, 9, 8, 33], ⟨367, true, (141433/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [79, 87, 111, 44, 114, 49, 98], ⟨457, true, (48027/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [80, 88, 112, 45, 25, 15], ⟨479, true, (40141/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [81, 89, 113, 46, 114, 50, 5], ⟨567, true, (1143/8000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [82, 90, 114, 47, 36, 15, 14], ⟨578, true, (142559/500000)⟩⟩]
def state17 : List Endpoint := [⟨578, true, (142559/500000)⟩, ⟨567, true, (1143/8000)⟩, ⟨479, true, (40141/250000)⟩, ⟨457, true, (48027/250000)⟩, ⟨367, true, (141433/1000000)⟩, ⟨357, true, (64089/250000)⟩, ⟨257, true, (6931/40000)⟩, ⟨569, true, (96007/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [83, 91, 115, 48, 36, 35, 90], ⟨678, true, (118727/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [84, 92, 116, 49, 35, 51], ⟨679, true, (21653/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [85, 93, 117, 50, 32, 19], ⟨789, true, (26279/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [14, 104, 16, 111, 27, 21], ⟨469, true, (46723/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [27, 0, 42, 112, 16, 59, 30], ⟨16, true, (33981/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [83, 100, 105, 8, 60, 32], ⟨17, true, (135321/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [84, 101, 106, 9, 119, 31], ⟨127, true, (65127/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [85, 102, 107, 10, 17, 18], ⟨347, false, (256071/500000)⟩⟩]
def state18 : List Endpoint := [⟨347, false, (256071/500000)⟩, ⟨127, true, (65127/500000)⟩, ⟨17, true, (135321/1000000)⟩, ⟨16, true, (33981/100000)⟩, ⟨469, true, (46723/500000)⟩, ⟨789, true, (26279/200000)⟩, ⟨679, true, (21653/200000)⟩, ⟨678, true, (118727/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨347, false, (256071/500000)⟩, ⟨127, true, (65127/500000)⟩, ⟨17, true, (135321/1000000)⟩, ⟨16, true, (33981/100000)⟩, ⟨469, true, (46723/500000)⟩, ⟨789, true, (26279/200000)⟩, ⟨679, true, (21653/200000)⟩, ⟨678, true, (118727/1000000)⟩, ⟨578, true, (142559/500000)⟩, ⟨567, true, (1143/8000)⟩, ⟨479, true, (40141/250000)⟩, ⟨457, true, (48027/250000)⟩, ⟨367, true, (141433/1000000)⟩, ⟨357, true, (64089/250000)⟩, ⟨257, true, (6931/40000)⟩, ⟨69, false, (71759/125000)⟩, ⟨136, false, (53677/125000)⟩, ⟨134, false, (631127/1000000)⟩, ⟨13, true, (46367/125000)⟩, ⟨589, true, (1/5)⟩, ⟨158, true, (99/200)⟩, ⟨148, true, (33323/100000)⟩, ⟨148, false, (719457/1000000)⟩, ⟨135, true, (118539/250000)⟩, ⟨47, true, (174397/500000)⟩, ⟨89, true, (292209/1000000)⟩, ⟨379, true, (166829/1000000)⟩, ⟨69, true, (54809/250000)⟩, ⟨369, true, (105119/1000000)⟩, ⟨57, true, (7663/50000)⟩, ⟨289, true, (158377/1000000)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 23, 24, 27, 28, 30, 37, 38, 41, 42, 46, 47, 48, 62, 65, 71, 73, 74, 75, 76, 77, 78, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [45, 62, 65, 11, 73, 23], ⟨137, true, (145187/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [46, 63, 66, 12, 39, 23], ⟨478, false, (131799/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [47, 64, 67, 13, 23, 22], ⟨178, true, (133821/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,9, false⟩, [1, 10, 66, 67, 70, 63, 22], ⟨569, true, (179/1600)⟩⟩, ⟨.polynomial 87, [22, 45], ⟨37, true, (39911/125000)⟩⟩, ⟨.polynomial 43, [86, 8, 71], ⟨14, true, (52581/100000)⟩⟩, ⟨.polynomial 88, [87, 33, 10], ⟨49, true, (202841/500000)⟩⟩, ⟨.polynomial 45, [36, 9, 69], ⟨15, true, (381581/1000000)⟩⟩]
def state19 : List Endpoint := [⟨15, true, (381581/1000000)⟩, ⟨49, true, (202841/500000)⟩, ⟨14, true, (52581/100000)⟩, ⟨37, true, (39911/125000)⟩, ⟨569, true, (179/1600)⟩, ⟨178, true, (133821/1000000)⟩, ⟨478, false, (131799/250000)⟩, ⟨137, true, (145187/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 0, [10, 87, 66], ⟨19, true, (321321/1000000)⟩⟩, ⟨.polynomial 48, [23, 10, 71], ⟨125, true, (396529/1000000)⟩⟩, ⟨.polynomial 49, [11, 85, 68], ⟨129, true, (158127/500000)⟩⟩, ⟨.polynomial 89, [83, 39, 15], ⟨349, true, (58313/200000)⟩⟩, ⟨.polynomial 50, [25, 11, 74], ⟨135, true, (494543/1000000)⟩⟩, ⟨.polynomial 51, [12, 39, 71], ⟨139, true, (50627/125000)⟩⟩, ⟨.polynomial 1, [25, 79, 76], ⟨145, true, (94527/250000)⟩⟩, ⟨.polynomial 52, [80, 25, 73], ⟨149, true, (86641/250000)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (86641/250000)⟩, ⟨145, true, (94527/250000)⟩, ⟨139, true, (50627/125000)⟩, ⟨135, true, (494543/1000000)⟩, ⟨349, true, (58313/200000)⟩, ⟨129, true, (158127/500000)⟩, ⟨125, true, (396529/1000000)⟩, ⟨19, true, (321321/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [80, 79, 23], ⟨478, true, (304727/1000000)⟩⟩, ⟨.polynomial 90, [80, 21, 74], ⟨489, true, (139723/500000)⟩⟩, ⟨.polynomial 54, [80, 27, 77], ⟨156, true, (2631/8000)⟩⟩, ⟨.polynomial 55, [81, 27, 16], ⟨158, true, (511939/1000000)⟩⟩, ⟨.polynomial 56, [79, 78, 26], ⟨169, true, (58853/200000)⟩⟩, ⟨.polynomial 57, [18, 79, 26], ⟨189, true, (44777/125000)⟩⟩, ⟨.polynomial 91, [111, 13, 109, 15, 75], ⟨29, true, (118667/1000000)⟩⟩, ⟨.polynomial 92, [92, 51, 9, 91, 39], ⟨389, true, (110481/1000000)⟩⟩]
def state21 : List Endpoint := [⟨389, true, (110481/1000000)⟩, ⟨29, true, (118667/1000000)⟩, ⟨189, true, (44777/125000)⟩, ⟨169, true, (58853/200000)⟩, ⟨158, true, (511939/1000000)⟩, ⟨156, true, (2631/8000)⟩, ⟨489, true, (139723/500000)⟩, ⟨478, true, (304727/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 4, [109, 7, 48, 95, 24], ⟨48, true, (212813/1000000)⟩⟩, ⟨.polynomial 93, [97, 9, 13, 91, 42], ⟨469, true, (94031/1000000)⟩⟩, ⟨.polynomial 59, [20, 88, 18, 91, 71], ⟨17, true, (36653/250000)⟩⟩, ⟨.polynomial 5, [104, 89, 17, 92, 72], ⟨127, true, (26529/200000)⟩⟩, ⟨.polynomial 6, [101, 90, 15, 93, 73], ⟨137, true, (148481/1000000)⟩⟩, ⟨.polynomial 61, [94, 37, 12, 91, 69], ⟨178, true, (70403/500000)⟩⟩, ⟨.polynomial 94, [7, 88, 109, 19, 80], ⟨279, true, (3733/40000)⟩⟩, ⟨.polynomial 95, [22, 50, 56, 92, 73], ⟨59, true, (132521/1000000)⟩⟩]
def state22 : List Endpoint := [⟨59, true, (132521/1000000)⟩, ⟨279, true, (3733/40000)⟩, ⟨178, true, (70403/500000)⟩, ⟨137, true, (148481/1000000)⟩, ⟨127, true, (26529/200000)⟩, ⟨17, true, (36653/250000)⟩, ⟨469, true, (94031/1000000)⟩, ⟨48, true, (212813/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 96, [59, 90, 111, 11, 82], ⟨679, true, (55093/500000)⟩⟩, ⟨.polynomial 97, [22, 52, 63, 94, 75], ⟨259, true, (56507/500000)⟩⟩, ⟨.polynomial 98, [20, 53, 10, 95, 76], ⟨359, true, (66143/500000)⟩⟩, ⟨.polynomial 66, [92, 29, 13, 116, 14, 10, 87], ⟨168, true, (172563/1000000)⟩⟩, ⟨.polynomial 99, [21, 115, 98, 29, 101, 4, 86], ⟨457, true, (196621/1000000)⟩⟩, ⟨.polynomial 11, [18, 116, 96, 5, 99, 64, 87], ⟨567, true, (146049/1000000)⟩⟩, ⟨.polynomial 100, [62, 107, 21, 56, 13, 9, 55], ⟨78, true, (140281/500000)⟩⟩, ⟨.polynomial 101, [14, 25, 21, 57, 32, 108, 56], ⟨89, true, (360589/1000000)⟩⟩]
def state23 : List Endpoint := [⟨89, true, (360589/1000000)⟩, ⟨78, true, (140281/500000)⟩, ⟨567, true, (146049/1000000)⟩, ⟨457, true, (196621/1000000)⟩, ⟨168, true, (172563/1000000)⟩, ⟨359, true, (66143/500000)⟩, ⟨259, true, (56507/500000)⟩, ⟨679, true, (55093/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨89, true, (360589/1000000)⟩, ⟨78, true, (140281/500000)⟩, ⟨567, true, (146049/1000000)⟩, ⟨457, true, (196621/1000000)⟩, ⟨168, true, (172563/1000000)⟩, ⟨359, true, (66143/500000)⟩, ⟨259, true, (56507/500000)⟩, ⟨679, true, (55093/500000)⟩, ⟨59, true, (132521/1000000)⟩, ⟨279, true, (3733/40000)⟩, ⟨178, true, (70403/500000)⟩, ⟨137, true, (148481/1000000)⟩, ⟨127, true, (26529/200000)⟩, ⟨17, true, (36653/250000)⟩, ⟨469, true, (94031/1000000)⟩, ⟨389, true, (110481/1000000)⟩, ⟨29, true, (118667/1000000)⟩, ⟨189, true, (44777/125000)⟩, ⟨169, true, (58853/200000)⟩, ⟨158, true, (511939/1000000)⟩, ⟨489, true, (139723/500000)⟩, ⟨149, true, (86641/250000)⟩, ⟨145, true, (94527/250000)⟩, ⟨135, true, (494543/1000000)⟩, ⟨19, true, (321321/1000000)⟩, ⟨14, true, (52581/100000)⟩, ⟨37, true, (39911/125000)⟩, ⟨569, true, (179/1600)⟩, ⟨347, false, (256071/500000)⟩, ⟨16, true, (33981/100000)⟩, ⟨578, true, (142559/500000)⟩, ⟨367, true, (141433/1000000)⟩, ⟨357, true, (64089/250000)⟩, ⟨257, true, (6931/40000)⟩, ⟨69, false, (71759/125000)⟩, ⟨134, false, (631127/1000000)⟩, ⟨13, true, (46367/125000)⟩, ⟨589, true, (1/5)⟩, ⟨148, true, (33323/100000)⟩, ⟨148, false, (719457/1000000)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨129, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 22, 24, 25, 27, 31, 34, 35, 36, 40, 43, 48, 52, 53, 54, 55, 57, 58, 59, 61, 62, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 102, [90, 38, 78, 25, 89, 22, 35], ⟨58, true, (178643/500000)⟩⟩, ⟨.polynomial 70, [70, 26, 86, 23, 9, 75, 54], ⟨57, true, (167463/1000000)⟩⟩, ⟨.polynomial 15, [79, 23, 68, 83, 17, 77, 41], ⟨369, true, (113941/1000000)⟩⟩, ⟨.polynomial 103, [4, 73, 3, 74, 88, 22, 63], ⟨789, true, (162483/1000000)⟩⟩, ⟨.polynomial 104, [95, 72, 29, 35, 40, 77, 39], ⟨67, true, (209509/1000000)⟩⟩, ⟨.polynomial 71, [96, 9, 30, 82, 41, 77, 40], ⟨68, true, (50207/250000)⟩⟩, ⟨.polynomial 72, [31, 72, 27, 0, 30, 78, 67], ⟨168, true, (176787/1000000)⟩⟩, ⟨.polynomial 73, [98, 25, 32, 4, 43, 21, 42], ⟨69, true, (66831/250000)⟩⟩]
def state24 : List Endpoint := [⟨69, true, (66831/250000)⟩, ⟨168, true, (176787/1000000)⟩, ⟨68, true, (50207/250000)⟩, ⟨67, true, (209509/1000000)⟩, ⟨789, true, (162483/1000000)⟩, ⟨369, true, (113941/1000000)⟩, ⟨57, true, (167463/1000000)⟩, ⟨58, true, (178643/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 19, [98, 75, 31, 93, 44, 77, 68], ⟨379, true, (181761/1000000)⟩⟩, ⟨.polynomial 74, [97, 76, 31, 94, 34, 78, 69], ⟨479, true, (83343/500000)⟩⟩, ⟨.polynomial 76, [101, 27, 35, 25, 46, 30, 45], ⟨89, true, (49859/125000)⟩⟩, ⟨.polynomial 105, [107, 57, 47], ⟨123, true, (26867/125000)⟩⟩, ⟨.polynomial 106, [107, 58, 37], ⟨124, true, (10937/25000)⟩⟩, ⟨.polynomial 107, [59, 37, 68], ⟨29, false, (503261/1000000)⟩⟩, ⟨.polynomial 108, [79, 39, 49], ⟨34, false, (765307/1000000)⟩⟩, ⟨.polynomial 77, [102, 10, 88], ⟨47, true, (395509/1000000)⟩⟩]
def state25 : List Endpoint := [⟨47, true, (395509/1000000)⟩, ⟨34, false, (765307/1000000)⟩, ⟨29, false, (503261/1000000)⟩, ⟨124, true, (10937/25000)⟩, ⟨123, true, (26867/125000)⟩, ⟨89, true, (49859/125000)⟩, ⟨479, true, (83343/500000)⟩, ⟨379, true, (181761/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 23, [103, 8, 30], ⟨49, true, (90871/200000)⟩⟩, ⟨.polynomial 24, [15, 30, 88], ⟨15, true, (16283/40000)⟩⟩, ⟨.polynomial 78, [31, 103, 85], ⟨19, true, (83153/250000)⟩⟩, ⟨.polynomial 25, [52, 31, 90], ⟨125, true, (9973/25000)⟩⟩, ⟨.polynomial 109, [32, 29, 87], ⟨129, true, (31897/100000)⟩⟩, ⟨.polynomial 110, [56, 69, 59], ⟨138, false, (546897/1000000)⟩⟩, ⟨.polynomial 79, [50, 13, 63], ⟨349, false, (704937/1000000)⟩⟩, ⟨.polynomial 27, [55, 34, 94], ⟨135, true, (497837/1000000)⟩⟩]
def state26 : List Endpoint := [⟨135, true, (497837/1000000)⟩, ⟨349, false, (704937/1000000)⟩, ⟨138, false, (546897/1000000)⟩, ⟨129, true, (31897/100000)⟩, ⟨125, true, (9973/25000)⟩, ⟨19, true, (83153/250000)⟩, ⟨15, true, (16283/40000)⟩, ⟨49, true, (90871/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 80, [35, 15, 91], ⟨139, true, (211621/500000)⟩⟩, ⟨.polynomial 28, [28, 99, 96], ⟨145, true, (382621/1000000)⟩⟩, ⟨.polynomial 81, [0, 73, 78], ⟨148, false, (705709/1000000)⟩⟩, ⟨.polynomial 29, [102, 99, 20], ⟨148, true, (362787/1000000)⟩⟩, ⟨.polynomial 30, [102, 18, 95], ⟨149, true, (176343/500000)⟩⟩, ⟨.polynomial 31, [100, 31, 97], ⟨156, true, (332049/1000000)⟩⟩, ⟨.polynomial 32, [101, 60, 40], ⟨158, true, (129731/250000)⟩⟩, ⟨.polynomial 111, [99, 98, 38], ⟨169, true, (148093/500000)⟩⟩]
def state27 : List Endpoint := [⟨169, true, (148093/500000)⟩, ⟨158, true, (129731/250000)⟩, ⟨156, true, (332049/1000000)⟩, ⟨149, true, (176343/500000)⟩, ⟨148, true, (362787/1000000)⟩, ⟨148, false, (705709/1000000)⟩, ⟨145, true, (382621/1000000)⟩, ⟨139, true, (211621/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨169, true, (148093/500000)⟩, ⟨158, true, (129731/250000)⟩, ⟨156, true, (332049/1000000)⟩, ⟨149, true, (176343/500000)⟩, ⟨148, true, (362787/1000000)⟩, ⟨148, false, (705709/1000000)⟩, ⟨145, true, (382621/1000000)⟩, ⟨139, true, (211621/500000)⟩, ⟨135, true, (497837/1000000)⟩, ⟨349, false, (704937/1000000)⟩, ⟨138, false, (546897/1000000)⟩, ⟨129, true, (31897/100000)⟩, ⟨125, true, (9973/25000)⟩, ⟨19, true, (83153/250000)⟩, ⟨15, true, (16283/40000)⟩, ⟨49, true, (90871/200000)⟩, ⟨47, true, (395509/1000000)⟩, ⟨34, false, (765307/1000000)⟩, ⟨29, false, (503261/1000000)⟩, ⟨124, true, (10937/25000)⟩, ⟨123, true, (26867/125000)⟩, ⟨89, true, (49859/125000)⟩, ⟨379, true, (181761/1000000)⟩, ⟨69, true, (66831/250000)⟩, ⟨168, true, (176787/1000000)⟩, ⟨68, true, (50207/250000)⟩, ⟨789, true, (162483/1000000)⟩, ⟨369, true, (113941/1000000)⟩, ⟨57, true, (167463/1000000)⟩, ⟨58, true, (178643/500000)⟩, ⟨457, true, (196621/1000000)⟩, ⟨359, true, (66143/500000)⟩, ⟨259, true, (56507/500000)⟩, ⟨178, true, (70403/500000)⟩, ⟨17, true, (36653/250000)⟩, ⟨389, true, (110481/1000000)⟩, ⟨29, true, (118667/1000000)⟩, ⟨14, true, (52581/100000)⟩, ⟨37, true, (39911/125000)⟩, ⟨569, true, (179/1600)⟩, ⟨16, true, (33981/100000)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28, 29, 30, 31, 35, 37, 38, 42, 45, 47, 48, 57, 58, 59, 61, 66, 69, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122, 123, 124, 125, 126, 127, 128] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 82, [33, 68, 26], ⟨189, true, (396289/1000000)⟩⟩, ⟨.polynomial 112, [22, 19], ⟨289, true, (25331/125000)⟩⟩, ⟨.polynomial 85, [40, 45], ⟨36, true, (91737/500000)⟩⟩, ⟨.polynomial 86, [10, 51], ⟨136, true, (27723/125000)⟩⟩, ⟨.polynomial 36, [18], ⟨13, true, (16283/40000)⟩⟩, ⟨.polynomial 37, [11], ⟨134, false, (617379/1000000)⟩⟩, ⟨.polynomial 38, [14], ⟨345, false, (502163/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [71, 83, 47, 93, 2, 1], ⟨136, false, (2073/5000)⟩⟩]
def state28 : List Endpoint := [⟨136, false, (2073/5000)⟩, ⟨345, false, (502163/1000000)⟩, ⟨134, false, (617379/1000000)⟩, ⟨13, true, (16283/40000)⟩, ⟨136, true, (27723/125000)⟩, ⟨36, true, (91737/500000)⟩, ⟨289, true, (25331/125000)⟩, ⟨189, true, (396289/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [72, 84, 48, 94, 23, 11], ⟨469, true, (3987/40000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [72, 0, 32, 95, 96, 87, 44], ⟨368, true, (11867/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [71, 78, 94, 44, 102, 22, 42], ⟨257, true, (184589/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [72, 79, 95, 45, 47, 22], ⟨279, true, (93907/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [73, 80, 96, 46, 100, 20, 43], ⟨357, true, (273411/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [74, 81, 97, 47, 10, 9, 40], ⟨367, true, (76001/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [75, 82, 98, 48, 29, 17], ⟨479, true, (86587/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [76, 83, 99, 49, 100, 17, 54], ⟨567, true, (150679/1000000)⟩⟩]
def state29 : List Endpoint := [⟨567, true, (150679/1000000)⟩, ⟨479, true, (86587/500000)⟩, ⟨367, true, (76001/500000)⟩, ⟨357, true, (273411/1000000)⟩, ⟨279, true, (93907/1000000)⟩, ⟨257, true, (184589/1000000)⟩, ⟨368, true, (11867/125000)⟩, ⟨469, true, (3987/40000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [77, 84, 100, 50, 45, 17, 58], ⟨578, true, (37773/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [78, 85, 101, 51, 42, 41, 84], ⟨678, true, (33529/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [79, 86, 102, 52, 41, 18], ⟨679, true, (120917/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [80, 87, 103, 53, 40, 18], ⟨789, true, (273/1600)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [29, 11, 47, 99, 15, 57, 33], ⟨16, true, (374367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [30, 12, 48, 100, 41, 40, 32], ⟨126, true, (264631/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [79, 94, 97, 52, 59, 36], ⟨17, true, (150731/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [80, 95, 98, 53, 42, 35], ⟨127, true, (135141/1000000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (135141/1000000)⟩, ⟨17, true, (150731/1000000)⟩, ⟨126, true, (264631/1000000)⟩, ⟨16, true, (374367/1000000)⟩, ⟨789, true, (273/1600)⟩, ⟨679, true, (120917/1000000)⟩, ⟨678, true, (33529/250000)⟩, ⟨578, true, (37773/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [81, 96, 99, 54, 17, 18], ⟨347, false, (49901/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [82, 97, 100, 55, 105, 33], ⟨137, true, (149013/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [83, 98, 101, 56, 30, 27], ⟨178, true, (142463/1000000)⟩⟩, ⟨.polynomial 87, [22, 80], ⟨37, true, (70079/200000)⟩⟩, ⟨.polynomial 43, [114, 7, 104], ⟨14, true, (560367/1000000)⟩⟩, ⟨.polynomial 88, [115, 52, 20], ⟨49, true, (459999/1000000)⟩⟩, ⟨.polynomial 45, [58, 7, 102], ⟨15, true, (205597/500000)⟩⟩, ⟨.polynomial 0, [8, 115, 99], ⟨19, true, (336731/1000000)⟩⟩]
def state31 : List Endpoint := [⟨19, true, (336731/1000000)⟩, ⟨15, true, (205597/500000)⟩, ⟨49, true, (459999/1000000)⟩, ⟨14, true, (560367/1000000)⟩, ⟨37, true, (70079/200000)⟩, ⟨178, true, (142463/1000000)⟩, ⟨137, true, (149013/1000000)⟩, ⟨347, false, (49901/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨19, true, (336731/1000000)⟩, ⟨15, true, (205597/500000)⟩, ⟨49, true, (459999/1000000)⟩, ⟨14, true, (560367/1000000)⟩, ⟨37, true, (70079/200000)⟩, ⟨178, true, (142463/1000000)⟩, ⟨137, true, (149013/1000000)⟩, ⟨347, false, (49901/100000)⟩, ⟨127, true, (135141/1000000)⟩, ⟨126, true, (264631/1000000)⟩, ⟨16, true, (374367/1000000)⟩, ⟨789, true, (273/1600)⟩, ⟨679, true, (120917/1000000)⟩, ⟨678, true, (33529/250000)⟩, ⟨578, true, (37773/125000)⟩, ⟨567, true, (150679/1000000)⟩, ⟨479, true, (86587/500000)⟩, ⟨367, true, (76001/500000)⟩, ⟨357, true, (273411/1000000)⟩, ⟨279, true, (93907/1000000)⟩, ⟨257, true, (184589/1000000)⟩, ⟨368, true, (11867/125000)⟩, ⟨469, true, (3987/40000)⟩, ⟨136, false, (2073/5000)⟩, ⟨134, false, (617379/1000000)⟩, ⟨13, true, (16283/40000)⟩, ⟨289, true, (25331/125000)⟩, ⟨148, true, (362787/1000000)⟩, ⟨148, false, (705709/1000000)⟩, ⟨145, true, (382621/1000000)⟩, ⟨138, false, (546897/1000000)⟩, ⟨47, true, (395509/1000000)⟩, ⟨34, false, (765307/1000000)⟩, ⟨123, true, (26867/125000)⟩, ⟨89, true, (49859/125000)⟩, ⟨379, true, (181761/1000000)⟩, ⟨69, true, (66831/250000)⟩, ⟨369, true, (113941/1000000)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 30, 36, 37, 38, 42, 48, 49, 52, 53, 54, 55, 59, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 113, [79, 9, 73], ⟨124, true, (450631/1000000)⟩⟩, ⟨.polynomial 48, [21, 9, 70], ⟨125, true, (41273/100000)⟩⟩, ⟨.polynomial 49, [10, 21, 67], ⟨129, true, (5032/15625)⟩⟩, ⟨.polynomial 50, [21, 9, 72], ⟨135, true, (16107/31250)⟩⟩, ⟨.polynomial 51, [10, 39, 69], ⟨139, true, (211887/500000)⟩⟩, ⟨.polynomial 52, [77, 21, 70], ⟨149, true, (179587/500000)⟩⟩, ⟨.polynomial 53, [77, 76, 19], ⟨478, true, (80029/250000)⟩⟩, ⟨.polynomial 90, [77, 29, 71], ⟨489, true, (11427/40000)⟩⟩]
def state32 : List Endpoint := [⟨489, true, (11427/40000)⟩, ⟨478, true, (80029/250000)⟩, ⟨149, true, (179587/500000)⟩, ⟨139, true, (211887/500000)⟩, ⟨135, true, (16107/31250)⟩, ⟨129, true, (5032/15625)⟩, ⟨125, true, (41273/100000)⟩, ⟨124, true, (450631/1000000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 54, [77, 23, 74], ⟨156, true, (336679/1000000)⟩⟩, ⟨.polynomial 55, [78, 23, 14], ⟨158, true, (537647/1000000)⟩⟩, ⟨.polynomial 56, [76, 75, 22], ⟨169, true, (306917/1000000)⟩⟩, ⟨.polynomial 57, [16, 76, 22], ⟨189, true, (50761/125000)⟩⟩, ⟨.polynomial 91, [101, 12, 99, 14, 73], ⟨29, true, (16083/125000)⟩⟩, ⟨.polynomial 114, [38, 88, 96, 90, 45], ⟨138, true, (50521/500000)⟩⟩, ⟨.polynomial 115, [47, 89, 94, 91, 44], ⟨234, true, (54361/500000)⟩⟩, ⟨.polynomial 116, [93, 1, 90, 11, 39], ⟨358, true, (19571/200000)⟩⟩]
def state33 : List Endpoint := [⟨358, true, (19571/200000)⟩, ⟨234, true, (54361/500000)⟩, ⟨138, true, (50521/500000)⟩, ⟨29, true, (16083/125000)⟩, ⟨189, true, (50761/125000)⟩, ⟨169, true, (306917/1000000)⟩, ⟨158, true, (537647/1000000)⟩, ⟨156, true, (336679/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 92, [2, 53, 11, 37, 39], ⟨389, true, (24961/200000)⟩⟩, ⟨.polynomial 4, [102, 10, 48, 92, 24], ⟨48, true, (234867/1000000)⟩⟩, ⟨.polynomial 117, [100, 12, 20, 91, 79], ⟨469, true, (50587/500000)⟩⟩, ⟨.polynomial 59, [22, 88, 20, 91, 73], ⟨17, true, (7849/50000)⟩⟩, ⟨.polynomial 5, [19, 89, 18, 92, 74], ⟨127, true, (69749/500000)⟩⟩, ⟨.polynomial 6, [98, 90, 17, 93, 75], ⟨137, true, (30371/200000)⟩⟩, ⟨.polynomial 8, [53, 87, 103, 94, 72], ⟨479, true, (183629/1000000)⟩⟩, ⟨.polynomial 61, [95, 37, 16, 92, 72], ⟨178, true, (148553/1000000)⟩⟩]
def state34 : List Endpoint := [⟨178, true, (148553/1000000)⟩, ⟨479, true, (183629/1000000)⟩, ⟨137, true, (30371/200000)⟩, ⟨127, true, (69749/500000)⟩, ⟨17, true, (7849/50000)⟩, ⟨469, true, (50587/500000)⟩, ⟨48, true, (234867/1000000)⟩, ⟨389, true, (24961/200000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 95, [24, 63, 58, 92, 75], ⟨59, true, (37841/250000)⟩⟩, ⟨.polynomial 96, [61, 90, 106, 14, 83], ⟨679, true, (6161/50000)⟩⟩, ⟨.polynomial 97, [23, 65, 52, 94, 77], ⟨259, true, (6033/50000)⟩⟩, ⟨.polynomial 98, [22, 66, 10, 95, 78], ⟨359, true, (69827/500000)⟩⟩, ⟨.polynomial 66, [92, 31, 16, 110, 17, 10, 88], ⟨168, true, (192969/1000000)⟩⟩, ⟨.polynomial 99, [58, 110, 98, 31, 101, 4, 87], ⟨457, true, (26661/125000)⟩⟩, ⟨.polynomial 11, [21, 111, 96, 5, 99, 66, 88], ⟨567, true, (81043/500000)⟩⟩, ⟨.polynomial 100, [62, 17, 24, 56, 13, 9, 55], ⟨78, true, (333571/1000000)⟩⟩]
def state35 : List Endpoint := [⟨78, true, (333571/1000000)⟩, ⟨567, true, (81043/500000)⟩, ⟨457, true, (26661/125000)⟩, ⟨168, true, (192969/1000000)⟩, ⟨359, true, (69827/500000)⟩, ⟨259, true, (6033/50000)⟩, ⟨679, true, (6161/50000)⟩, ⟨59, true, (37841/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 101, [14, 27, 24, 57, 34, 18, 56], ⟨89, true, (212431/500000)⟩⟩, ⟨.polynomial 102, [117, 60, 17, 36, 116, 62, 57], ⟨58, true, (395853/1000000)⟩⟩, ⟨.polynomial 70, [101, 37, 115, 63, 9, 106, 87], ⟨57, true, (8841/50000)⟩⟩, ⟨.polynomial 15, [56, 29, 99, 112, 18, 108, 63], ⟨369, true, (15087/125000)⟩⟩, ⟨.polynomial 103, [4, 104, 3, 105, 117, 26, 95], ⟨789, true, (22829/125000)⟩⟩, ⟨.polynomial 104, [122, 103, 40, 54, 62, 108, 61], ⟨67, true, (29641/125000)⟩⟩, ⟨.polynomial 71, [123, 9, 41, 59, 63, 108, 62], ⟨68, true, (22601/100000)⟩⟩, ⟨.polynomial 72, [42, 103, 33, 0, 39, 109, 99], ⟨168, true, (196117/1000000)⟩⟩]
def state36 : List Endpoint := [⟨168, true, (196117/1000000)⟩, ⟨68, true, (22601/100000)⟩, ⟨67, true, (29641/125000)⟩, ⟨789, true, (22829/125000)⟩, ⟨369, true, (15087/125000)⟩, ⟨57, true, (8841/50000)⟩, ⟨58, true, (395853/1000000)⟩, ⟨89, true, (212431/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨168, true, (196117/1000000)⟩, ⟨68, true, (22601/100000)⟩, ⟨67, true, (29641/125000)⟩, ⟨789, true, (22829/125000)⟩, ⟨369, true, (15087/125000)⟩, ⟨57, true, (8841/50000)⟩, ⟨58, true, (395853/1000000)⟩, ⟨567, true, (81043/500000)⟩, ⟨457, true, (26661/125000)⟩, ⟨359, true, (69827/500000)⟩, ⟨259, true, (6033/50000)⟩, ⟨679, true, (6161/50000)⟩, ⟨178, true, (148553/1000000)⟩, ⟨479, true, (183629/1000000)⟩, ⟨137, true, (30371/200000)⟩, ⟨127, true, (69749/500000)⟩, ⟨17, true, (7849/50000)⟩, ⟨469, true, (50587/500000)⟩, ⟨389, true, (24961/200000)⟩, ⟨234, true, (54361/500000)⟩, ⟨29, true, (16083/125000)⟩, ⟨189, true, (50761/125000)⟩, ⟨169, true, (306917/1000000)⟩, ⟨489, true, (11427/40000)⟩, ⟨135, true, (16107/31250)⟩, ⟨124, true, (450631/1000000)⟩, ⟨14, true, (560367/1000000)⟩, ⟨37, true, (70079/200000)⟩, ⟨347, false, (49901/100000)⟩, ⟨16, true, (374367/1000000)⟩, ⟨578, true, (37773/125000)⟩, ⟨357, true, (273411/1000000)⟩, ⟨257, true, (184589/1000000)⟩, ⟨134, false, (617379/1000000)⟩, ⟨13, true, (16283/40000)⟩, ⟨148, true, (362787/1000000)⟩, ⟨123, true, (26867/125000)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨348, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 13, 14, 16, 17, 18, 19, 20, 21, 23, 25, 27, 28, 29, 32, 36, 39, 43, 44, 47, 50, 54, 58, 60, 64, 65, 67, 73, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 73, [84, 22, 26, 4, 34, 17, 33], ⟨69, true, (75287/250000)⟩⟩, ⟨.polynomial 118, [89, 65, 26, 81, 87, 14, 61], ⟨279, true, (4909/50000)⟩⟩, ⟨.polynomial 19, [85, 66, 26, 82, 36, 68, 60], ⟨379, true, (37959/200000)⟩⟩, ⟨.polynomial 76, [87, 24, 29, 21, 37, 26, 36], ⟨89, true, (116721/250000)⟩⟩, ⟨.polynomial 119, [23, 25, 29, 22, 40, 27, 37], ⟨289, true, (52413/200000)⟩⟩, ⟨.polynomial 105, [94, 50, 39], ⟨123, true, (10043/40000)⟩⟩, ⟨.polynomial 106, [94, 51, 32], ⟨124, true, (472037/1000000)⟩⟩, ⟨.polynomial 77, [88, 9, 77], ⟨47, true, (52891/125000)⟩⟩]
def state37 : List Endpoint := [⟨47, true, (52891/125000)⟩, ⟨124, true, (472037/1000000)⟩, ⟨123, true, (10043/40000)⟩, ⟨289, true, (52413/200000)⟩, ⟨89, true, (116721/250000)⟩, ⟨379, true, (37959/200000)⟩, ⟨279, true, (4909/50000)⟩, ⟨69, true, (75287/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 23, [89, 7, 25], ⟨49, true, (247661/500000)⟩⟩, ⟨.polynomial 24, [14, 25, 77], ⟨15, true, (1067/2500)⟩⟩, ⟨.polynomial 78, [26, 90, 74], ⟨19, true, (17149/50000)⟩⟩, ⟨.polynomial 25, [43, 26, 79], ⟨125, true, (417087/1000000)⟩⟩, ⟨.polynomial 109, [27, 10, 76], ⟨129, true, (165339/500000)⟩⟩, ⟨.polynomial 110, [46, 60, 48], ⟨138, false, (62949/125000)⟩⟩, ⟨.polynomial 79, [42, 11, 54], ⟨349, false, (683771/1000000)⟩⟩, ⟨.polynomial 27, [46, 29, 83], ⟨135, true, (259133/500000)⟩⟩]
def state38 : List Endpoint := [⟨135, true, (259133/500000)⟩, ⟨349, false, (683771/1000000)⟩, ⟨138, false, (62949/125000)⟩, ⟨129, true, (165339/500000)⟩, ⟨125, true, (417087/1000000)⟩, ⟨19, true, (17149/50000)⟩, ⟨15, true, (1067/2500)⟩, ⟨49, true, (247661/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 80, [30, 13, 80], ⟨139, true, (8693/20000)⟩⟩, ⟨.polynomial 28, [25, 88, 85], ⟨145, true, (49911/125000)⟩⟩, ⟨.polynomial 81, [0, 64, 69], ⟨148, false, (344521/500000)⟩⟩, ⟨.polynomial 29, [91, 88, 19], ⟨148, true, (382117/1000000)⟩⟩, ⟨.polynomial 30, [91, 33, 84], ⟨149, true, (369629/1000000)⟩⟩, ⟨.polynomial 31, [89, 28, 86], ⟨156, true, (174043/500000)⟩⟩, ⟨.polynomial 32, [90, 52, 34], ⟨158, true, (543737/1000000)⟩⟩, ⟨.polynomial 111, [88, 87, 34], ⟨169, true, (15461/50000)⟩⟩]
def state39 : List Endpoint := [⟨169, true, (15461/50000)⟩, ⟨158, true, (543737/1000000)⟩, ⟨156, true, (174043/500000)⟩, ⟨149, true, (369629/1000000)⟩, ⟨148, true, (382117/1000000)⟩, ⟨148, false, (344521/500000)⟩, ⟨145, true, (49911/125000)⟩, ⟨139, true, (8693/20000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 82, [36, 88, 27], ⟨189, true, (84837/200000)⟩⟩, ⟨.polynomial 85, [52, 64], ⟨36, true, (201349/1000000)⟩⟩, ⟨.polynomial 86, [9, 70], ⟨136, true, (113881/500000)⟩⟩, ⟨.polynomial 36, [17], ⟨13, true, (1067/2500)⟩⟩, ⟨.polynomial 37, [10], ⟨134, false, (75089/125000)⟩⟩, ⟨.polynomial 38, [13], ⟨345, false, (240867/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [90, 102, 59, 111, 2, 1], ⟨136, false, (199807/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [91, 103, 60, 112, 22, 10], ⟨469, true, (26707/250000)⟩⟩]
def state40 : List Endpoint := [⟨469, true, (26707/250000)⟩, ⟨136, false, (199807/500000)⟩, ⟨345, false, (240867/500000)⟩, ⟨134, false, (75089/125000)⟩, ⟨13, true, (1067/2500)⟩, ⟨136, true, (113881/500000)⟩, ⟨36, true, (201349/1000000)⟩, ⟨189, true, (84837/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [91, 0, 31, 113, 114, 106, 50], ⟨368, true, (24131/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [90, 97, 113, 49, 120, 21, 43], ⟨257, true, (48213/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,9, false⟩, [91, 98, 114, 50, 54, 21], ⟨279, true, (19713/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [92, 99, 115, 51, 118, 19, 44], ⟨357, true, (141/500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [93, 100, 116, 52, 10, 9, 40], ⟨367, true, (10061/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [94, 101, 117, 53, 28, 16], ⟨479, true, (116/625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [95, 102, 118, 54, 44, 15, 76], ⟨578, true, (39473/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [96, 103, 119, 55, 40, 39, 102], ⟨678, true, (143667/1000000)⟩⟩]
def state41 : List Endpoint := [⟨678, true, (143667/1000000)⟩, ⟨578, true, (39473/125000)⟩, ⟨479, true, (116/625)⟩, ⟨367, true, (10061/62500)⟩, ⟨357, true, (141/500)⟩, ⟨279, true, (19713/200000)⟩, ⟨257, true, (48213/250000)⟩, ⟨368, true, (24131/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨678, true, (143667/1000000)⟩, ⟨578, true, (39473/125000)⟩, ⟨479, true, (116/625)⟩, ⟨367, true, (10061/62500)⟩, ⟨357, true, (141/500)⟩, ⟨279, true, (19713/200000)⟩, ⟨257, true, (48213/250000)⟩, ⟨368, true, (24131/250000)⟩, ⟨469, true, (26707/250000)⟩, ⟨136, false, (199807/500000)⟩, ⟨345, false, (240867/500000)⟩, ⟨134, false, (75089/125000)⟩, ⟨13, true, (1067/2500)⟩, ⟨189, true, (84837/200000)⟩, ⟨169, true, (15461/50000)⟩, ⟨158, true, (543737/1000000)⟩, ⟨156, true, (174043/500000)⟩, ⟨148, true, (382117/1000000)⟩, ⟨148, false, (344521/500000)⟩, ⟨145, true, (49911/125000)⟩, ⟨135, true, (259133/500000)⟩, ⟨349, false, (683771/1000000)⟩, ⟨138, false, (62949/125000)⟩, ⟨129, true, (165339/500000)⟩, ⟨125, true, (417087/1000000)⟩, ⟨19, true, (17149/50000)⟩, ⟨15, true, (1067/2500)⟩, ⟨47, true, (52891/125000)⟩, ⟨124, true, (472037/1000000)⟩, ⟨123, true, (10043/40000)⟩, ⟨289, true, (52413/200000)⟩, ⟨89, true, (116721/250000)⟩, ⟨379, true, (37959/200000)⟩, ⟨69, true, (75287/250000)⟩, ⟨369, true, (15087/125000)⟩, ⟨57, true, (8841/50000)⟩, ⟨457, true, (26661/125000)⟩, ⟨17, true, (7849/50000)⟩, ⟨389, true, (24961/200000)⟩, ⟨14, true, (560367/1000000)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 39, 44, 45, 48, 56, 58, 66, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [59, 66, 82, 37, 33, 14], ⟨679, true, (32743/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [60, 67, 83, 38, 32, 14], ⟨789, true, (47801/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [23, 10, 36, 79, 14, 41, 27], ⟨16, true, (394447/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [24, 11, 37, 80, 32, 31, 26], ⟨126, true, (37613/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [59, 74, 77, 40, 43, 30], ⟨17, true, (79751/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [60, 75, 78, 41, 33, 29], ⟨127, true, (7183/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [61, 76, 79, 42, 16, 17], ⟨347, false, (121107/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [62, 77, 80, 43, 85, 27], ⟨137, true, (76157/500000)⟩⟩]
def state42 : List Endpoint := [⟨137, true, (76157/500000)⟩, ⟨347, false, (121107/250000)⟩, ⟨127, true, (7183/50000)⟩, ⟨17, true, (79751/500000)⟩, ⟨126, true, (37613/125000)⟩, ⟨16, true, (394447/1000000)⟩, ⟨789, true, (47801/250000)⟩, ⟨679, true, (32743/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [63, 78, 81, 44, 25, 23], ⟨178, true, (29919/200000)⟩⟩, ⟨.polynomial 87, [21, 60], ⟨37, true, (183687/500000)⟩⟩, ⟨.polynomial 43, [93, 7, 84], ⟨14, true, (580447/1000000)⟩⟩, ⟨.polynomial 88, [94, 44, 19], ⟨49, true, (31311/62500)⟩⟩, ⟨.polynomial 45, [47, 7, 82], ⟨15, true, (214661/500000)⟩⟩, ⟨.polynomial 0, [8, 95, 79], ⟨19, true, (172751/500000)⟩⟩, ⟨.polynomial 113, [94, 10, 88], ⟨124, true, (60863/125000)⟩⟩, ⟨.polynomial 48, [21, 9, 85], ⟨125, true, (53689/125000)⟩⟩]
def state43 : List Endpoint := [⟨125, true, (53689/125000)⟩, ⟨124, true, (60863/125000)⟩, ⟨19, true, (172751/500000)⟩, ⟨15, true, (214661/500000)⟩, ⟨49, true, (31311/62500)⟩, ⟨14, true, (580447/1000000)⟩, ⟨37, true, (183687/500000)⟩, ⟨178, true, (29919/200000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 49, [10, 21, 82], ⟨129, true, (13409/40000)⟩⟩, ⟨.polynomial 50, [21, 9, 87], ⟨135, true, (263657/500000)⟩⟩, ⟨.polynomial 51, [10, 50, 84], ⟨139, true, (435109/1000000)⟩⟩, ⟨.polynomial 52, [92, 21, 85], ⟨149, true, (929/2500)⟩⟩, ⟨.polynomial 53, [92, 91, 20], ⟨478, true, (329667/1000000)⟩⟩, ⟨.polynomial 90, [92, 29, 86], ⟨489, true, (73207/250000)⟩⟩, ⟨.polynomial 55, [92, 23, 13], ⟨158, true, (558379/1000000)⟩⟩, ⟨.polynomial 56, [90, 89, 22], ⟨169, true, (79243/250000)⟩⟩]
def state44 : List Endpoint := [⟨169, true, (79243/250000)⟩, ⟨158, true, (558379/1000000)⟩, ⟨489, true, (73207/250000)⟩, ⟨478, true, (329667/1000000)⟩, ⟨149, true, (929/2500)⟩, ⟨139, true, (435109/1000000)⟩, ⟨135, true, (263657/500000)⟩, ⟨129, true, (13409/40000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 57, [15, 90, 22], ⟨189, true, (433799/1000000)⟩⟩, ⟨.polynomial 120, [37, 63, 109, 6, 89], ⟨138, true, (55837/500000)⟩⟩, ⟨.polynomial 115, [55, 102, 107, 104, 48], ⟨234, true, (24949/200000)⟩⟩, ⟨.polynomial 116, [106, 1, 103, 9, 38], ⟨358, true, (26149/250000)⟩⟩, ⟨.polynomial 92, [2, 62, 9, 35, 37], ⟨389, true, (69413/500000)⟩⟩, ⟨.polynomial 4, [115, 8, 56, 105, 22], ⟨48, true, (252193/1000000)⟩⟩, ⟨.polynomial 117, [113, 10, 18, 104, 92], ⟨469, true, (10777/100000)⟩⟩, ⟨.polynomial 59, [20, 101, 18, 104, 86], ⟨17, true, (81577/500000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (81577/500000)⟩, ⟨469, true, (10777/100000)⟩, ⟨48, true, (252193/1000000)⟩, ⟨389, true, (69413/500000)⟩, ⟨358, true, (26149/250000)⟩, ⟨234, true, (24949/200000)⟩, ⟨138, true, (55837/500000)⟩, ⟨189, true, (433799/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨17, true, (81577/500000)⟩, ⟨469, true, (10777/100000)⟩, ⟨48, true, (252193/1000000)⟩, ⟨389, true, (69413/500000)⟩, ⟨358, true, (26149/250000)⟩, ⟨234, true, (24949/200000)⟩, ⟨138, true, (55837/500000)⟩, ⟨189, true, (433799/1000000)⟩, ⟨169, true, (79243/250000)⟩, ⟨158, true, (558379/1000000)⟩, ⟨489, true, (73207/250000)⟩, ⟨478, true, (329667/1000000)⟩, ⟨149, true, (929/2500)⟩, ⟨139, true, (435109/1000000)⟩, ⟨135, true, (263657/500000)⟩, ⟨129, true, (13409/40000)⟩, ⟨125, true, (53689/125000)⟩, ⟨124, true, (60863/125000)⟩, ⟨19, true, (172751/500000)⟩, ⟨49, true, (31311/62500)⟩, ⟨14, true, (580447/1000000)⟩, ⟨37, true, (183687/500000)⟩, ⟨347, false, (121107/250000)⟩, ⟨16, true, (394447/1000000)⟩, ⟨578, true, (39473/125000)⟩, ⟨367, true, (10061/62500)⟩, ⟨357, true, (141/500)⟩, ⟨257, true, (48213/250000)⟩, ⟨368, true, (24131/250000)⟩, ⟨134, false, (75089/125000)⟩, ⟨13, true, (1067/2500)⟩, ⟨156, true, (174043/500000)⟩, ⟨148, true, (382117/1000000)⟩, ⟨148, false, (344521/500000)⟩, ⟨145, true, (49911/125000)⟩, ⟨47, true, (52891/125000)⟩, ⟨123, true, (10043/40000)⟩, ⟨289, true, (52413/200000)⟩, ⟨89, true, (116721/250000)⟩, ⟨69, true, (75287/250000)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 25, 29, 33, 35, 36, 38, 39, 43, 44, 48, 49, 50, 51, 59, 61, 62, 63, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 5, [17, 70, 16, 73, 55], ⟨127, true, (14807/100000)⟩⟩, ⟨.polynomial 6, [79, 71, 15, 74, 56], ⟨137, true, (9611/62500)⟩⟩, ⟨.polynomial 60, [23, 68, 84, 0, 53], ⟨379, true, (195899/1000000)⟩⟩, ⟨.polynomial 8, [38, 69, 85, 76, 54], ⟨479, true, (194011/1000000)⟩⟩, ⟨.polynomial 61, [77, 28, 15, 74, 54], ⟨178, true, (963/6250)⟩⟩, ⟨.polynomial 95, [23, 46, 43, 74, 57], ⟨59, true, (163073/1000000)⟩⟩, ⟨.polynomial 96, [45, 72, 88, 14, 65], ⟨679, true, (26527/200000)⟩⟩, ⟨.polynomial 97, [22, 48, 44, 76, 59], ⟨259, true, (16561/125000)⟩⟩]
def state46 : List Endpoint := [⟨259, true, (16561/125000)⟩, ⟨679, true, (26527/200000)⟩, ⟨59, true, (163073/1000000)⟩, ⟨178, true, (963/6250)⟩, ⟨479, true, (194011/1000000)⟩, ⟨379, true, (195899/1000000)⟩, ⟨137, true, (9611/62500)⟩, ⟨127, true, (14807/100000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 98, [21, 49, 11, 77, 60], ⟨359, true, (144829/1000000)⟩⟩, ⟨.polynomial 66, [74, 29, 16, 92, 17, 11, 70], ⟨168, true, (207621/1000000)⟩⟩, ⟨.polynomial 99, [44, 92, 80, 29, 83, 4, 69], ⟨457, true, (22817/100000)⟩⟩, ⟨.polynomial 11, [42, 93, 78, 5, 81, 50, 70], ⟨567, true, (5447/31250)⟩⟩, ⟨.polynomial 100, [47, 18, 23, 42, 14, 10, 41], ⟨78, true, (94361/250000)⟩⟩, ⟨.polynomial 101, [15, 26, 23, 43, 32, 19, 42], ⟨89, true, (483853/1000000)⟩⟩, ⟨.polynomial 102, [99, 46, 18, 34, 98, 48, 43], ⟨58, true, (432859/1000000)⟩⟩, ⟨.polynomial 70, [83, 35, 97, 49, 9, 88, 69], ⟨57, true, (184649/1000000)⟩⟩]
def state47 : List Endpoint := [⟨57, true, (184649/1000000)⟩, ⟨58, true, (432859/1000000)⟩, ⟨89, true, (483853/1000000)⟩, ⟨78, true, (94361/250000)⟩, ⟨567, true, (5447/31250)⟩, ⟨457, true, (22817/100000)⟩, ⟨168, true, (207621/1000000)⟩, ⟨359, true, (144829/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 15, [44, 28, 81, 94, 19, 90, 49], ⟨369, true, (32019/250000)⟩⟩, ⟨.polynomial 103, [4, 86, 3, 87, 99, 26, 77], ⟨789, true, (12503/62500)⟩⟩, ⟨.polynomial 104, [104, 85, 38, 43, 48, 90, 47], ⟨67, true, (260513/1000000)⟩⟩, ⟨.polynomial 71, [105, 9, 39, 47, 49, 90, 48], ⟨68, true, (24617/100000)⟩⟩, ⟨.polynomial 72, [40, 85, 32, 0, 38, 91, 81], ⟨168, true, (42317/200000)⟩⟩, ⟨.polynomial 73, [107, 29, 41, 4, 51, 22, 50], ⟨69, true, (332883/1000000)⟩⟩, ⟨.polynomial 121, [51, 67, 108, 17, 52, 33, 42], ⟨378, false, (5874/15625)⟩⟩, ⟨.polynomial 118, [113, 89, 40, 105, 111, 19, 85], ⟨279, true, (51971/500000)⟩⟩]
def state48 : List Endpoint := [⟨279, true, (51971/500000)⟩, ⟨378, false, (5874/15625)⟩, ⟨69, true, (332883/1000000)⟩, ⟨168, true, (42317/200000)⟩, ⟨68, true, (24617/100000)⟩, ⟨67, true, (260513/1000000)⟩, ⟨789, true, (12503/62500)⟩, ⟨369, true, (32019/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 76, [110, 31, 44, 27, 54, 34, 53], ⟨89, true, (523609/1000000)⟩⟩, ⟨.polynomial 119, [30, 32, 42, 28, 61, 35, 54], ⟨289, true, (324999/1000000)⟩⟩, ⟨.polynomial 105, [117, 74, 56], ⟨123, true, (677/2500)⟩⟩, ⟨.polynomial 106, [117, 75, 47], ⟨124, true, (492117/1000000)⟩⟩, ⟨.polynomial 77, [111, 9, 100], ⟨47, true, (446513/1000000)⟩⟩, ⟨.polynomial 23, [112, 7, 30], ⟨49, true, (533653/1000000)⟩⟩, ⟨.polynomial 24, [14, 30, 100], ⟨15, true, (440803/1000000)⟩⟩, ⟨.polynomial 78, [31, 113, 97], ⟨19, true, (174577/500000)⟩⟩]
def state49 : List Endpoint := [⟨19, true, (174577/500000)⟩, ⟨15, true, (440803/1000000)⟩, ⟨49, true, (533653/1000000)⟩, ⟨47, true, (446513/1000000)⟩, ⟨124, true, (492117/1000000)⟩, ⟨123, true, (677/2500)⟩, ⟨289, true, (324999/1000000)⟩, ⟨89, true, (523609/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨19, true, (174577/500000)⟩, ⟨15, true, (440803/1000000)⟩, ⟨49, true, (533653/1000000)⟩, ⟨47, true, (446513/1000000)⟩, ⟨124, true, (492117/1000000)⟩, ⟨123, true, (677/2500)⟩, ⟨289, true, (324999/1000000)⟩, ⟨89, true, (523609/1000000)⟩, ⟨279, true, (51971/500000)⟩, ⟨378, false, (5874/15625)⟩, ⟨69, true, (332883/1000000)⟩, ⟨168, true, (42317/200000)⟩, ⟨68, true, (24617/100000)⟩, ⟨789, true, (12503/62500)⟩, ⟨369, true, (32019/250000)⟩, ⟨57, true, (184649/1000000)⟩, ⟨58, true, (432859/1000000)⟩, ⟨567, true, (5447/31250)⟩, ⟨457, true, (22817/100000)⟩, ⟨359, true, (144829/1000000)⟩, ⟨259, true, (16561/125000)⟩, ⟨679, true, (26527/200000)⟩, ⟨178, true, (963/6250)⟩, ⟨479, true, (194011/1000000)⟩, ⟨379, true, (195899/1000000)⟩, ⟨137, true, (9611/62500)⟩, ⟨127, true, (14807/100000)⟩, ⟨17, true, (81577/500000)⟩, ⟨469, true, (10777/100000)⟩, ⟨389, true, (69413/500000)⟩, ⟨14, true, (580447/1000000)⟩, ⟨37, true, (183687/500000)⟩, ⟨347, false, (121107/250000)⟩, ⟨16, true, (394447/1000000)⟩, ⟨578, true, (39473/125000)⟩, ⟨357, true, (141/500)⟩, ⟨257, true, (48213/250000)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨169, false, (243467/500000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 52, 53, 54, 55, 56, 58, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 25, [36, 26, 67], ⟨125, true, (216961/500000)⟩⟩, ⟨.polynomial 109, [27, 9, 64], ⟨129, true, (86253/250000)⟩⟩, ⟨.polynomial 79, [34, 26, 42], ⟨349, false, (132617/200000)⟩⟩, ⟨.polynomial 27, [38, 28, 70], ⟨135, true, (66097/125000)⟩⟩, ⟨.polynomial 80, [29, 28, 67], ⟨139, true, (17707/40000)⟩⟩, ⟨.polynomial 28, [23, 75, 72], ⟨145, true, (41417/100000)⟩⟩, ⟨.polynomial 81, [0, 52, 56], ⟨148, false, (8427/12500)⟩⟩, ⟨.polynomial 29, [78, 75, 18], ⟨148, true, (79517/200000)⟩⟩]
def state50 : List Endpoint := [⟨148, true, (79517/200000)⟩, ⟨148, false, (8427/12500)⟩, ⟨145, true, (41417/100000)⟩, ⟨139, true, (17707/40000)⟩, ⟨135, true, (66097/125000)⟩, ⟨349, false, (132617/200000)⟩, ⟨129, true, (86253/250000)⟩, ⟨125, true, (216961/500000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 30, [78, 31, 71], ⟨149, true, (380011/1000000)⟩⟩, ⟨.polynomial 122, [77, 37, 71], ⟨489, true, (29377/100000)⟩⟩, ⟨.polynomial 31, [77, 27, 74], ⟨156, true, (22519/62500)⟩⟩, ⟨.polynomial 32, [78, 45, 33], ⟨158, true, (35179/62500)⟩⟩, ⟨.polynomial 111, [76, 75, 33], ⟨169, true, (63727/200000)⟩⟩, ⟨.polynomial 82, [35, 76, 26], ⟨189, true, (55891/125000)⟩⟩, ⟨.polynomial 85, [45, 53], ⟨36, true, (105553/500000)⟩⟩, ⟨.polynomial 86, [10, 59], ⟨136, true, (231967/1000000)⟩⟩]
def state51 : List Endpoint := [⟨136, true, (231967/1000000)⟩, ⟨36, true, (105553/500000)⟩, ⟨189, true, (55891/125000)⟩, ⟨169, true, (63727/200000)⟩, ⟨158, true, (35179/62500)⟩, ⟨156, true, (22519/62500)⟩, ⟨489, true, (29377/100000)⟩, ⟨149, true, (380011/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 36, [17], ⟨13, true, (440803/1000000)⟩⟩, ⟨.polynomial 37, [11], ⟨134, false, (58583/100000)⟩⟩, ⟨.polynomial 38, [14], ⟨345, false, (58903/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [78, 90, 52, 99, 2, 1], ⟨136, false, (386679/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [79, 91, 53, 100, 22, 11], ⟨469, true, (28211/250000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [79, 0, 31, 101, 102, 94, 50], ⟨368, true, (98077/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [78, 85, 101, 49, 108, 21, 42], ⟨257, true, (12701/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [79, 86, 102, 50, 105, 19, 42], ⟨357, true, (28721/100000)⟩⟩]
def state52 : List Endpoint := [⟨357, true, (28721/100000)⟩, ⟨257, true, (12701/62500)⟩, ⟨368, true, (98077/1000000)⟩, ⟨469, true, (28211/250000)⟩, ⟨136, false, (386679/1000000)⟩, ⟨345, false, (58903/125000)⟩, ⟨134, false, (58583/100000)⟩, ⟨13, true, (440803/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [80, 87, 103, 51, 9, 8, 38], ⟨367, true, (33637/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [81, 88, 104, 52, 27, 16], ⟨479, true, (196053/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [82, 89, 105, 53, 42, 14, 64], ⟨578, true, (327829/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [83, 90, 106, 54, 39, 38, 89], ⟨678, true, (9457/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [84, 91, 107, 55, 38, 15], ⟨679, true, (69901/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [85, 92, 108, 56, 36, 15], ⟨789, true, (2083/10000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [27, 9, 44, 104, 13, 60, 30], ⟨16, true, (16377/40000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 2,1, true⟩, [28, 10, 45, 105, 36, 35, 29], ⟨126, true, (80989/250000)⟩⟩]
def state53 : List Endpoint := [⟨126, true, (80989/250000)⟩, ⟨16, true, (16377/40000)⟩, ⟨789, true, (2083/10000)⟩, ⟨679, true, (69901/500000)⟩, ⟨678, true, (9457/62500)⟩, ⟨578, true, (327829/1000000)⟩, ⟨479, true, (196053/1000000)⟩, ⟨367, true, (33637/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [84, 99, 102, 50, 62, 33], ⟨17, true, (165009/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [85, 100, 103, 51, 37, 32], ⟨127, true, (1197/8000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [86, 101, 104, 52, 15, 16], ⟨347, false, (472657/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [87, 102, 105, 53, 110, 31], ⟨137, true, (38503/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [88, 103, 106, 54, 82, 29], ⟨478, false, (496537/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [89, 104, 107, 55, 29, 25], ⟨178, true, (31037/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [90, 105, 108, 56, 28, 76, 87], ⟨789, false, (77449/200000)⟩⟩, ⟨.polynomial 87, [22, 87], ⟨37, true, (379427/1000000)⟩⟩]
def state54 : List Endpoint := [⟨37, true, (379427/1000000)⟩, ⟨789, false, (77449/200000)⟩, ⟨178, true, (31037/200000)⟩, ⟨478, false, (496537/1000000)⟩, ⟨137, true, (38503/250000)⟩, ⟨347, false, (472657/1000000)⟩, ⟨127, true, (1197/8000)⟩, ⟨17, true, (165009/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def kept55 : List Endpoint := [⟨37, true, (379427/1000000)⟩, ⟨789, false, (77449/200000)⟩, ⟨178, true, (31037/200000)⟩, ⟨478, false, (496537/1000000)⟩, ⟨137, true, (38503/250000)⟩, ⟨347, false, (472657/1000000)⟩, ⟨127, true, (1197/8000)⟩, ⟨17, true, (165009/1000000)⟩, ⟨126, true, (80989/250000)⟩, ⟨16, true, (16377/40000)⟩, ⟨789, true, (2083/10000)⟩, ⟨679, true, (69901/500000)⟩, ⟨678, true, (9457/62500)⟩, ⟨578, true, (327829/1000000)⟩, ⟨479, true, (196053/1000000)⟩, ⟨367, true, (33637/200000)⟩, ⟨357, true, (28721/100000)⟩, ⟨257, true, (12701/62500)⟩, ⟨368, true, (98077/1000000)⟩, ⟨469, true, (28211/250000)⟩, ⟨136, false, (386679/1000000)⟩, ⟨134, false, (58583/100000)⟩, ⟨13, true, (440803/1000000)⟩, ⟨156, true, (22519/62500)⟩, ⟨148, true, (79517/200000)⟩, ⟨145, true, (41417/100000)⟩, ⟨47, true, (446513/1000000)⟩, ⟨123, true, (677/2500)⟩, ⟨289, true, (324999/1000000)⟩, ⟨89, true, (523609/1000000)⟩, ⟨279, true, (51971/500000)⟩, ⟨378, false, (5874/15625)⟩, ⟨69, true, (332883/1000000)⟩, ⟨369, true, (32019/250000)⟩, ⟨57, true, (184649/1000000)⟩, ⟨379, true, (195899/1000000)⟩, ⟨389, true, (69413/500000)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨127, false, (308611/1000000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked55 : references state54 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 29, 32, 34, 43, 45, 46, 47, 48, 49, 50, 54, 55, 64, 69, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept55 := by decide +kernel

def steps55 : List Step := [⟨.polynomial 123, [27, 41], ⟨237, true, (5151/25000)⟩⟩, ⟨.polynomial 43, [80, 10, 71], ⟨14, true, (23817/40000)⟩⟩, ⟨.polynomial 88, [81, 34, 21], ⟨49, true, (538727/1000000)⟩⟩, ⟨.polynomial 45, [37, 10, 69], ⟨15, true, (221329/500000)⟩⟩, ⟨.polynomial 0, [11, 82, 66], ⟨19, true, (351009/1000000)⟩⟩, ⟨.polynomial 113, [81, 13, 75], ⟨124, true, (127489/250000)⟩⟩, ⟨.polynomial 48, [23, 12, 72], ⟨125, true, (445841/1000000)⟩⟩, ⟨.polynomial 49, [13, 37, 69], ⟨129, true, (346567/1000000)⟩⟩]
def state55 : List Endpoint := [⟨129, true, (346567/1000000)⟩, ⟨125, true, (445841/1000000)⟩, ⟨124, true, (127489/250000)⟩, ⟨19, true, (351009/1000000)⟩, ⟨15, true, (221329/500000)⟩, ⟨49, true, (538727/1000000)⟩, ⟨14, true, (23817/40000)⟩, ⟨237, true, (5151/25000)⟩] ++ kept55
theorem checked55 : replayWithCorners facts clauses kept55 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 124, [81, 23, 76], ⟨347, true, (70837/200000)⟩⟩, ⟨.polynomial 50, [25, 13, 75], ⟨135, true, (267111/500000)⟩⟩, ⟨.polynomial 51, [14, 45, 72], ⟨139, true, (442911/1000000)⟩⟩, ⟨.polynomial 52, [80, 25, 73], ⟨149, true, (382053/1000000)⟩⟩, ⟨.polynomial 53, [80, 79, 24], ⟨478, true, (10541/31250)⟩⟩, ⟨.polynomial 90, [80, 32, 74], ⟨489, true, (74711/250000)⟩⟩, ⟨.polynomial 55, [80, 27, 16], ⟨158, true, (288007/500000)⟩⟩, ⟨.polynomial 56, [78, 77, 26], ⟨169, true, (162901/500000)⟩⟩]
def state56 : List Endpoint := [⟨169, true, (162901/500000)⟩, ⟨158, true, (288007/500000)⟩, ⟨489, true, (74711/250000)⟩, ⟨478, true, (10541/31250)⟩, ⟨149, true, (382053/1000000)⟩, ⟨139, true, (442911/1000000)⟩, ⟨135, true, (267111/500000)⟩, ⟨347, true, (70837/200000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 57, [18, 78, 26], ⟨189, true, (91297/200000)⟩⟩, ⟨.polynomial 120, [39, 53, 97, 6, 77], ⟨138, true, (24397/200000)⟩⟩, ⟨.polynomial 125, [17, 90, 95, 9, 49], ⟨234, true, (138589/1000000)⟩⟩, ⟨.polynomial 116, [94, 1, 91, 9, 40], ⟨358, true, (27631/250000)⟩⟩, ⟨.polynomial 92, [2, 53, 9, 38, 40], ⟨389, true, (152743/1000000)⟩⟩, ⟨.polynomial 4, [103, 8, 47, 93, 26], ⟨48, true, (133569/500000)⟩⟩, ⟨.polynomial 117, [101, 10, 19, 92, 80], ⟨469, true, (113723/1000000)⟩⟩, ⟨.polynomial 126, [45, 47, 21, 5, 44], ⟨18, true, (211571/500000)⟩⟩]
def state57 : List Endpoint := [⟨18, true, (211571/500000)⟩, ⟨469, true, (113723/1000000)⟩, ⟨48, true, (133569/500000)⟩, ⟨389, true, (152743/1000000)⟩, ⟨358, true, (27631/250000)⟩, ⟨234, true, (138589/1000000)⟩, ⟨138, true, (24397/200000)⟩, ⟨189, true, (91297/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 59, [22, 90, 20, 93, 75], ⟨17, true, (10483/62500)⟩⟩, ⟨.polynomial 5, [19, 91, 18, 94, 76], ⟨127, true, (154433/1000000)⟩⟩, ⟨.polynomial 6, [100, 92, 16, 95, 77], ⟨137, true, (38723/250000)⟩⟩, ⟨.polynomial 8, [53, 89, 105, 96, 74], ⟨479, true, (101401/500000)⟩⟩, ⟨.polynomial 61, [97, 41, 15, 94, 74], ⟨178, true, (7939/50000)⟩⟩, ⟨.polynomial 127, [109, 12, 5, 8, 83], ⟨138, true, (61087/500000)⟩⟩, ⟨.polynomial 128, [108, 68, 59, 94, 31], ⟨59, true, (8689/50000)⟩⟩, ⟨.polynomial 96, [63, 93, 109, 15, 86], ⟨679, true, (7067/50000)⟩⟩]
def state58 : List Endpoint := [⟨679, true, (7067/50000)⟩, ⟨59, true, (8689/50000)⟩, ⟨138, true, (61087/500000)⟩, ⟨178, true, (7939/50000)⟩, ⟨479, true, (101401/500000)⟩, ⟨137, true, (38723/250000)⟩, ⟨127, true, (154433/1000000)⟩, ⟨17, true, (10483/62500)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 97, [24, 70, 60, 97, 80], ⟨259, true, (72129/500000)⟩⟩, ⟨.polynomial 98, [22, 71, 12, 98, 81], ⟨359, true, (148967/1000000)⟩⟩, ⟨.polynomial 129, [23, 95, 13, 18, 82], ⟨369, true, (65909/500000)⟩⟩, ⟨.polynomial 65, [19, 117, 0, 33, 24, 114, 92], ⟨136, true, (240103/1000000)⟩⟩, ⟨.polynomial 65, [56, 93, 1, 34, 25, 115, 20], ⟨34, false, (314413/500000)⟩⟩, ⟨.polynomial 66, [98, 35, 20, 116, 21, 15, 94], ⟨168, true, (220249/1000000)⟩⟩, ⟨.polynomial 99, [63, 116, 104, 35, 107, 7, 93], ⟨457, true, (241761/1000000)⟩⟩, ⟨.polynomial 11, [62, 117, 102, 8, 105, 71, 94], ⟨567, true, (186033/1000000)⟩⟩]
def state59 : List Endpoint := [⟨567, true, (186033/1000000)⟩, ⟨457, true, (241761/1000000)⟩, ⟨168, true, (220249/1000000)⟩, ⟨34, false, (314413/500000)⟩, ⟨136, true, (240103/1000000)⟩, ⟨369, true, (65909/500000)⟩, ⟨359, true, (148967/1000000)⟩, ⟨259, true, (72129/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨567, true, (186033/1000000)⟩, ⟨457, true, (241761/1000000)⟩, ⟨168, true, (220249/1000000)⟩, ⟨34, false, (314413/500000)⟩, ⟨136, true, (240103/1000000)⟩, ⟨359, true, (148967/1000000)⟩, ⟨259, true, (72129/500000)⟩, ⟨679, true, (7067/50000)⟩, ⟨59, true, (8689/50000)⟩, ⟨138, true, (61087/500000)⟩, ⟨178, true, (7939/50000)⟩, ⟨479, true, (101401/500000)⟩, ⟨137, true, (38723/250000)⟩, ⟨127, true, (154433/1000000)⟩, ⟨17, true, (10483/62500)⟩, ⟨18, true, (211571/500000)⟩, ⟨469, true, (113723/1000000)⟩, ⟨48, true, (133569/500000)⟩, ⟨389, true, (152743/1000000)⟩, ⟨358, true, (27631/250000)⟩, ⟨234, true, (138589/1000000)⟩, ⟨189, true, (91297/200000)⟩, ⟨169, true, (162901/500000)⟩, ⟨158, true, (288007/500000)⟩, ⟨489, true, (74711/250000)⟩, ⟨478, true, (10541/31250)⟩, ⟨149, true, (382053/1000000)⟩, ⟨139, true, (442911/1000000)⟩, ⟨135, true, (267111/500000)⟩, ⟨124, true, (127489/250000)⟩, ⟨19, true, (351009/1000000)⟩, ⟨49, true, (538727/1000000)⟩, ⟨14, true, (23817/40000)⟩, ⟨37, true, (379427/1000000)⟩, ⟨478, false, (496537/1000000)⟩, ⟨347, false, (472657/1000000)⟩, ⟨16, true, (16377/40000)⟩, ⟨367, true, (33637/200000)⟩, ⟨357, true, (28721/100000)⟩, ⟨257, true, (12701/62500)⟩, ⟨368, true, (98077/1000000)⟩, ⟨134, false, (58583/100000)⟩, ⟨13, true, (440803/1000000)⟩, ⟨156, true, (22519/62500)⟩, ⟨148, true, (79517/200000)⟩, ⟨145, true, (41417/100000)⟩, ⟨47, true, (446513/1000000)⟩, ⟨123, true, (677/2500)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨78, false, (132383/200000)⟩, ⟨37, false, (124149/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 34, 35, 37, 38, 40, 43, 45, 49, 55, 56, 57, 58, 61, 62, 63, 64, 65, 66, 67, 77, 78, 79, 80, 82, 83, 84, 85, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 100, [46, 9, 25, 42, 17, 12, 41], ⟨78, true, (417557/1000000)⟩⟩, ⟨.polynomial 101, [18, 28, 25, 43, 32, 10, 42], ⟨89, true, (26959/50000)⟩⟩, ⟨.polynomial 102, [90, 46, 21, 34, 89, 47, 43], ⟨58, true, (466123/1000000)⟩⟩, ⟨.polynomial 70, [74, 35, 88, 48, 11, 79, 62], ⟨57, true, (47801/250000)⟩⟩, ⟨.polynomial 103, [3, 76, 2, 77, 89, 27, 68], ⟨789, true, (215981/1000000)⟩⟩, ⟨.polynomial 130, [45, 77, 73, 33, 23, 48, 63], ⟨369, true, (135629/1000000)⟩⟩, ⟨.polynomial 104, [95, 76, 38, 43, 48, 81, 47], ⟨67, true, (280797/1000000)⟩⟩, ⟨.polynomial 71, [96, 9, 39, 47, 49, 81, 48], ⟨68, true, (66027/250000)⟩⟩]
def state60 : List Endpoint := [⟨68, true, (66027/250000)⟩, ⟨67, true, (280797/1000000)⟩, ⟨369, true, (135629/1000000)⟩, ⟨789, true, (215981/1000000)⟩, ⟨57, true, (47801/250000)⟩, ⟨58, true, (466123/1000000)⟩, ⟨89, true, (26959/50000)⟩, ⟨78, true, (417557/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 72, [40, 76, 34, 0, 38, 82, 73], ⟨168, true, (112543/500000)⟩⟩, ⟨.polynomial 73, [98, 31, 41, 3, 51, 25, 50], ⟨69, true, (90783/250000)⟩⟩, ⟨.polynomial 121, [51, 62, 99, 20, 52, 35, 42], ⟨378, false, (16727/50000)⟩⟩, ⟨.polynomial 118, [104, 80, 40, 96, 102, 22, 77], ⟨279, true, (863/8000)⟩⟩, ⟨.polynomial 131, [101, 81, 93, 97, 54, 23, 78], ⟨379, true, (202167/1000000)⟩⟩, ⟨.polynomial 76, [102, 34, 45, 31, 55, 37, 54], ⟨89, true, (575859/1000000)⟩⟩, ⟨.polynomial 119, [34, 35, 43, 32, 61, 38, 55], ⟨289, true, (379091/1000000)⟩⟩, ⟨.polynomial 105, [109, 69, 57], ⟨123, true, (284803/1000000)⟩⟩]
def state61 : List Endpoint := [⟨123, true, (284803/1000000)⟩, ⟨289, true, (379091/1000000)⟩, ⟨89, true, (575859/1000000)⟩, ⟨379, true, (202167/1000000)⟩, ⟨279, true, (863/8000)⟩, ⟨378, false, (16727/50000)⟩, ⟨69, true, (90783/250000)⟩, ⟨168, true, (112543/500000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 77, [102, 9, 91], ⟨47, true, (466797/1000000)⟩⟩, ⟨.polynomial 23, [103, 7, 33], ⟨49, true, (113971/200000)⟩⟩, ⟨.polynomial 24, [14, 32, 91], ⟨15, true, (112983/250000)⟩⟩, ⟨.polynomial 132, [75, 71, 29], ⟨18, false, (375271/500000)⟩⟩, ⟨.polynomial 78, [34, 105, 89], ⟨19, true, (5527/15625)⟩⟩, ⟨.polynomial 25, [60, 34, 94], ⟨125, true, (450649/1000000)⟩⟩, ⟨.polynomial 109, [35, 10, 91], ⟨129, true, (88827/250000)⟩⟩, ⟨.polynomial 133, [103, 27, 100], ⟨134, true, (426103/1000000)⟩⟩]
def state62 : List Endpoint := [⟨134, true, (426103/1000000)⟩, ⟨129, true, (88827/250000)⟩, ⟨125, true, (450649/1000000)⟩, ⟨19, true, (5527/15625)⟩, ⟨18, false, (375271/500000)⟩, ⟨15, true, (112983/250000)⟩, ⟨49, true, (113971/200000)⟩, ⟨47, true, (466797/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 26, [104, 18, 40], ⟨349, true, (21397/62500)⟩⟩, ⟨.polynomial 79, [60, 12, 76], ⟨349, false, (322523/500000)⟩⟩, ⟨.polynomial 27, [64, 38, 99], ⟨135, true, (267551/500000)⟩⟩, ⟨.polynomial 28, [28, 103, 100], ⟨145, true, (427761/1000000)⟩⟩, ⟨.polynomial 134, [29, 83, 53], ⟨578, true, (330073/1000000)⟩⟩, ⟨.polynomial 29, [106, 103, 20], ⟨148, true, (205543/500000)⟩⟩, ⟨.polynomial 30, [106, 41, 99], ⟨149, true, (194401/500000)⟩⟩, ⟨.polynomial 122, [105, 47, 99], ⟨489, true, (299723/1000000)⟩⟩]
def state63 : List Endpoint := [⟨489, true, (299723/1000000)⟩, ⟨149, true, (194401/500000)⟩, ⟨148, true, (205543/500000)⟩, ⟨578, true, (330073/1000000)⟩, ⟨145, true, (427761/1000000)⟩, ⟨135, true, (267551/500000)⟩, ⟨349, false, (322523/500000)⟩, ⟨349, true, (21397/62500)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨489, true, (299723/1000000)⟩, ⟨149, true, (194401/500000)⟩, ⟨148, true, (205543/500000)⟩, ⟨578, true, (330073/1000000)⟩, ⟨145, true, (427761/1000000)⟩, ⟨135, true, (267551/500000)⟩, ⟨349, false, (322523/500000)⟩, ⟨349, true, (21397/62500)⟩, ⟨134, true, (426103/1000000)⟩, ⟨129, true, (88827/250000)⟩, ⟨125, true, (450649/1000000)⟩, ⟨19, true, (5527/15625)⟩, ⟨18, false, (375271/500000)⟩, ⟨15, true, (112983/250000)⟩, ⟨49, true, (113971/200000)⟩, ⟨47, true, (466797/1000000)⟩, ⟨123, true, (284803/1000000)⟩, ⟨289, true, (379091/1000000)⟩, ⟨89, true, (575859/1000000)⟩, ⟨379, true, (202167/1000000)⟩, ⟨279, true, (863/8000)⟩, ⟨378, false, (16727/50000)⟩, ⟨69, true, (90783/250000)⟩, ⟨168, true, (112543/500000)⟩, ⟨68, true, (66027/250000)⟩, ⟨369, true, (135629/1000000)⟩, ⟨789, true, (215981/1000000)⟩, ⟨57, true, (47801/250000)⟩, ⟨58, true, (466123/1000000)⟩, ⟨567, true, (186033/1000000)⟩, ⟨457, true, (241761/1000000)⟩, ⟨34, false, (314413/500000)⟩, ⟨136, true, (240103/1000000)⟩, ⟨359, true, (148967/1000000)⟩, ⟨259, true, (72129/500000)⟩, ⟨679, true, (7067/50000)⟩, ⟨178, true, (7939/50000)⟩, ⟨17, true, (10483/62500)⟩, ⟨18, true, (211571/500000)⟩, ⟨389, true, (152743/1000000)⟩, ⟨234, true, (138589/1000000)⟩, ⟨124, true, (127489/250000)⟩, ⟨14, true, (23817/40000)⟩, ⟨37, true, (379427/1000000)⟩, ⟨478, false, (496537/1000000)⟩, ⟨347, false, (472657/1000000)⟩, ⟨16, true, (16377/40000)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨67, false, (435147/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨37, false, (124149/200000)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 32, 33, 35, 36, 37, 38, 39, 42, 46, 47, 50, 52, 61, 64, 65, 66, 67, 68, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 135, [44, 50, 26], ⟨489, false, (81889/125000)⟩⟩, ⟨.polynomial 31, [72, 30, 69], ⟨156, true, (372033/1000000)⟩⟩, ⟨.polynomial 32, [73, 5, 38], ⟨158, true, (581853/1000000)⟩⟩, ⟨.polynomial 111, [71, 70, 38], ⟨169, true, (16367/50000)⟩⟩, ⟨.polynomial 82, [40, 71, 30], ⟨189, true, (467761/1000000)⟩⟩, ⟨.polynomial 136, [43, 57], ⟨128, true, (80037/250000)⟩⟩, ⟨.polynomial 85, [49, 55], ⟨36, true, (13627/62500)⟩⟩, ⟨.polynomial 36, [20], ⟨13, true, (112983/250000)⟩⟩]
def state64 : List Endpoint := [⟨13, true, (112983/250000)⟩, ⟨36, true, (13627/62500)⟩, ⟨128, true, (80037/250000)⟩, ⟨189, true, (467761/1000000)⟩, ⟨169, true, (16367/50000)⟩, ⟨158, true, (581853/1000000)⟩, ⟨156, true, (372033/1000000)⟩, ⟨489, false, (81889/125000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 37, [12], ⟨134, false, (572239/1000000)⟩⟩, ⟨.polynomial 37, [17], ⟨145, false, (573897/1000000)⟩⟩, ⟨.polynomial 38, [15], ⟨345, false, (232449/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [75, 86, 57, 94, 3, 2], ⟨136, false, (37507/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [76, 87, 58, 95, 26, 13], ⟨469, true, (118401/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [76, 0, 35, 96, 97, 90, 52], ⟨368, true, (99619/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,8, true⟩, [75, 81, 96, 51, 26, 74], ⟨78, false, (66139/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [76, 82, 97, 52, 104, 25, 49], ⟨257, true, (53381/250000)⟩⟩]
def state65 : List Endpoint := [⟨257, true, (53381/250000)⟩, ⟨78, false, (66139/100000)⟩, ⟨368, true, (99619/1000000)⟩, ⟨469, true, (118401/1000000)⟩, ⟨136, false, (37507/100000)⟩, ⟨345, false, (232449/500000)⟩, ⟨145, false, (573897/1000000)⟩, ⟨134, false, (572239/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [77, 83, 98, 53, 101, 21, 49], ⟨357, true, (290929/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [78, 84, 99, 54, 10, 49, 42], ⟨367, true, (10983/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [79, 85, 100, 55, 32, 19], ⟨479, true, (205707/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [80, 86, 101, 56, 47, 16, 67], ⟨578, true, (169521/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [81, 87, 102, 57, 44, 43, 86], ⟨678, true, (158059/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [82, 88, 103, 58, 43, 17], ⟨679, true, (463/3125)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [83, 89, 104, 59, 40, 17], ⟨789, true, (223939/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [14, 98, 55, 101, 30, 24], ⟨469, true, (59413/500000)⟩⟩]
def state66 : List Endpoint := [⟨469, true, (59413/500000)⟩, ⟨789, true, (223939/1000000)⟩, ⟨679, true, (463/3125)⟩, ⟨678, true, (158059/1000000)⟩, ⟨578, true, (169521/500000)⟩, ⟨479, true, (205707/1000000)⟩, ⟨367, true, (10983/62500)⟩, ⟨357, true, (290929/1000000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(3,4,7), 6, 0,3, true⟩, [69, 97, 6, 102, 55, 75], ⟨36, false, (503509/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [31, 1, 50, 103, 17, 67, 36], ⟨16, true, (211319/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [16, 97, 100, 56, 91, 90], ⟨47, false, (15519/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [17, 98, 101, 57, 69, 40], ⟨17, true, (42431/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [18, 99, 102, 58, 69, 38], ⟨127, true, (77833/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 100, 103, 59, 18, 20], ⟨347, false, (231057/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [20, 101, 104, 60, 38, 35], ⟨137, true, (155763/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [21, 102, 105, 61, 107, 88], ⟨479, false, (186983/500000)⟩⟩]
def state67 : List Endpoint := [⟨479, false, (186983/500000)⟩, ⟨137, true, (155763/1000000)⟩, ⟨347, false, (231057/500000)⟩, ⟨127, true, (77833/500000)⟩, ⟨17, true, (42431/250000)⟩, ⟨47, false, (15519/25000)⟩, ⟨16, true, (211319/500000)⟩, ⟨36, false, (503509/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def kept68 : List Endpoint := [⟨479, false, (186983/500000)⟩, ⟨137, true, (155763/1000000)⟩, ⟨347, false, (231057/500000)⟩, ⟨127, true, (77833/500000)⟩, ⟨17, true, (42431/250000)⟩, ⟨47, false, (15519/25000)⟩, ⟨16, true, (211319/500000)⟩, ⟨36, false, (503509/1000000)⟩, ⟨469, true, (59413/500000)⟩, ⟨789, true, (223939/1000000)⟩, ⟨679, true, (463/3125)⟩, ⟨678, true, (158059/1000000)⟩, ⟨578, true, (169521/500000)⟩, ⟨479, true, (205707/1000000)⟩, ⟨367, true, (10983/62500)⟩, ⟨357, true, (290929/1000000)⟩, ⟨257, true, (53381/250000)⟩, ⟨78, false, (66139/100000)⟩, ⟨368, true, (99619/1000000)⟩, ⟨136, false, (37507/100000)⟩, ⟨145, false, (573897/1000000)⟩, ⟨134, false, (572239/1000000)⟩, ⟨13, true, (112983/250000)⟩, ⟨128, true, (80037/250000)⟩, ⟨158, true, (581853/1000000)⟩, ⟨156, true, (372033/1000000)⟩, ⟨489, false, (81889/125000)⟩, ⟨489, true, (299723/1000000)⟩, ⟨148, true, (205543/500000)⟩, ⟨145, true, (427761/1000000)⟩, ⟨134, true, (426103/1000000)⟩, ⟨129, true, (88827/250000)⟩, ⟨47, true, (466797/1000000)⟩, ⟨123, true, (284803/1000000)⟩, ⟨289, true, (379091/1000000)⟩, ⟨89, true, (575859/1000000)⟩, ⟨379, true, (202167/1000000)⟩, ⟨279, true, (863/8000)⟩, ⟨378, false, (16727/50000)⟩, ⟨69, true, (90783/250000)⟩, ⟨68, true, (66027/250000)⟩, ⟨369, true, (135629/1000000)⟩, ⟨57, true, (47801/250000)⟩, ⟨457, true, (241761/1000000)⟩, ⟨136, true, (240103/1000000)⟩, ⟨234, true, (138589/1000000)⟩, ⟨124, true, (127489/250000)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked68 : references state67 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23, 24, 26, 29, 30, 31, 32, 34, 36, 40, 41, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 62, 64, 72, 73, 79, 80, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123] = some kept68 := by decide +kernel

def steps68 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [20, 68, 71, 43, 28, 24], ⟨178, true, (32181/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [21, 69, 72, 44, 28, 49, 53], ⟨789, false, (385391/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [28, 65, 10, 71, 48, 25, 33], ⟨126, true, (88021/250000)⟩⟩, ⟨.polynomial 87, [25, 54], ⟨37, true, (194503/500000)⟩⟩, ⟨.polynomial 43, [83, 10, 76], ⟨14, true, (304319/500000)⟩⟩, ⟨.polynomial 44, [10, 84, 75], ⟨67, false, (10869/25000)⟩⟩, ⟨.polynomial 88, [85, 45, 14], ⟨49, true, (287479/500000)⟩⟩, ⟨.polynomial 45, [49, 11, 75], ⟨15, true, (56741/125000)⟩⟩]
def state68 : List Endpoint := [⟨15, true, (56741/125000)⟩, ⟨49, true, (287479/500000)⟩, ⟨67, false, (10869/25000)⟩, ⟨14, true, (304319/500000)⟩, ⟨37, true, (194503/500000)⟩, ⟨126, true, (88021/250000)⟩, ⟨789, false, (385391/1000000)⟩, ⟨178, true, (32181/200000)⟩] ++ kept68
theorem checked68 : replayWithCorners facts clauses kept68 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 0, [12, 86, 72], ⟨19, true, (88931/250000)⟩⟩, ⟨.polynomial 113, [85, 6, 81], ⟨124, true, (134521/250000)⟩⟩, ⟨.polynomial 48, [26, 13, 78], ⟨125, true, (46219/100000)⟩⟩, ⟨.polynomial 49, [14, 48, 75], ⟨129, true, (356541/1000000)⟩⟩, ⟨.polynomial 124, [86, 26, 82], ⟨347, true, (5652/15625)⟩⟩, ⟨.polynomial 89, [87, 54, 21], ⟨349, true, (69491/200000)⟩⟩, ⟨.polynomial 50, [29, 15, 82], ⟨135, true, (134923/250000)⟩⟩, ⟨.polynomial 51, [16, 51, 79], ⟨139, true, (45093/100000)⟩⟩]
def state69 : List Endpoint := [⟨139, true, (45093/100000)⟩, ⟨135, true, (134923/250000)⟩, ⟨349, true, (69491/200000)⟩, ⟨347, true, (5652/15625)⟩, ⟨129, true, (356541/1000000)⟩, ⟨125, true, (46219/100000)⟩, ⟨124, true, (134521/250000)⟩, ⟨19, true, (88931/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 52, [87, 29, 80], ⟨149, true, (391707/1000000)⟩⟩, ⟨.polynomial 53, [87, 86, 28], ⟨478, true, (344059/1000000)⟩⟩, ⟨.polynomial 90, [87, 26, 81], ⟨489, true, (152413/500000)⟩⟩, ⟨.polynomial 55, [87, 31, 18], ⟨158, true, (592947/1000000)⟩⟩, ⟨.polynomial 56, [85, 84, 30], ⟨169, true, (4177/12500)⟩⟩, ⟨.polynomial 57, [20, 85, 30], ⟨189, true, (119461/250000)⟩⟩, ⟨.polynomial 137, [44, 40, 102, 66, 29], ⟨138, true, (66881/500000)⟩⟩, ⟨.polynomial 138, [68, 24, 56, 10, 44], ⟨237, true, (43551/200000)⟩⟩]
def state70 : List Endpoint := [⟨237, true, (43551/200000)⟩, ⟨138, true, (66881/500000)⟩, ⟨189, true, (119461/250000)⟩, ⟨169, true, (4177/12500)⟩, ⟨158, true, (592947/1000000)⟩, ⟨489, true, (152413/500000)⟩, ⟨478, true, (344059/1000000)⟩, ⟨149, true, (391707/1000000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 125, [0, 97, 101, 11, 62], ⟨234, true, (40273/250000)⟩⟩, ⟨.polynomial 116, [100, 2, 98, 10, 46], ⟨358, true, (5829/50000)⟩⟩, ⟨.polynomial 92, [3, 67, 10, 44, 45], ⟨389, true, (168137/1000000)⟩⟩, ⟨.polynomial 4, [109, 9, 59, 100, 29], ⟨48, true, (140491/500000)⟩⟩, ⟨.polynomial 139, [107, 10, 0, 98, 33], ⟨468, true, (93641/1000000)⟩⟩, ⟨.polynomial 93, [103, 12, 15, 101, 50], ⟨469, true, (1877/15625)⟩⟩, ⟨.polynomial 126, [52, 58, 25, 7, 51], ⟨18, true, (466929/1000000)⟩⟩, ⟨.polynomial 59, [26, 99, 23, 102, 51], ⟨17, true, (43047/250000)⟩⟩]
def state71 : List Endpoint := [⟨17, true, (43047/250000)⟩, ⟨18, true, (466929/1000000)⟩, ⟨469, true, (1877/15625)⟩, ⟨468, true, (93641/1000000)⟩, ⟨48, true, (140491/500000)⟩, ⟨389, true, (168137/1000000)⟩, ⟨358, true, (5829/50000)⟩, ⟨234, true, (40273/250000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨17, true, (43047/250000)⟩, ⟨18, true, (466929/1000000)⟩, ⟨469, true, (1877/15625)⟩, ⟨468, true, (93641/1000000)⟩, ⟨48, true, (140491/500000)⟩, ⟨389, true, (168137/1000000)⟩, ⟨358, true, (5829/50000)⟩, ⟨234, true, (40273/250000)⟩, ⟨189, true, (119461/250000)⟩, ⟨169, true, (4177/12500)⟩, ⟨158, true, (592947/1000000)⟩, ⟨489, true, (152413/500000)⟩, ⟨478, true, (344059/1000000)⟩, ⟨149, true, (391707/1000000)⟩, ⟨139, true, (45093/100000)⟩, ⟨135, true, (134923/250000)⟩, ⟨347, true, (5652/15625)⟩, ⟨129, true, (356541/1000000)⟩, ⟨125, true, (46219/100000)⟩, ⟨124, true, (134521/250000)⟩, ⟨19, true, (88931/250000)⟩, ⟨49, true, (287479/500000)⟩, ⟨67, false, (10869/25000)⟩, ⟨14, true, (304319/500000)⟩, ⟨37, true, (194503/500000)⟩, ⟨789, false, (385391/1000000)⟩, ⟨479, false, (186983/500000)⟩, ⟨347, false, (231057/500000)⟩, ⟨47, false, (15519/25000)⟩, ⟨16, true, (211319/500000)⟩, ⟨678, true, (158059/1000000)⟩, ⟨367, true, (10983/62500)⟩, ⟨257, true, (53381/250000)⟩, ⟨78, false, (66139/100000)⟩, ⟨368, true, (99619/1000000)⟩, ⟨136, false, (37507/100000)⟩, ⟨145, false, (573897/1000000)⟩, ⟨134, false, (572239/1000000)⟩, ⟨13, true, (112983/250000)⟩, ⟨156, true, (372033/1000000)⟩, ⟨148, true, (205543/500000)⟩, ⟨145, true, (427761/1000000)⟩, ⟨134, true, (426103/1000000)⟩, ⟨47, true, (466797/1000000)⟩, ⟨289, true, (379091/1000000)⟩, ⟨89, true, (575859/1000000)⟩, ⟨69, true, (90783/250000)⟩, ⟨68, true, (66027/250000)⟩, ⟨69, false, (71759/125000)⟩, ⟨589, true, (1/5)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (190743992899/759275000000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 32, 34, 37, 38, 43, 46, 48, 49, 50, 51, 52, 53, 54, 57, 60, 61, 62, 64, 66, 67, 71, 72, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 5, [19, 69, 18, 71, 36], ⟨127, true, (81047/500000)⟩⟩, ⟨.polynomial 140, [25, 72, 1, 17, 29], ⟨137, true, (19827/125000)⟩⟩, ⟨.polynomial 8, [45, 67, 79, 73, 54], ⟨479, true, (210427/1000000)⟩⟩, ⟨.polynomial 127, [82, 11, 4, 8, 61], ⟨138, true, (140271/1000000)⟩⟩, ⟨.polynomial 128, [81, 53, 49, 71, 29], ⟨59, true, (7489/40000)⟩⟩, ⟨.polynomial 96, [51, 70, 82, 14, 64], ⟨679, true, (18703/125000)⟩⟩, ⟨.polynomial 97, [23, 55, 50, 74, 59], ⟨259, true, (3861/25000)⟩⟩, ⟨.polynomial 98, [21, 56, 12, 75, 60], ⟨359, true, (76683/500000)⟩⟩]
def state72 : List Endpoint := [⟨359, true, (76683/500000)⟩, ⟨259, true, (3861/25000)⟩, ⟨679, true, (18703/125000)⟩, ⟨59, true, (7489/40000)⟩, ⟨138, true, (140271/1000000)⟩, ⟨479, true, (210427/1000000)⟩, ⟨137, true, (19827/125000)⟩, ⟨127, true, (81047/500000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 129, [22, 72, 13, 17, 61], ⟨369, true, (35551/250000)⟩⟩, ⟨.polynomial 65, [18, 90, 0, 32, 23, 87, 70], ⟨136, true, (2531/10000)⟩⟩, ⟨.polynomial 66, [74, 33, 18, 88, 19, 14, 71], ⟨168, true, (232251/1000000)⟩⟩, ⟨.polynomial 99, [52, 88, 80, 32, 82, 6, 70], ⟨457, true, (255337/1000000)⟩⟩, ⟨.polynomial 11, [51, 89, 78, 7, 81, 58, 71], ⟨567, true, (7917/40000)⟩⟩, ⟨.polynomial 100, [56, 9, 25, 51, 17, 11, 50], ⟨78, true, (14501/31250)⟩⟩, ⟨.polynomial 101, [18, 28, 25, 52, 35, 10, 51], ⟨89, true, (603093/1000000)⟩⟩, ⟨.polynomial 102, [95, 55, 21, 38, 94, 56, 52], ⟨58, true, (498409/1000000)⟩⟩]
def state73 : List Endpoint := [⟨58, true, (498409/1000000)⟩, ⟨89, true, (603093/1000000)⟩, ⟨78, true, (14501/31250)⟩, ⟨567, true, (7917/40000)⟩, ⟨457, true, (255337/1000000)⟩, ⟨168, true, (232251/1000000)⟩, ⟨136, true, (2531/10000)⟩, ⟨369, true, (35551/250000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 70, [83, 39, 93, 57, 11, 87, 71], ⟨57, true, (197707/1000000)⟩⟩, ⟨.polynomial 103, [3, 85, 2, 86, 94, 27, 77], ⟨789, true, (116961/500000)⟩⟩, ⟨.polynomial 130, [52, 86, 82, 33, 23, 57, 72], ⟨369, true, (36341/250000)⟩⟩, ⟨.polynomial 141, [100, 88, 61, 2, 57, 7, 81], ⟨357, true, (59231/200000)⟩⟩, ⟨.polynomial 142, [101, 9, 93, 49, 99, 92, 55], ⟨48, true, (141707/500000)⟩⟩, ⟨.polynomial 143, [68, 86, 85, 21, 6, 87, 69], ⟨178, true, (168381/1000000)⟩⟩, ⟨.polynomial 104, [103, 88, 45, 53, 60, 92, 59], ⟨67, true, (301181/1000000)⟩⟩, ⟨.polynomial 71, [104, 12, 46, 57, 61, 26, 60], ⟨68, true, (28187/100000)⟩⟩]
def state74 : List Endpoint := [⟨68, true, (28187/100000)⟩, ⟨67, true, (301181/1000000)⟩, ⟨178, true, (168381/1000000)⟩, ⟨48, true, (141707/500000)⟩, ⟨357, true, (59231/200000)⟩, ⟨369, true, (36341/250000)⟩, ⟨789, true, (116961/500000)⟩, ⟨57, true, (197707/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 72, [47, 88, 37, 0, 44, 27, 85], ⟨168, true, (238671/1000000)⟩⟩, ⟨.polynomial 73, [106, 34, 48, 6, 63, 27, 62], ⟨69, true, (198091/500000)⟩⟩, ⟨.polynomial 121, [63, 59, 107, 4, 64, 38, 49], ⟨378, false, (148431/500000)⟩⟩, ⟨.polynomial 118, [112, 92, 46, 104, 110, 24, 89], ⟨279, true, (112291/1000000)⟩⟩, ⟨.polynomial 131, [109, 93, 70, 105, 66, 25, 90], ⟨379, true, (209949/1000000)⟩⟩, ⟨.polynomial 76, [110, 37, 52, 34, 67, 40, 66], ⟨89, true, (629349/1000000)⟩⟩, ⟨.polynomial 76, [67, 88, 111, 38, 53, 35, 68], ⟨489, false, (308881/500000)⟩⟩, ⟨.polynomial 144, [66, 89, 69, 95, 60, 36, 39], ⟨36, false, (451311/1000000)⟩⟩]
def state75 : List Endpoint := [⟨36, false, (451311/1000000)⟩, ⟨489, false, (308881/500000)⟩, ⟨89, true, (629349/1000000)⟩, ⟨379, true, (209949/1000000)⟩, ⟨279, true, (112291/1000000)⟩, ⟨378, false, (148431/500000)⟩, ⟨69, true, (198091/500000)⟩, ⟨168, true, (238671/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def kept76 : List Endpoint := [⟨36, false, (451311/1000000)⟩, ⟨489, false, (308881/500000)⟩, ⟨89, true, (629349/1000000)⟩, ⟨379, true, (209949/1000000)⟩, ⟨279, true, (112291/1000000)⟩, ⟨378, false, (148431/500000)⟩, ⟨69, true, (198091/500000)⟩, ⟨168, true, (238671/1000000)⟩, ⟨68, true, (28187/100000)⟩, ⟨67, true, (301181/1000000)⟩, ⟨178, true, (168381/1000000)⟩, ⟨48, true, (141707/500000)⟩, ⟨357, true, (59231/200000)⟩, ⟨369, true, (36341/250000)⟩, ⟨789, true, (116961/500000)⟩, ⟨57, true, (197707/1000000)⟩, ⟨58, true, (498409/1000000)⟩, ⟨567, true, (7917/40000)⟩, ⟨457, true, (255337/1000000)⟩, ⟨136, true, (2531/10000)⟩, ⟨359, true, (76683/500000)⟩, ⟨259, true, (3861/25000)⟩, ⟨679, true, (18703/125000)⟩, ⟨479, true, (210427/1000000)⟩, ⟨137, true, (19827/125000)⟩, ⟨127, true, (81047/500000)⟩, ⟨17, true, (43047/250000)⟩, ⟨18, true, (466929/1000000)⟩, ⟨469, true, (1877/15625)⟩, ⟨468, true, (93641/1000000)⟩, ⟨389, true, (168137/1000000)⟩, ⟨234, true, (40273/250000)⟩, ⟨478, true, (344059/1000000)⟩, ⟨124, true, (134521/250000)⟩, ⟨67, false, (10869/25000)⟩, ⟨14, true, (304319/500000)⟩, ⟨37, true, (194503/500000)⟩, ⟨479, false, (186983/500000)⟩, ⟨347, false, (231057/500000)⟩, ⟨47, false, (15519/25000)⟩, ⟨16, true, (211319/500000)⟩, ⟨678, true, (158059/1000000)⟩, ⟨257, true, (53381/250000)⟩, ⟨78, false, (66139/100000)⟩, ⟨13, true, (112983/250000)⟩, ⟨589, true, (1/5)⟩, ⟨12, false, (249/1000)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked76 : references state75 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 22, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 37, 39, 44, 51, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 70, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 117, 118] = some kept76 := by decide +kernel

def steps76 : List Step := [⟨.polynomial 105, [81, 46, 44], ⟨123, true, (73983/250000)⟩⟩, ⟨.polynomial 77, [75, 10, 67], ⟨47, true, (487181/1000000)⟩⟩, ⟨.polynomial 23, [76, 8, 30], ⟨49, true, (60931/100000)⟩⟩, ⟨.polynomial 24, [18, 29, 68], ⟨15, true, (92579/200000)⟩⟩, ⟨.polynomial 132, [52, 47, 14], ⟨18, false, (11569/15625)⟩⟩, ⟨.polynomial 78, [31, 78, 66], ⟨19, true, (89547/250000)⟩⟩, ⟨.polynomial 25, [48, 31, 71], ⟨125, true, (234309/500000)⟩⟩, ⟨.polynomial 109, [32, 11, 68], ⟨129, true, (73477/200000)⟩⟩]
def state76 : List Endpoint := [⟨129, true, (73477/200000)⟩, ⟨125, true, (234309/500000)⟩, ⟨19, true, (89547/250000)⟩, ⟨18, false, (11569/15625)⟩, ⟨15, true, (92579/200000)⟩, ⟨49, true, (60931/100000)⟩, ⟨47, true, (487181/1000000)⟩, ⟨123, true, (73983/250000)⟩] ++ kept76
theorem checked76 : replayWithCorners facts clauses kept76 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.polynomial 133, [78, 27, 76], ⟨134, true, (4391/10000)⟩⟩, ⟨.polynomial 26, [79, 22, 37], ⟨349, true, (89623/250000)⟩⟩, ⟨.polynomial 79, [48, 13, 47], ⟨349, false, (626131/1000000)⟩⟩, ⟨.polynomial 27, [23, 35, 76], ⟨135, true, (547771/1000000)⟩⟩, ⟨.polynomial 28, [30, 79, 77], ⟨145, true, (441337/1000000)⟩⟩, ⟨.polynomial 134, [31, 60, 45], ⟨578, true, (87599/250000)⟩⟩, ⟨.polynomial 29, [82, 43, 21], ⟨148, true, (13291/31250)⟩⟩, ⟨.polynomial 30, [82, 38, 76], ⟨149, true, (396427/1000000)⟩⟩]
def state77 : List Endpoint := [⟨149, true, (396427/1000000)⟩, ⟨148, true, (13291/31250)⟩, ⟨578, true, (87599/250000)⟩, ⟨145, true, (441337/1000000)⟩, ⟨135, true, (547771/1000000)⟩, ⟨349, false, (626131/1000000)⟩, ⟨349, true, (89623/250000)⟩, ⟨134, true, (4391/10000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 145, [82, 45, 57], ⟨478, true, (3447/10000)⟩⟩, ⟨.polynomial 122, [46, 45, 77], ⟨489, true, (306769/1000000)⟩⟩, ⟨.polynomial 31, [83, 35, 80], ⟨156, true, (15357/40000)⟩⟩, ⟨.polynomial 32, [84, 5, 29], ⟨158, true, (611777/1000000)⟩⟩, ⟨.polynomial 111, [82, 81, 42], ⟨169, true, (41953/125000)⟩⟩, ⟨.polynomial 82, [31, 82, 35], ⟨189, true, (495303/1000000)⟩⟩, ⟨.polynomial 136, [49, 68], ⟨128, true, (353277/1000000)⟩⟩, ⟨.polynomial 85, [59, 57], ⟨36, true, (55921/250000)⟩⟩]
def state78 : List Endpoint := [⟨36, true, (55921/250000)⟩, ⟨128, true, (353277/1000000)⟩, ⟨189, true, (495303/1000000)⟩, ⟨169, true, (41953/125000)⟩, ⟨158, true, (611777/1000000)⟩, ⟨156, true, (15357/40000)⟩, ⟨489, true, (306769/1000000)⟩, ⟨478, true, (3447/10000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 36, [20], ⟨13, true, (92579/200000)⟩⟩, ⟨.polynomial 37, [12], ⟨134, false, (558663/1000000)⟩⟩, ⟨.polynomial 37, [17], ⟨145, false, (5609/10000)⟩⟩, ⟨.polynomial 38, [15], ⟨345, false, (452229/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [86, 96, 68, 102, 3, 2], ⟨136, false, (181747/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 4,9, false⟩, [87, 97, 69, 103, 26, 13], ⟨469, true, (15527/125000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, false⟩, [69, 96, 39, 104, 87, 103], ⟨69, false, (573907/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,8, true⟩, [70, 97, 40, 105, 42, 14], ⟨468, true, (94101/1000000)⟩⟩]
def state79 : List Endpoint := [⟨468, true, (94101/1000000)⟩, ⟨69, false, (573907/1000000)⟩, ⟨469, true, (15527/125000)⟩, ⟨136, false, (181747/500000)⟩, ⟨345, false, (452229/1000000)⟩, ⟨145, false, (5609/10000)⟩, ⟨134, false, (558663/1000000)⟩, ⟨13, true, (92579/200000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [89, 2, 38, 106, 107, 101, 62], ⟨368, true, (4053/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 0,8, true⟩, [88, 94, 106, 59, 28, 87], ⟨78, false, (329609/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [89, 95, 107, 60, 113, 27, 55], ⟨257, true, (223193/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [90, 96, 108, 61, 111, 23, 55], ⟨357, true, (296159/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [91, 97, 109, 62, 12, 55, 49], ⟨367, true, (185287/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [92, 98, 110, 63, 34, 21], ⟨479, true, (21581/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [93, 99, 111, 64, 54, 18, 83], ⟨578, true, (352391/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [94, 100, 112, 65, 47, 46, 99], ⟨678, true, (32957/200000)⟩⟩]
def state80 : List Endpoint := [⟨678, true, (32957/200000)⟩, ⟨578, true, (352391/1000000)⟩, ⟨479, true, (21581/100000)⟩, ⟨367, true, (185287/1000000)⟩, ⟨357, true, (296159/1000000)⟩, ⟨257, true, (223193/1000000)⟩, ⟨78, false, (329609/500000)⟩, ⟨368, true, (4053/40000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def kept81 : List Endpoint := [⟨678, true, (32957/200000)⟩, ⟨578, true, (352391/1000000)⟩, ⟨479, true, (21581/100000)⟩, ⟨367, true, (185287/1000000)⟩, ⟨357, true, (296159/1000000)⟩, ⟨257, true, (223193/1000000)⟩, ⟨78, false, (329609/500000)⟩, ⟨368, true, (4053/40000)⟩, ⟨468, true, (94101/1000000)⟩, ⟨69, false, (573907/1000000)⟩, ⟨136, false, (181747/500000)⟩, ⟨345, false, (452229/1000000)⟩, ⟨145, false, (5609/10000)⟩, ⟨134, false, (558663/1000000)⟩, ⟨13, true, (92579/200000)⟩, ⟨128, true, (353277/1000000)⟩, ⟨189, true, (495303/1000000)⟩, ⟨169, true, (41953/125000)⟩, ⟨158, true, (611777/1000000)⟩, ⟨156, true, (15357/40000)⟩, ⟨489, true, (306769/1000000)⟩, ⟨149, true, (396427/1000000)⟩, ⟨148, true, (13291/31250)⟩, ⟨145, true, (441337/1000000)⟩, ⟨135, true, (547771/1000000)⟩, ⟨349, false, (626131/1000000)⟩, ⟨349, true, (89623/250000)⟩, ⟨134, true, (4391/10000)⟩, ⟨129, true, (73477/200000)⟩, ⟨125, true, (234309/500000)⟩, ⟨19, true, (89547/250000)⟩, ⟨18, false, (11569/15625)⟩, ⟨15, true, (92579/200000)⟩, ⟨47, true, (487181/1000000)⟩, ⟨123, true, (73983/250000)⟩, ⟨36, false, (451311/1000000)⟩, ⟨489, false, (308881/500000)⟩, ⟨89, true, (629349/1000000)⟩, ⟨379, true, (209949/1000000)⟩, ⟨378, false, (148431/500000)⟩, ⟨69, true, (198091/500000)⟩, ⟨168, true, (238671/1000000)⟩, ⟨68, true, (28187/100000)⟩, ⟨48, true, (141707/500000)⟩, ⟨369, true, (36341/250000)⟩, ⟨57, true, (197707/1000000)⟩, ⟨457, true, (255337/1000000)⟩, ⟨136, true, (2531/10000)⟩, ⟨17, true, (43047/250000)⟩, ⟨234, true, (40273/250000)⟩, ⟨124, true, (134521/250000)⟩, ⟨14, true, (304319/500000)⟩, ⟨589, true, (1/5)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked81 : references state80 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 51, 53, 55, 58, 59, 66, 71, 73, 75, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 119, 120, 121] = some kept81 := by decide +kernel

def steps81 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [61, 67, 79, 48, 40, 17], ⟨679, true, (15703/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [62, 68, 80, 49, 38, 17], ⟨789, true, (241327/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [15, 76, 49, 78, 28, 23], ⟨469, true, (12567/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [28, 0, 47, 79, 17, 54, 33], ⟨16, true, (109337/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,2, false⟩, [16, 75, 77, 50, 89, 88, 87], ⟨27, true, (1443/12500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,4, true⟩, [17, 76, 78, 51, 70, 69], ⟨47, false, (19303/31250)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [18, 77, 79, 52, 57, 38], ⟨17, true, (35533/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, true⟩, [19, 78, 80, 53, 57, 36], ⟨127, true, (41729/250000)⟩⟩]
def state81 : List Endpoint := [⟨127, true, (41729/250000)⟩, ⟨17, true, (35533/200000)⟩, ⟨47, false, (19303/31250)⟩, ⟨27, true, (1443/12500)⟩, ⟨16, true, (109337/250000)⟩, ⟨469, true, (12567/100000)⟩, ⟨789, true, (241327/1000000)⟩, ⟨679, true, (15703/100000)⟩] ++ kept81
theorem checked81 : replayWithCorners facts clauses kept81 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [20, 79, 81, 54, 19, 21], ⟨347, false, (448387/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [21, 80, 82, 55, 36, 33], ⟨137, true, (40907/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [22, 81, 83, 56, 32, 28], ⟨178, true, (85977/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [23, 82, 84, 57, 31, 63, 66], ⟨789, false, (75433/200000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [48, 78, 9, 20, 62, 27, 40], ⟨126, true, (383247/1000000)⟩⟩, ⟨.polynomial 87, [27, 67], ⟨37, true, (398443/1000000)⟩⟩, ⟨.polynomial 43, [94, 10, 88], ⟨14, true, (155837/250000)⟩⟩, ⟨.polynomial 88, [95, 55, 12], ⟨49, true, (153713/250000)⟩⟩]
def state82 : List Endpoint := [⟨49, true, (153713/250000)⟩, ⟨14, true, (155837/250000)⟩, ⟨37, true, (398443/1000000)⟩, ⟨126, true, (383247/1000000)⟩, ⟨789, false, (75433/200000)⟩, ⟨178, true, (85977/500000)⟩, ⟨137, true, (40907/250000)⟩, ⟨347, false, (448387/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def steps83 : List Step := [⟨.polynomial 45, [61, 9, 87], ⟨15, true, (117093/250000)⟩⟩, ⟨.polynomial 0, [10, 96, 84], ⟨19, true, (72733/200000)⟩⟩, ⟨.polynomial 113, [95, 5, 92], ⟨124, true, (569247/1000000)⟩⟩, ⟨.polynomial 48, [24, 11, 90], ⟨125, true, (483109/1000000)⟩⟩, ⟨.polynomial 124, [96, 23, 92], ⟨347, true, (371287/1000000)⟩⟩, ⟨.polynomial 89, [97, 65, 18], ⟨349, true, (182017/500000)⟩⟩, ⟨.polynomial 50, [26, 12, 93], ⟨135, true, (552787/1000000)⟩⟩, ⟨.polynomial 51, [13, 61, 90], ⟨139, true, (466577/1000000)⟩⟩]
def state83 : List Endpoint := [⟨139, true, (466577/1000000)⟩, ⟨135, true, (552787/1000000)⟩, ⟨349, true, (182017/500000)⟩, ⟨347, true, (371287/1000000)⟩, ⟨125, true, (483109/1000000)⟩, ⟨124, true, (569247/1000000)⟩, ⟨19, true, (72733/200000)⟩, ⟨15, true, (117093/250000)⟩] ++ state82
theorem checked83 : replayWithCorners facts clauses state82 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 146, [98, 32, 65], ⟨148, true, (106443/250000)⟩⟩, ⟨.polynomial 52, [98, 27, 92], ⟨149, true, (40181/100000)⟩⟩, ⟨.polynomial 53, [98, 34, 26], ⟨478, true, (175943/500000)⟩⟩, ⟨.polynomial 90, [35, 24, 93], ⟨489, true, (312771/1000000)⟩⟩, ⟨.polynomial 55, [99, 29, 17], ⟨158, true, (123469/200000)⟩⟩, ⟨.polynomial 56, [97, 96, 28], ⟨169, true, (34303/100000)⟩⟩, ⟨.polynomial 57, [19, 97, 28], ⟨189, true, (506281/1000000)⟩⟩, ⟨.polynomial 91, [116, 13, 114, 15, 95], ⟨29, true, (2399/15625)⟩⟩]
def state84 : List Endpoint := [⟨29, true, (2399/15625)⟩, ⟨189, true, (506281/1000000)⟩, ⟨169, true, (34303/100000)⟩, ⟨158, true, (123469/200000)⟩, ⟨489, true, (312771/1000000)⟩, ⟨478, true, (175943/500000)⟩, ⟨149, true, (40181/100000)⟩, ⟨148, true, (106443/250000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def kept85 : List Endpoint := [⟨29, true, (2399/15625)⟩, ⟨189, true, (506281/1000000)⟩, ⟨169, true, (34303/100000)⟩, ⟨158, true, (123469/200000)⟩, ⟨489, true, (312771/1000000)⟩, ⟨478, true, (175943/500000)⟩, ⟨149, true, (40181/100000)⟩, ⟨148, true, (106443/250000)⟩, ⟨139, true, (466577/1000000)⟩, ⟨135, true, (552787/1000000)⟩, ⟨349, true, (182017/500000)⟩, ⟨347, true, (371287/1000000)⟩, ⟨125, true, (483109/1000000)⟩, ⟨124, true, (569247/1000000)⟩, ⟨19, true, (72733/200000)⟩, ⟨15, true, (117093/250000)⟩, ⟨14, true, (155837/250000)⟩, ⟨37, true, (398443/1000000)⟩, ⟨789, false, (75433/200000)⟩, ⟨137, true, (40907/250000)⟩, ⟨347, false, (448387/1000000)⟩, ⟨47, false, (19303/31250)⟩, ⟨27, true, (1443/12500)⟩, ⟨16, true, (109337/250000)⟩, ⟨678, true, (32957/200000)⟩, ⟨367, true, (185287/1000000)⟩, ⟨78, false, (329609/500000)⟩, ⟨368, true, (4053/40000)⟩, ⟨69, false, (573907/1000000)⟩, ⟨136, false, (181747/500000)⟩, ⟨145, false, (5609/10000)⟩, ⟨134, false, (558663/1000000)⟩, ⟨13, true, (92579/200000)⟩, ⟨156, true, (15357/40000)⟩, ⟨145, true, (441337/1000000)⟩, ⟨134, true, (4391/10000)⟩, ⟨18, false, (11569/15625)⟩, ⟨47, true, (487181/1000000)⟩, ⟨123, true, (73983/250000)⟩, ⟨36, false, (451311/1000000)⟩, ⟨89, true, (629349/1000000)⟩, ⟨378, false, (148431/500000)⟩, ⟨69, true, (198091/500000)⟩, ⟨68, true, (28187/100000)⟩, ⟨48, true, (141707/500000)⟩, ⟨369, true, (36341/250000)⟩, ⟨136, true, (2531/10000)⟩, ⟨234, true, (40273/250000)⟩, ⟨589, true, (1/5)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨28, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked85 : references state84 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 26, 27, 28, 32, 35, 38, 39, 41, 42, 44, 45, 46, 51, 55, 59, 63, 65, 66, 67, 69, 71, 72, 74, 75, 76, 79, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 110, 111, 112, 113, 114, 115, 117, 118] = some kept85 := by decide +kernel

def steps85 : List Step := [⟨.polynomial 147, [32, 44, 74, 16, 36], ⟨34, true, (255481/1000000)⟩⟩, ⟨.polynomial 148, [33, 44, 75, 24, 37], ⟨36, true, (231153/1000000)⟩⟩, ⟨.polynomial 149, [1, 10, 34, 12, 33], ⟨39, true, (514999/1000000)⟩⟩, ⟨.polynomial 137, [35, 30, 77, 49, 42], ⟨138, true, (156081/1000000)⟩⟩, ⟨.polynomial 138, [51, 23, 42, 15, 35], ⟨237, true, (121929/500000)⟩⟩, ⟨.polynomial 125, [0, 75, 76, 16, 46], ⟨234, true, (19271/100000)⟩⟩, ⟨.polynomial 92, [2, 51, 14, 33, 35], ⟨389, true, (192477/1000000)⟩⟩, ⟨.polynomial 150, [66, 38, 6, 13, 23], ⟨349, false, (11751/20000)⟩⟩]
def state85 : List Endpoint := [⟨349, false, (11751/20000)⟩, ⟨389, true, (192477/1000000)⟩, ⟨234, true, (19271/100000)⟩, ⟨237, true, (121929/500000)⟩, ⟨138, true, (156081/1000000)⟩, ⟨39, true, (514999/1000000)⟩, ⟨36, true, (231153/1000000)⟩, ⟨34, true, (255481/1000000)⟩] ++ kept85
theorem checked85 : replayWithCorners facts clauses kept85 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.polynomial 151, [7, 75, 81, 19, 29], ⟨346, true, (18873/200000)⟩⟩, ⟨.polynomial 4, [8, 14, 46, 79, 29], ⟨48, true, (301543/1000000)⟩⟩, ⟨.polynomial 139, [83, 15, 0, 77, 31], ⟨468, true, (98379/1000000)⟩⟩, ⟨.polynomial 152, [5, 18, 24, 81, 42], ⟨248, true, (241631/1000000)⟩⟩, ⟨.polynomial 93, [3, 18, 22, 81, 43], ⟨469, true, (12847/100000)⟩⟩, ⟨.polynomial 126, [45, 20, 29, 9, 44], ⟨18, true, (526937/1000000)⟩⟩, ⟨.polynomial 59, [30, 80, 29, 82, 44], ⟨17, true, (45253/250000)⟩⟩, ⟨.polynomial 5, [28, 81, 27, 83, 45], ⟨127, true, (34897/200000)⟩⟩]
def state86 : List Endpoint := [⟨127, true, (34897/200000)⟩, ⟨17, true, (45253/250000)⟩, ⟨18, true, (526937/1000000)⟩, ⟨469, true, (12847/100000)⟩, ⟨248, true, (241631/1000000)⟩, ⟨468, true, (98379/1000000)⟩, ⟨48, true, (301543/1000000)⟩, ⟨346, true, (18873/200000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.polynomial 140, [33, 84, 1, 27, 37], ⟨137, true, (21099/125000)⟩⟩, ⟨.polynomial 127, [91, 18, 3, 10, 73], ⟨138, true, (169433/1000000)⟩⟩, ⟨.polynomial 128, [90, 66, 58, 82, 36], ⟨59, true, (204497/1000000)⟩⟩, ⟨.polynomial 96, [61, 81, 91, 21, 76], ⟨679, true, (158619/1000000)⟩⟩, ⟨.polynomial 129, [28, 81, 13, 22, 71], ⟨369, true, (6343/40000)⟩⟩, ⟨.polynomial 65, [23, 20, 0, 37, 29, 94, 50], ⟨49, true, (79051/125000)⟩⟩, ⟨.polynomial 65, [51, 81, 1, 38, 30, 95, 24], ⟨34, false, (474747/1000000)⟩⟩, ⟨.polynomial 66, [84, 39, 24, 96, 25, 13, 82], ⟨168, true, (49681/200000)⟩⟩]
def state87 : List Endpoint := [⟨168, true, (49681/200000)⟩, ⟨34, false, (474747/1000000)⟩, ⟨49, true, (79051/125000)⟩, ⟨369, true, (6343/40000)⟩, ⟨679, true, (158619/1000000)⟩, ⟨59, true, (204497/1000000)⟩, ⟨138, true, (169433/1000000)⟩, ⟨137, true, (21099/125000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def steps88 : List Step := [⟨.polynomial 153, [26, 98, 3, 10, 32, 67, 80], ⟨136, true, (11271/40000)⟩⟩, ⟨.polynomial 153, [54, 81, 27, 99, 4, 11, 33], ⟨68, false, (435383/1000000)⟩⟩, ⟨.polynomial 99, [60, 98, 92, 4, 94, 7, 83], ⟨457, true, (68571/250000)⟩⟩, ⟨.polynomial 68, [62, 102, 43, 98, 59, 15, 4], ⟨128, true, (17749/40000)⟩⟩, ⟨.polynomial 100, [65, 10, 33, 60, 18, 11, 54], ⟨134, true, (89903/200000)⟩⟩, ⟨.polynomial 101, [19, 37, 33, 61, 7, 11, 60], ⟨89, true, (87849/125000)⟩⟩, ⟨.polynomial 154, [15, 23, 92, 104, 102, 12, 87], ⟨378, true, (1367/10000)⟩⟩, ⟨.polynomial 70, [95, 47, 103, 65, 12, 99, 84], ⟨57, true, (51267/250000)⟩⟩]
def state88 : List Endpoint := [⟨57, true, (51267/250000)⟩, ⟨378, true, (1367/10000)⟩, ⟨89, true, (87849/125000)⟩, ⟨134, true, (89903/200000)⟩, ⟨128, true, (17749/40000)⟩, ⟨457, true, (68571/250000)⟩, ⟨68, false, (435383/1000000)⟩, ⟨136, true, (11271/40000)⟩] ++ state87
theorem checked88 : replayWithCorners facts clauses state87 steps88 = some state88 := by
  decide +kernel

def kept89 : List Endpoint := [⟨57, true, (51267/250000)⟩, ⟨378, true, (1367/10000)⟩, ⟨89, true, (87849/125000)⟩, ⟨134, true, (89903/200000)⟩, ⟨128, true, (17749/40000)⟩, ⟨457, true, (68571/250000)⟩, ⟨68, false, (435383/1000000)⟩, ⟨136, true, (11271/40000)⟩, ⟨168, true, (49681/200000)⟩, ⟨49, true, (79051/125000)⟩, ⟨679, true, (158619/1000000)⟩, ⟨59, true, (204497/1000000)⟩, ⟨138, true, (169433/1000000)⟩, ⟨127, true, (34897/200000)⟩, ⟨17, true, (45253/250000)⟩, ⟨18, true, (526937/1000000)⟩, ⟨469, true, (12847/100000)⟩, ⟨468, true, (98379/1000000)⟩, ⟨349, false, (11751/20000)⟩, ⟨389, true, (192477/1000000)⟩, ⟨39, true, (514999/1000000)⟩, ⟨36, true, (231153/1000000)⟩, ⟨34, true, (255481/1000000)⟩, ⟨29, true, (2399/15625)⟩, ⟨189, true, (506281/1000000)⟩, ⟨169, true, (34303/100000)⟩, ⟨158, true, (123469/200000)⟩, ⟨478, true, (175943/500000)⟩, ⟨149, true, (40181/100000)⟩, ⟨135, true, (552787/1000000)⟩, ⟨124, true, (569247/1000000)⟩, ⟨19, true, (72733/200000)⟩, ⟨14, true, (155837/250000)⟩, ⟨347, false, (448387/1000000)⟩, ⟨47, false, (19303/31250)⟩, ⟨27, true, (1443/12500)⟩, ⟨16, true, (109337/250000)⟩, ⟨678, true, (32957/200000)⟩, ⟨367, true, (185287/1000000)⟩, ⟨78, false, (329609/500000)⟩, ⟨368, true, (4053/40000)⟩, ⟨69, false, (573907/1000000)⟩, ⟨136, false, (181747/500000)⟩, ⟨134, false, (558663/1000000)⟩, ⟨13, true, (92579/200000)⟩, ⟨156, true, (15357/40000)⟩, ⟨145, true, (441337/1000000)⟩, ⟨18, false, (11569/15625)⟩, ⟨47, true, (487181/1000000)⟩, ⟨68, true, (28187/100000)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked89 : references state88 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 16, 17, 18, 19, 21, 24, 25, 29, 30, 31, 32, 33, 34, 35, 37, 38, 41, 45, 46, 48, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 75, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110] = some kept89 := by decide +kernel

def steps89 : List Step := [⟨.polynomial 155, [44, 17, 12, 73, 74, 69, 47], ⟨346, true, (94467/1000000)⟩⟩, ⟨.polynomial 156, [49, 66, 73, 47, 10, 67, 59], ⟨479, true, (13747/62500)⟩⟩, ⟨.polynomial 130, [42, 67, 63, 31, 21, 47, 55], ⟨369, true, (160519/1000000)⟩⟩, ⟨.polynomial 141, [25, 69, 6, 3, 47, 8, 63], ⟨357, true, (80647/250000)⟩⟩, ⟨.polynomial 142, [26, 12, 74, 40, 78, 73, 46], ⟨48, true, (7757/25000)⟩⟩, ⟨.polynomial 157, [26, 67, 2, 19, 25, 68, 46], ⟨137, true, (171539/1000000)⟩⟩, ⟨.polynomial 143, [55, 68, 67, 20, 8, 69, 47], ⟨178, true, (94447/500000)⟩⟩, ⟨.polynomial 158, [71, 22, 79, 33, 18, 0, 59], ⟨57, true, (52553/250000)⟩⟩]
def state89 : List Endpoint := [⟨57, true, (52553/250000)⟩, ⟨178, true, (94447/500000)⟩, ⟨137, true, (171539/1000000)⟩, ⟨48, true, (7757/25000)⟩, ⟨357, true, (80647/250000)⟩, ⟨369, true, (160519/1000000)⟩, ⟨479, true, (13747/62500)⟩, ⟨346, true, (94467/1000000)⟩] ++ kept89
theorem checked89 : replayWithCorners facts clauses kept89 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 104, [30, 71, 40, 46, 52, 75, 51], ⟨67, true, (326327/1000000)⟩⟩, ⟨.polynomial 159, [83, 19, 28, 0, 29, 46, 65], ⟨367, true, (185313/1000000)⟩⟩, ⟨.polynomial 71, [32, 18, 42, 50, 54, 27, 53], ⟨68, true, (308169/1000000)⟩⟩, ⟨.polynomial 71, [54, 17, 33, 19, 55, 28, 43], ⟨368, false, (107669/500000)⟩⟩, ⟨.polynomial 72, [44, 73, 40, 1, 43, 29, 71], ⟨168, true, (259223/1000000)⟩⟩, ⟨.polynomial 73, [35, 38, 45, 10, 57, 29, 56], ⟨69, true, (221211/500000)⟩⟩, ⟨.polynomial 121, [36, 7, 46, 15, 58, 41, 53], ⟨134, true, (224779/500000)⟩⟩, ⟨.polynomial 118, [91, 77, 45, 87, 90, 13, 75], ⟨279, true, (29329/250000)⟩⟩]
def state90 : List Endpoint := [⟨279, true, (29329/250000)⟩, ⟨134, true, (224779/500000)⟩, ⟨69, true, (221211/500000)⟩, ⟨168, true, (259223/1000000)⟩, ⟨368, false, (107669/500000)⟩, ⟨68, true, (308169/1000000)⟩, ⟨367, true, (185313/1000000)⟩, ⟨67, true, (326327/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def steps91 : List Step := [⟨.polynomial 131, [38, 78, 1, 88, 60, 14, 76], ⟨379, true, (55573/250000)⟩⟩, ⟨.polynomial 76, [60, 73, 39, 41, 49, 36, 61], ⟨489, false, (51921/100000)⟩⟩, ⟨.polynomial 144, [60, 74, 62, 79, 54, 37, 42], ⟨36, false, (75599/200000)⟩⟩, ⟨.polynomial 23, [92, 5, 35], ⟨49, true, (165973/250000)⟩⟩, ⟨.polynomial 24, [12, 34, 86], ⟨15, true, (7566/15625)⟩⟩, ⟨.polynomial 132, [72, 60, 14], ⟨18, false, (717731/1000000)⟩⟩, ⟨.polynomial 78, [36, 94, 84], ⟨19, true, (91753/250000)⟩⟩, ⟨.polynomial 109, [36, 7, 85], ⟨129, true, (384801/1000000)⟩⟩]
def state91 : List Endpoint := [⟨129, true, (384801/1000000)⟩, ⟨19, true, (91753/250000)⟩, ⟨18, false, (717731/1000000)⟩, ⟨15, true, (7566/15625)⟩, ⟨49, true, (165973/250000)⟩, ⟨36, false, (75599/200000)⟩, ⟨489, false, (51921/100000)⟩, ⟨379, true, (55573/250000)⟩] ++ state90
theorem checked91 : replayWithCorners facts clauses state90 steps91 = some state91 := by
  decide +kernel

def kept92 : List Endpoint := [⟨129, true, (384801/1000000)⟩, ⟨19, true, (91753/250000)⟩, ⟨18, false, (717731/1000000)⟩, ⟨15, true, (7566/15625)⟩, ⟨49, true, (165973/250000)⟩, ⟨36, false, (75599/200000)⟩, ⟨489, false, (51921/100000)⟩, ⟨379, true, (55573/250000)⟩, ⟨279, true, (29329/250000)⟩, ⟨69, true, (221211/500000)⟩, ⟨168, true, (259223/1000000)⟩, ⟨368, false, (107669/500000)⟩, ⟨68, true, (308169/1000000)⟩, ⟨367, true, (185313/1000000)⟩, ⟨67, true, (326327/1000000)⟩, ⟨137, true, (171539/1000000)⟩, ⟨48, true, (7757/25000)⟩, ⟨357, true, (80647/250000)⟩, ⟨369, true, (160519/1000000)⟩, ⟨479, true, (13747/62500)⟩, ⟨346, true, (94467/1000000)⟩, ⟨128, true, (17749/40000)⟩, ⟨457, true, (68571/250000)⟩, ⟨136, true, (11271/40000)⟩, ⟨679, true, (158619/1000000)⟩, ⟨138, true, (169433/1000000)⟩, ⟨17, true, (45253/250000)⟩, ⟨469, true, (12847/100000)⟩, ⟨468, true, (98379/1000000)⟩, ⟨349, false, (11751/20000)⟩, ⟨389, true, (192477/1000000)⟩, ⟨34, true, (255481/1000000)⟩, ⟨29, true, (2399/15625)⟩, ⟨124, true, (569247/1000000)⟩, ⟨14, true, (155837/250000)⟩, ⟨347, false, (448387/1000000)⟩, ⟨47, false, (19303/31250)⟩, ⟨27, true, (1443/12500)⟩, ⟨16, true, (109337/250000)⟩, ⟨678, true, (32957/200000)⟩, ⟨458, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨249, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked92 : references state91 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 28, 29, 31, 34, 36, 38, 40, 41, 42, 43, 46, 47, 54, 56, 57, 58, 59, 60, 61, 74, 76, 77, 78, 79, 81, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101] = some kept92 := by decide +kernel

def steps92 : List Step := [⟨.polynomial 133, [20, 23, 54], ⟨134, true, (234621/500000)⟩⟩, ⟨.polynomial 160, [21, 14, 53], ⟨347, true, (18639/50000)⟩⟩, ⟨.polynomial 26, [22, 20, 29], ⟨349, true, (11983/31250)⟩⟩, ⟨.polynomial 27, [20, 18, 54], ⟨135, true, (587127/1000000)⟩⟩, ⟨.polynomial 28, [26, 57, 55], ⟨145, true, (115071/250000)⟩⟩, ⟨.polynomial 81, [0, 45, 47], ⟨148, false, (314023/500000)⟩⟩, ⟨.polynomial 30, [59, 25, 55], ⟨149, true, (6343/15625)⟩⟩, ⟨.polynomial 145, [59, 35, 46], ⟨478, true, (89041/250000)⟩⟩]
def state92 : List Endpoint := [⟨478, true, (89041/250000)⟩, ⟨149, true, (6343/15625)⟩, ⟨148, false, (314023/500000)⟩, ⟨145, true, (115071/250000)⟩, ⟨135, true, (587127/1000000)⟩, ⟨349, true, (11983/31250)⟩, ⟨347, true, (18639/50000)⟩, ⟨134, true, (234621/500000)⟩] ++ kept92
theorem checked92 : replayWithCorners facts clauses kept92 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 111, [58, 57, 32], ⟨169, true, (344619/1000000)⟩⟩, ⟨.polynomial 161, [21, 20], ⟨36, true, (2433/10000)⟩⟩, ⟨.polynomial 36, [13], ⟨13, true, (7566/15625)⟩⟩, ⟨.polynomial 37, [6], ⟨134, false, (134929/250000)⟩⟩, ⟨.polynomial 37, [11], ⟨145, false, (265379/500000)⟩⟩, ⟨.polynomial 38, [9], ⟨345, false, (412873/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 6, 3,1, false⟩, [61, 68, 52, 72, 3, 2], ⟨136, false, (346593/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 0,9, false⟩, [51, 67, 29, 73, 61, 72], ⟨69, false, (57259/100000)⟩⟩]
def state93 : List Endpoint := [⟨69, false, (57259/100000)⟩, ⟨136, false, (346593/1000000)⟩, ⟨345, false, (412873/1000000)⟩, ⟨145, false, (265379/500000)⟩, ⟨134, false, (134929/250000)⟩, ⟨13, true, (7566/15625)⟩, ⟨36, true, (2433/10000)⟩, ⟨169, true, (344619/1000000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,4,7), 6, 2,9, false⟩, [52, 68, 30, 74, 48, 59, 24], ⟨269, false, (285893/500000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 3,4, false⟩, [53, 69, 31, 75, 48, 15], ⟨346, true, (9459/100000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,8, true⟩, [54, 70, 32, 76, 34, 10], ⟨468, true, (100339/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,7), 6, 4,9, false⟩, [55, 71, 33, 77, 23, 38], ⟨469, true, (133071/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,9), 6, 3,8, false⟩, [66, 0, 29, 78, 79, 75, 50], ⟨368, true, (52011/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [66, 70, 78, 47, 11, 44, 39], ⟨367, true, (204301/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [67, 71, 79, 48, 81, 47, 52], ⟨378, true, (150947/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [68, 72, 80, 49, 35, 33, 71], ⟨678, true, (87419/500000)⟩⟩]
def state94 : List Endpoint := [⟨678, true, (87419/500000)⟩, ⟨378, true, (150947/1000000)⟩, ⟨367, true, (204301/1000000)⟩, ⟨368, true, (52011/500000)⟩, ⟨469, true, (133071/1000000)⟩, ⟨468, true, (100339/1000000)⟩, ⟨346, true, (9459/100000)⟩, ⟨269, false, (285893/500000)⟩] ++ state93
theorem checked94 : replayWithCorners facts clauses state93 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [69, 73, 81, 50, 33, 15], ⟨679, true, (84441/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [13, 79, 48, 7, 22, 18], ⟨469, true, (137221/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,2, false⟩, [61, 78, 4, 8, 87, 86, 63], ⟨26, true, (64283/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [56, 1, 45, 9, 16, 61, 28], ⟨16, true, (464417/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [15, 79, 81, 50, 62, 31], ⟨17, true, (194069/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [16, 80, 82, 51, 15, 17], ⟨347, false, (422921/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [17, 81, 83, 52, 29, 26], ⟨137, true, (92549/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [18, 82, 84, 53, 71, 25], ⟨478, false, (451583/1000000)⟩⟩]
def state95 : List Endpoint := [⟨478, false, (451583/1000000)⟩, ⟨137, true, (92549/500000)⟩, ⟨347, false, (422921/1000000)⟩, ⟨17, true, (194069/1000000)⟩, ⟨16, true, (464417/1000000)⟩, ⟨26, true, (64283/500000)⟩, ⟨469, true, (137221/1000000)⟩, ⟨679, true, (84441/500000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def kept96 : List Endpoint := [⟨478, false, (451583/1000000)⟩, ⟨137, true, (92549/500000)⟩, ⟨347, false, (422921/1000000)⟩, ⟨17, true, (194069/1000000)⟩, ⟨16, true, (464417/1000000)⟩, ⟨26, true, (64283/500000)⟩, ⟨469, true, (137221/1000000)⟩, ⟨679, true, (84441/500000)⟩, ⟨678, true, (87419/500000)⟩, ⟨378, true, (150947/1000000)⟩, ⟨368, true, (52011/500000)⟩, ⟨468, true, (100339/1000000)⟩, ⟨346, true, (9459/100000)⟩, ⟨269, false, (285893/500000)⟩, ⟨69, false, (57259/100000)⟩, ⟨136, false, (346593/1000000)⟩, ⟨134, false, (134929/250000)⟩, ⟨13, true, (7566/15625)⟩, ⟨347, true, (18639/50000)⟩, ⟨134, true, (234621/500000)⟩, ⟨129, true, (384801/1000000)⟩, ⟨18, false, (717731/1000000)⟩, ⟨36, false, (75599/200000)⟩, ⟨489, false, (51921/100000)⟩, ⟨379, true, (55573/250000)⟩, ⟨69, true, (221211/500000)⟩, ⟨168, true, (259223/1000000)⟩, ⟨68, true, (308169/1000000)⟩, ⟨48, true, (7757/25000)⟩, ⟨128, true, (17749/40000)⟩, ⟨138, true, (169433/1000000)⟩, ⟨389, true, (192477/1000000)⟩, ⟨124, true, (569247/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked96 : references state95 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 20, 21, 30, 31, 32, 34, 37, 38, 39, 41, 42, 44, 48, 53, 57, 62, 65, 73, 76, 79, 80, 81, 82, 84, 86, 88, 89, 90, 91, 93] = some kept96 := by decide +kernel

def steps96 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 8, 11, 39, 19, 1, 30], ⟨136, true, (288989/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 2,1, true⟩, [24, 37, 7, 12, 33, 30, 21], ⟨126, true, (433411/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [25, 38, 8, 13, 20, 11, 26], ⟨367, true, (51117/250000)⟩⟩, ⟨.polynomial 43, [46, 7, 43], ⟨14, true, (650417/1000000)⟩⟩, ⟨.polynomial 88, [47, 29, 10], ⟨49, true, (672643/1000000)⟩⟩, ⟨.polynomial 0, [8, 47, 42], ⟨19, true, (380069/1000000)⟩⟩, ⟨.polynomial 124, [8, 18, 45], ⟨367, false, (235331/1000000)⟩⟩, ⟨.polynomial 146, [47, 18, 33], ⟨148, true, (226281/500000)⟩⟩]
def state96 : List Endpoint := [⟨148, true, (226281/500000)⟩, ⟨367, false, (235331/1000000)⟩, ⟨19, true, (380069/1000000)⟩, ⟨49, true, (672643/1000000)⟩, ⟨14, true, (650417/1000000)⟩, ⟨367, true, (51117/250000)⟩, ⟨126, true, (433411/1000000)⟩, ⟨136, true, (288989/1000000)⟩] ++ kept96
theorem checked96 : replayWithCorners facts clauses kept96 steps96 = some state96 := by
  decide +kernel

def steps97 : List Step := [⟨.polynomial 56, [46, 45, 15], ⟨169, true, (177441/500000)⟩⟩, ⟨.polynomial 162, [54, 36, 14, 53, 31], ⟨28, true, (26863/250000)⟩⟩, ⟨.polynomial 147, [27, 38, 54, 6, 31], ⟨34, true, (293611/1000000)⟩⟩, ⟨.polynomial 163, [0, 5, 28, 6, 46], ⟨39, true, (116151/200000)⟩⟩, ⟨.polynomial 148, [29, 39, 56, 16, 33], ⟨36, true, (53617/200000)⟩⟩, ⟨.polynomial 164, [58, 44, 1, 54, 47], ⟨38, true, (191/2000)⟩⟩, ⟨.polynomial 137, [31, 24, 0, 13, 36], ⟨138, true, (51567/250000)⟩⟩, ⟨.polynomial 126, [32, 7, 11, 0, 31], ⟨18, true, (327303/500000)⟩⟩]
def state97 : List Endpoint := [⟨18, true, (327303/500000)⟩, ⟨138, true, (51567/250000)⟩, ⟨38, true, (191/2000)⟩, ⟨36, true, (53617/200000)⟩, ⟨39, true, (116151/200000)⟩, ⟨34, true, (293611/1000000)⟩, ⟨28, true, (26863/250000)⟩, ⟨169, true, (177441/500000)⟩] ++ state96
theorem checked97 : replayWithCorners facts clauses state96 steps97 = some state97 := by
  decide +kernel

def kept98 : List Endpoint := [⟨18, true, (327303/500000)⟩, ⟨138, true, (51567/250000)⟩, ⟨36, true, (53617/200000)⟩, ⟨28, true, (26863/250000)⟩, ⟨169, true, (177441/500000)⟩, ⟨148, true, (226281/500000)⟩, ⟨367, false, (235331/1000000)⟩, ⟨19, true, (380069/1000000)⟩, ⟨14, true, (650417/1000000)⟩, ⟨367, true, (51117/250000)⟩, ⟨126, true, (433411/1000000)⟩, ⟨16, true, (464417/1000000)⟩, ⟨678, true, (87419/500000)⟩, ⟨368, true, (52011/500000)⟩, ⟨269, false, (285893/500000)⟩, ⟨69, false, (57259/100000)⟩, ⟨136, false, (346593/1000000)⟩, ⟨134, false, (134929/250000)⟩, ⟨13, true, (7566/15625)⟩, ⟨18, false, (717731/1000000)⟩, ⟨168, true, (259223/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩]
theorem retainChecked98 : references state97 [0, 1, 3, 6, 7, 8, 9, 10, 12, 13, 14, 20, 24, 26, 29, 30, 31, 32, 33, 37, 42, 49, 52, 54, 57] = some kept98 := by decide +kernel

def steps98 : List Step := [⟨.polynomial 126, [19, 17, 18, 5, 8], ⟨138, false, (258649/1000000)⟩⟩, ⟨.polynomial 165, [19, 21, 12, 2, 20], ⟨136, true, (61671/200000)⟩⟩, ⟨.polynomial 165, [21, 18, 13, 3, 20], ⟨168, false, (3159/10000)⟩⟩, ⟨.polynomial 166, [3, 7, 10, 23, 24], ⟨16, true, (59933/125000)⟩⟩, ⟨.polynomial 167, [6, 27, 0, 13, 20], ⟨67, true, (354787/1000000)⟩⟩, ⟨.polynomial 168, [20, 21, 7, 9, 1], ⟨369, false, (43097/200000)⟩⟩, ⟨.polynomial 169, [8, 18, 1, 19, 12], ⟨68, true, (88999/250000)⟩⟩, ⟨.polynomial 170, [22, 4, 3, 29, 11], ⟨68, false, (384047/1000000)⟩⟩]
def state98 : List Endpoint := [⟨68, false, (384047/1000000)⟩, ⟨68, true, (88999/250000)⟩, ⟨369, false, (43097/200000)⟩, ⟨67, true, (354787/1000000)⟩, ⟨16, true, (59933/125000)⟩, ⟨168, false, (3159/10000)⟩, ⟨136, true, (61671/200000)⟩, ⟨138, false, (258649/1000000)⟩] ++ kept98
theorem checked98 : replayWithCorners facts clauses kept98 steps98 = some state98 := by
  decide +kernel

def steps99 : List Step := [⟨.polynomial 171, [22, 5, 18, 30, 12], ⟨268, false, (395399/1000000)⟩⟩, ⟨.polynomial 172, [7, 31, 22, 13, 3], ⟨168, true, (152197/500000)⟩⟩, ⟨.polynomial 173, [13, 23, 3, 34, 1], ⟨38, true, (14/125)⟩⟩, ⟨.polynomial 174, [0, 1, 11, 24, 10], ⟨68, true, (197537/500000)⟩⟩]
def state99 : List Endpoint := [⟨68, true, (197537/500000)⟩, ⟨38, true, (14/125)⟩, ⟨168, true, (152197/500000)⟩, ⟨268, false, (395399/1000000)⟩] ++ state98
theorem checked99 : replayWithCorners facts clauses state98 steps99 = some state99 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds true (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : False := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hAEP hAQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hstate3 := replayWithCorners_sound hs hx hr hstate2 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  have hstate8 := replayWithCorners_sound hs hx hr hstate7 checked8
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hstate21 := replayWithCorners_sound hs hx hr hstate20 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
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
  have hkept68 := retain_endpoints hstate67 retainChecked68
  have hstate68 := replayWithCorners_sound hs hx hr hkept68 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hkept76 := retain_endpoints hstate75 retainChecked76
  have hstate76 := replayWithCorners_sound hs hx hr hkept76 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hkept81 := retain_endpoints hstate80 retainChecked81
  have hstate81 := replayWithCorners_sound hs hx hr hkept81 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hstate83 := replayWithCorners_sound hs hx hr hstate82 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hkept85 := retain_endpoints hstate84 retainChecked85
  have hstate85 := replayWithCorners_sound hs hx hr hkept85 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hstate88 := replayWithCorners_sound hs hx hr hstate87 checked88
  have hkept89 := retain_endpoints hstate88 retainChecked89
  have hstate89 := replayWithCorners_sound hs hx hr hkept89 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hstate91 := replayWithCorners_sound hs hx hr hstate90 checked91
  have hkept92 := retain_endpoints hstate91 retainChecked92
  have hstate92 := replayWithCorners_sound hs hx hr hkept92 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hstate94 := replayWithCorners_sound hs hx hr hstate93 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hkept96 := retain_endpoints hstate95 retainChecked96
  have hstate96 := replayWithCorners_sound hs hx hr hkept96 checked96
  have hstate97 := replayWithCorners_sound hs hx hr hstate96 checked97
  have hkept98 := retain_endpoints hstate97 retainChecked98
  have hstate98 := replayWithCorners_sound hs hx hr hkept98 checked98
  have hstate99 := replayWithCorners_sound hs hx hr hstate98 checked99
  exact false_of_endpoints (index := areaIndex (0,6,8))
    (l := 0) (u := 4) (low := (197537/500000)) (high := (384047/1000000))
    hstate99 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmppm
