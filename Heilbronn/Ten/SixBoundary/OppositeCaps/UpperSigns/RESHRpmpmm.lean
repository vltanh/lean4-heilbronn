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

/-! The scalar contradiction of the RE/SH route rpmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rpmpmm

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (9,2,6) true, Bracket.fact (8,9,6) false, Bracket.fact (6,9,0) true, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,2,8) true, Bracket.fact (6,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  have hbox := p.coarseBox_holds hP hQ
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 3, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,8,9) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 2, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,2) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩]) ht16 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    change 0 < sarea (W 9) (W 2) (W 6)
    by_contra! hn
    have hne := p.actual_noncollinear 9 2 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (9,2,6)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (9,2,6) false) :: tb19
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,2,6) false hp,ht19⟩
    have hl := p.domain.triangle_checked (t := (2,1,9)) (sg := false) (ps := [7, 6]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 1 9 false
          [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb20 := (Bracket.fact (9,2,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht20 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht20 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (9,3,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨138, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (279/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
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
    cap_seed hs (3,1,8) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.1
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
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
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
    cost_seed p.domain hs (2,3,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,4,1,6,9⟩
def clause : Clause := [[(-1,[134, 369]), (-1,[346, 139]), (1,[349, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,8,9⟩
def clause : Clause := [[(-1,[124, 489]), (-1,[248, 149]), (1,[249, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(1,[134, 468]), (-1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,3,4,6,8⟩
def clause : Clause := [[(-1,[134, 168]), (1,[136, 148]), (-1,[138, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,4,5,8,9⟩
def clause : Clause := [[(-1,[145, 189]), (-1,[148, 159]), (1,[149, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,4,6,7,8⟩
def clause : Clause := [[(1,[146, 178]), (-1,[147, 168]), (-1,[148, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(-1,[146, 689]), (-1,[468, 169]), (1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(-1,[138, 689]), (-1,[368, 189]), (1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨8,4,1,6,7⟩
def clause : Clause := [[(-1,[148, 678]), (-1,[468, 178]), (1,[478, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨9,0,3,1,6⟩
def clause : Clause := [[(-1,[39, 169]), (-1,[19, 369]), (1,[69, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 3 4 1 6 8
def clause : Clause := [[(-1,[146, 38]), (-1,[168, 34]), (-1,[468, 13]), (1,[148, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 3 4 1 7 8
def clause : Clause := [[(-1,[147, 38]), (-1,[178, 34]), (-1,[478, 13]), (1,[148, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 0 7 2 4 1 9
def clause : Clause := [[(-1,[124, 79]), (-1,[149, 27]), (1,[129, 47]), (-1,[249, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 7 4 1 8 9
def clause : Clause := [[(-1,[148, 79]), (1,[189, 47]), (-1,[489, 17]), (-1,[149, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 9 4 1 6 7
def clause : Clause := [[(-1,[146, 79]), (-1,[167, 49]), (1,[467, 19]), (-1,[147, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 9 5 1 6 7
def clause : Clause := [[(-1,[156, 79]), (-1,[167, 59]), (1,[567, 19]), (-1,[157, 69])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 0 1 7 9
def clause : Clause := [[(-1,[17, 359]), (-1,[179, 35]), (-1,[79, 135]), (1,[19, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 9 0 3 5 1
def clause : Clause := [[(-1,[35, 169]), (1,[135, 69]), (-1,[15, 369]), (-1,[13, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 6 9 3 4 1 8
def clause : Clause := [[(-1,[134, 689]), (1,[148, 369]), (-1,[138, 469]), (-1,[348, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 7 8 3 4 1 6
def clause : Clause := [[(-1,[134, 678]), (-1,[146, 378]), (1,[136, 478]), (-1,[346, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 7 9 0 4 1 8
def clause : Clause := [[(1,[14, 789]), (-1,[148, 79]), (-1,[18, 479]), (-1,[48, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := earSupportTerms (8,1,9,5,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,4,1,8,9⟩
def clause : Clause := [[(1,[145, 589]), (-1,[458, 159]), (-1,[459, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,4,6,7⟩
def clause : Clause := [[(-1,[14, 167]), (-1,[16, 147]), (1,[17, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(-1,[145, 178]), (-1,[147, 158]), (1,[148, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨7,4,1,6,8⟩
def clause : Clause := [[(-1,[147, 678]), (1,[467, 178]), (-1,[478, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(-1,[38, 148]), (1,[48, 138]), (-1,[18, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 5 9 4 1 7 8
def clause : Clause := [[(-1,[147, 589]), (-1,[178, 459]), (-1,[478, 159]), (1,[148, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 1 8 0 4 5 6
def clause : Clause := [[(-1,[45, 168]), (-1,[456, 18]), (1,[56, 148]), (-1,[46, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 1 8 0 5 7 9
def clause : Clause := [[(1,[57, 189]), (-1,[579, 18]), (-1,[79, 158]), (-1,[59, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(-1,[34, 168]), (1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 6 9 0 3 4 1
def clause : Clause := [[(-1,[34, 169]), (1,[134, 69]), (-1,[14, 369]), (-1,[13, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 7 9 0 5 1 6
def clause : Clause := [[(1,[15, 679]), (-1,[156, 79]), (-1,[16, 579]), (-1,[56, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,1,7,8)
def clause : Clause := [[(1,[17]), (1,[78]), (-1,[18]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.supportQuad (8,4,5,9) [6] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C82

namespace C83
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,0,1,6,8⟩
def clause : Clause := [[(-1,[13, 368]), (1,[36, 138]), (-1,[38, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨4,1,7,8,9⟩
def clause : Clause := [[(-1,[147, 489]), (1,[148, 479]), (-1,[149, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,4,6,7,9⟩
def clause : Clause := [[(1,[146, 179]), (-1,[147, 169]), (-1,[149, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(-1,[36, 167]), (-1,[16, 367]), (1,[67, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(-1,[36, 678]), (-1,[67, 368]), (1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(-1,[16, 678]), (1,[67, 168]), (-1,[68, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨6,0,1,8,9⟩
def clause : Clause := [[(-1,[16, 689]), (-1,[68, 169]), (1,[69, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨6,3,4,1,7⟩
def clause : Clause := [[(-1,[346, 167]), (1,[136, 467]), (-1,[367, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(-1,[346, 168]), (1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨6,4,1,7,8⟩
def clause : Clause := [[(-1,[146, 678]), (1,[467, 168]), (-1,[468, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (1,[47, 379]), (-1,[79, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(-1,[47, 167]), (1,[17, 467]), (-1,[67, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,3,4,1,6⟩
def clause : Clause := [[(-1,[347, 167]), (1,[137, 467]), (-1,[367, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,3,4,8,9⟩
def clause : Clause := [[(1,[347, 789]), (-1,[378, 479]), (-1,[379, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,4,1,8,9⟩
def clause : Clause := [[(-1,[147, 789]), (1,[478, 179]), (-1,[479, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,0,3,1,6⟩
def clause : Clause := [[(-1,[38, 168]), (-1,[18, 368]), (1,[68, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,0,4,1,7⟩
def clause : Clause := [[(-1,[48, 178]), (-1,[18, 478]), (1,[78, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (1,[68, 478]), (-1,[78, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨8,0,6,7,9⟩
def clause : Clause := [[(-1,[68, 789]), (-1,[78, 689]), (1,[89, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨8,4,6,7,9⟩
def clause : Clause := [[(-1,[468, 789]), (-1,[478, 689]), (1,[489, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨8,1,6,7,9⟩
def clause : Clause := [[(-1,[168, 789]), (-1,[178, 689]), (1,[189, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨9,0,4,7,8⟩
def clause : Clause := [[(1,[49, 789]), (-1,[79, 489]), (-1,[89, 479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨9,0,1,6,7⟩
def clause : Clause := [[(1,[19, 679]), (-1,[69, 179]), (-1,[79, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 0 3 4 6 7 8
def clause : Clause := [[(-1,[467, 38]), (-1,[678, 34]), (1,[478, 36]), (-1,[468, 37])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 0 5 3 4 1 7
def clause : Clause := [[(-1,[134, 57]), (-1,[147, 35]), (-1,[137, 45]), (1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 0 5 3 4 1 8
def clause : Clause := [[(1,[134, 58]), (-1,[148, 35]), (-1,[138, 45]), (-1,[348, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 0 5 4 1 7 8
def clause : Clause := [[(-1,[147, 58]), (-1,[178, 45]), (1,[478, 15]), (-1,[148, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(-1,[145, 79]), (-1,[159, 47]), (1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 0 8 3 6 7 9
def clause : Clause := [[(1,[367, 89]), (-1,[679, 38]), (-1,[379, 68]), (-1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 9 4 1 7 8
def clause : Clause := [[(-1,[147, 89]), (-1,[178, 49]), (1,[478, 19]), (-1,[148, 79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(-1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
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
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C50.terms (by
      have h := p.upper_area.1
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 8 1 9 5 4 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,1,9) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (8,4,5,9) [6] true 0 (by decide +kernel) (by decide +kernel),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 60, 24], ⟨17, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [4, 38, 28], ⟨146, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [5, 43, 39], ⟨168, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [6, 43, 28], ⟨478, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [81, 71, 80, 77, 24], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 4, [78, 67, 0, 69, 20], ⟨39, true, (7711/40000)⟩⟩, ⟨.polynomial 5, [65, 59, 64, 61, 11], ⟨234, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [66, 60, 65, 62, 19], ⟨138, true, (110897/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (110897/1000000)⟩, ⟨234, true, (106073/1000000)⟩, ⟨39, true, (7711/40000)⟩, ⟨13, true, (11851/125000)⟩, ⟨478, false, (566989/1000000)⟩, ⟨168, false, (380989/1000000)⟩, ⟨146, false, (566989/1000000)⟩, ⟨17, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [63, 55, 62, 57, 15], ⟨136, true, (107811/1000000)⟩⟩, ⟨.polynomial 7, [2, 48, 66, 62, 17], ⟨248, true, (6451/50000)⟩⟩, ⟨.polynomial 8, [67, 44, 0, 48, 13], ⟨249, true, (21649/125000)⟩⟩, ⟨.polynomial 9, [65, 50, 64, 52, 19], ⟨468, true, (103239/1000000)⟩⟩, ⟨.polynomial 10, [88, 67, 82, 71, 23], ⟨13, true, (103239/1000000)⟩⟩, ⟨.polynomial 11, [0, 52, 83, 5, 21], ⟨18, true, (117043/1000000)⟩⟩, ⟨.polynomial 12, [73, 53, 71, 6, 22], ⟨128, true, (25467/200000)⟩⟩, ⟨.polynomial 13, [70, 43, 6, 55, 13], ⟨137, true, (32879/250000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (32879/250000)⟩, ⟨128, true, (25467/200000)⟩, ⟨18, true, (117043/1000000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨468, true, (103239/1000000)⟩, ⟨249, true, (21649/125000)⟩, ⟨248, true, (6451/50000)⟩, ⟨136, true, (107811/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [71, 43, 8, 57, 19], ⟨136, true, (31701/250000)⟩⟩, ⟨.polynomial 15, [62, 40, 56, 48, 18], ⟨149, true, (117951/1000000)⟩⟩, ⟨.polynomial 16, [58, 45, 57, 46, 16], ⟨178, true, (129087/1000000)⟩⟩, ⟨.polynomial 17, [2, 40, 67, 45, 16], ⟨369, true, (99057/1000000)⟩⟩, ⟨.polynomial 18, [61, 41, 8, 46, 17], ⟨469, true, (71853/500000)⟩⟩, ⟨.polynomial 19, [79, 60, 6, 74, 31], ⟨138, true, (23147/200000)⟩⟩, ⟨.polynomial 20, [0, 43, 70, 45, 19], ⟨389, true, (19271/200000)⟩⟩, ⟨.polynomial 21, [62, 45, 11, 4, 19], ⟨168, true, (137337/1000000)⟩⟩]
def state2 : List Endpoint := [⟨168, true, (137337/1000000)⟩, ⟨389, true, (19271/200000)⟩, ⟨138, true, (23147/200000)⟩, ⟨469, true, (71853/500000)⟩, ⟨369, true, (99057/1000000)⟩, ⟨178, true, (129087/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨136, true, (31701/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [18, 6, 86, 76, 28], ⟨49, true, (72883/500000)⟩⟩, ⟨.polynomial 23, [19, 51, 87, 5, 29], ⟨69, true, (118001/1000000)⟩⟩, ⟨.polynomial 24, [67, 98, 2, 100, 14, 13, 29], ⟨36, true, (199/2000)⟩⟩, ⟨.polynomial 25, [67, 99, 8, 101, 63, 14, 30], ⟨37, true, (3049/31250)⟩⟩, ⟨.polynomial 26, [85, 88, 10, 103, 17, 91, 37], ⟨47, true, (115617/1000000)⟩⟩, ⟨.polynomial 27, [68, 1, 7, 0, 82, 92, 37], ⟨78, true, (102387/1000000)⟩⟩, ⟨.polynomial 28, [69, 90, 64, 93, 12, 0, 30], ⟨47, true, (29729/200000)⟩⟩, ⟨.polynomial 29, [72, 91, 59, 6, 71, 5, 44], ⟨467, true, (58233/500000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (58233/500000)⟩, ⟨47, true, (29729/200000)⟩, ⟨78, true, (102387/1000000)⟩, ⟨47, true, (115617/1000000)⟩, ⟨37, true, (3049/31250)⟩, ⟨36, true, (199/2000)⟩, ⟨69, true, (118001/1000000)⟩, ⟨49, true, (72883/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨467, true, (58233/500000)⟩, ⟨47, true, (29729/200000)⟩, ⟨36, true, (199/2000)⟩, ⟨69, true, (118001/1000000)⟩, ⟨389, true, (19271/200000)⟩, ⟨138, true, (23147/200000)⟩, ⟨469, true, (71853/500000)⟩, ⟨178, true, (129087/1000000)⟩, ⟨149, true, (117951/1000000)⟩, ⟨137, true, (32879/250000)⟩, ⟨18, true, (117043/1000000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨468, true, (103239/1000000)⟩, ⟨478, false, (566989/1000000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨18, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked4 : references state3 [0, 1, 5, 6, 9, 10, 11, 13, 14, 16, 18, 19, 20, 28, 31, 32, 34, 35, 36, 38, 39, 40, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 58, 60, 61, 62, 63, 64, 65, 67, 71, 72, 73, 74, 75, 76, 77, 78, 80, 82, 83, 85, 86, 87, 88, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [39, 56, 34, 60, 38, 3, 22], ⟨567, true, (13143/125000)⟩⟩, ⟨.polynomial 31, [30, 55, 32, 54, 34, 53, 21], ⟨168, true, (5549/40000)⟩⟩, ⟨.polynomial 32, [61, 52, 34, 70, 58, 53, 24], ⟨357, true, (101049/500000)⟩⟩, ⟨.polynomial 33, [52, 11, 32, 57, 7, 46, 20], ⟨369, true, (8499/62500)⟩⟩, ⟨.polynomial 34, [72, 37, 67, 0, 15, 40, 23], ⟨69, true, (189337/1000000)⟩⟩, ⟨.polynomial 35, [59, 34, 10, 11, 57, 38, 22], ⟨369, true, (7113/50000)⟩⟩, ⟨.polynomial 36, [60, 36, 49, 54, 59, 13, 19], ⟨136, true, (180769/1000000)⟩⟩, ⟨.polynomial 37, [75, 39, 58, 63, 18, 42, 31], ⟨379, true, (67079/500000)⟩⟩]
def state4 : List Endpoint := [⟨379, true, (67079/500000)⟩, ⟨136, true, (180769/1000000)⟩, ⟨369, true, (7113/50000)⟩, ⟨69, true, (189337/1000000)⟩, ⟨369, true, (8499/62500)⟩, ⟨357, true, (101049/500000)⟩, ⟨168, true, (5549/40000)⟩, ⟨567, true, (13143/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [49, 64, 18, 48, 72, 40, 34], ⟨789, true, (33657/250000)⟩⟩, ⟨.polynomial 39, [11, 74, 62], ⟨34, true, (571/2000)⟩⟩, ⟨.polynomial 40, [11, 69, 52], ⟨14, true, (66929/200000)⟩⟩, ⟨.polynomial 41, [76, 68, 23], ⟨48, true, (289239/1000000)⟩⟩, ⟨.polynomial 42, [65, 6, 18], ⟨349, true, (189483/500000)⟩⟩, ⟨.polynomial 43, [10, 22, 51], ⟨135, true, (213307/500000)⟩⟩, ⟨.polynomial 44, [56, 14, 48], ⟨146, true, (151233/500000)⟩⟩, ⟨.polynomial 45, [32, 27, 13], ⟨146, false, (20441/40000)⟩⟩]
def state5 : List Endpoint := [⟨146, false, (20441/40000)⟩, ⟨146, true, (151233/500000)⟩, ⟨135, true, (213307/500000)⟩, ⟨349, true, (189483/500000)⟩, ⟨48, true, (289239/1000000)⟩, ⟨14, true, (66929/200000)⟩, ⟨34, true, (571/2000)⟩, ⟨789, true, (33657/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [28, 22, 45], ⟨489, true, (67989/200000)⟩⟩, ⟨.polynomial 47, [55, 16, 51], ⟨156, true, (36393/125000)⟩⟩, ⟨.polynomial 48, [51, 2], ⟨149, true, (139629/1000000)⟩⟩, ⟨.polynomial 49, [82], ⟨13, true, (279/1000)⟩⟩, ⟨.polynomial 50, [74], ⟨145, false, (153/500)⟩⟩, ⟨.polynomial 51, [], ⟨458, false, (249/1000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [48, 64, 81, 23, 47, 45], ⟨78, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [45, 55, 79, 82, 13, 77, 10], ⟨347, true, (393211/1000000)⟩⟩]
def state6 : List Endpoint := [⟨347, true, (393211/1000000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (139629/1000000)⟩, ⟨156, true, (36393/125000)⟩, ⟨489, true, (67989/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [46, 56, 80, 83, 92, 10, 74], ⟨357, true, (117851/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [47, 57, 81, 84, 90, 10, 31], ⟨467, true, (148827/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [48, 58, 82, 85, 14, 67, 9], ⟨478, true, (96743/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [49, 59, 83, 86, 89, 9, 63], ⟨567, true, (135517/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [50, 60, 84, 87, 85, 26, 57], ⟨678, true, (102811/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [51, 61, 85, 88, 24, 62], ⟨679, true, (20099/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [51, 15, 23, 83, 82, 71], ⟨468, true, (105729/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [52, 16, 24, 84, 18, 12], ⟨469, true, (145591/1000000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (145591/1000000)⟩, ⟨468, true, (105729/1000000)⟩, ⟨679, true, (20099/200000)⟩, ⟨678, true, (102811/1000000)⟩, ⟨567, true, (135517/1000000)⟩, ⟨478, true, (96743/250000)⟩, ⟨467, true, (148827/1000000)⟩, ⟨357, true, (117851/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨469, true, (145591/1000000)⟩, ⟨468, true, (105729/1000000)⟩, ⟨679, true, (20099/200000)⟩, ⟨678, true, (102811/1000000)⟩, ⟨567, true, (135517/1000000)⟩, ⟨478, true, (96743/250000)⟩, ⟨467, true, (148827/1000000)⟩, ⟨357, true, (117851/500000)⟩, ⟨347, true, (393211/1000000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (139629/1000000)⟩, ⟨489, true, (67989/200000)⟩, ⟨146, false, (20441/40000)⟩, ⟨146, true, (151233/500000)⟩, ⟨14, true, (66929/200000)⟩, ⟨34, true, (571/2000)⟩, ⟨789, true, (33657/250000)⟩, ⟨379, true, (67079/500000)⟩, ⟨136, true, (180769/1000000)⟩, ⟨369, true, (7113/50000)⟩, ⟨168, true, (5549/40000)⟩, ⟨47, true, (29729/200000)⟩, ⟨138, true, (23147/200000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 23, 24, 25, 26, 30, 33, 37, 46, 47, 48, 49, 50, 52, 53, 54, 56, 57, 59, 60, 61, 64, 66, 69, 70, 73, 74, 76, 77, 78, 79, 81, 84, 85, 86, 87, 88, 90, 93, 97, 98, 99, 100] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [31, 0, 22, 51, 12, 17, 55], ⟨16, true, (288431/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [16, 41, 7, 45, 18, 0], ⟨17, true, (113391/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [17, 42, 8, 46, 54, 23], ⟨137, true, (39799/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [18, 43, 9, 47, 53, 28, 52], ⟨378, true, (99621/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [19, 44, 10, 48, 47, 27], ⟨178, true, (30309/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,9, false⟩, [34, 28, 6, 21, 18, 19], ⟨469, true, (156157/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [35, 1, 11, 50, 24, 18, 65], ⟨37, true, (22733/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [36, 2, 12, 51, 39, 57], ⟨347, false, (580353/1000000)⟩⟩]
def state8 : List Endpoint := [⟨347, false, (580353/1000000)⟩, ⟨37, true, (22733/100000)⟩, ⟨469, true, (156157/1000000)⟩, ⟨178, true, (30309/200000)⟩, ⟨378, true, (99621/1000000)⟩, ⟨137, true, (39799/250000)⟩, ⟨17, true, (113391/1000000)⟩, ⟨16, true, (288431/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [37, 3, 13, 52, 37], ⟨478, false, (127111/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 1,8, true⟩, [38, 4, 14, 53, 38], ⟨178, false, (273017/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [1, 13, 11, 16, 28, 3, 69], ⟨36, true, (79929/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [2, 14, 12, 17, 63, 8, 36], ⟨136, true, (241701/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [3, 15, 13, 18, 55, 7], ⟨168, true, (42961/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [41, 51, 7, 14, 21, 9, 33], ⟨367, true, (8921/62500)⟩⟩, ⟨.polynomial 52, [57, 24], ⟨158, true, (560093/1000000)⟩⟩, ⟨.polynomial 53, [4, 72, 66], ⟨34, true, (172929/500000)⟩⟩]
def state9 : List Endpoint := [⟨34, true, (172929/500000)⟩, ⟨158, true, (560093/1000000)⟩, ⟨367, true, (8921/62500)⟩, ⟨168, true, (42961/250000)⟩, ⟨136, true, (241701/1000000)⟩, ⟨36, true, (79929/500000)⟩, ⟨178, false, (273017/1000000)⟩, ⟨478, false, (127111/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [40, 14, 60], ⟨14, true, (88759/250000)⟩⟩, ⟨.polynomial 55, [73, 15, 59], ⟨15, true, (299391/1000000)⟩⟩, ⟨.polynomial 0, [16, 72, 57], ⟨19, true, (299391/1000000)⟩⟩, ⟨.polynomial 56, [70, 41, 13], ⟨349, true, (391417/1000000)⟩⟩, ⟨.polynomial 57, [27, 17, 62], ⟨135, true, (243949/500000)⟩⟩, ⟨.polynomial 58, [65, 27, 61], ⟨146, true, (334827/1000000)⟩⟩, ⟨.polynomial 1, [51, 23, 9], ⟨146, false, (59427/125000)⟩⟩, ⟨.polynomial 1, [52, 1, 24], ⟨168, false, (312433/1000000)⟩⟩]
def state10 : List Endpoint := [⟨168, false, (312433/1000000)⟩, ⟨146, false, (59427/125000)⟩, ⟨146, true, (334827/1000000)⟩, ⟨135, true, (243949/500000)⟩, ⟨349, true, (391417/1000000)⟩, ⟨19, true, (299391/1000000)⟩, ⟨15, true, (299391/1000000)⟩, ⟨14, true, (88759/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [66, 28, 64], ⟨156, true, (321517/1000000)⟩⟩, ⟨.polynomial 60, [65, 64, 27], ⟨169, true, (57299/200000)⟩⟩, ⟨.polynomial 61, [21, 65, 45], ⟨189, true, (379173/1000000)⟩⟩, ⟨.polynomial 9, [78, 70, 77, 5, 59], ⟨468, true, (109163/1000000)⟩⟩, ⟨.polynomial 62, [86, 69, 10, 73, 39], ⟨59, true, (69911/500000)⟩⟩, ⟨.polynomial 63, [82, 70, 8, 74, 40], ⟨359, true, (92909/500000)⟩⟩, ⟨.polynomial 64, [76, 71, 75, 15, 41], ⟨589, true, (198489/1000000)⟩⟩, ⟨.polynomial 11, [43, 74, 14, 56, 63], ⟨18, true, (267789/1000000)⟩⟩]
def state11 : List Endpoint := [⟨18, true, (267789/1000000)⟩, ⟨589, true, (198489/1000000)⟩, ⟨359, true, (92909/500000)⟩, ⟨59, true, (69911/500000)⟩, ⟨468, true, (109163/1000000)⟩, ⟨189, true, (379173/1000000)⟩, ⟨169, true, (57299/200000)⟩, ⟨156, true, (321517/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨18, true, (267789/1000000)⟩, ⟨589, true, (198489/1000000)⟩, ⟨359, true, (92909/500000)⟩, ⟨59, true, (69911/500000)⟩, ⟨468, true, (109163/1000000)⟩, ⟨189, true, (379173/1000000)⟩, ⟨169, true, (57299/200000)⟩, ⟨156, true, (321517/1000000)⟩, ⟨168, false, (312433/1000000)⟩, ⟨146, false, (59427/125000)⟩, ⟨146, true, (334827/1000000)⟩, ⟨135, true, (243949/500000)⟩, ⟨349, true, (391417/1000000)⟩, ⟨19, true, (299391/1000000)⟩, ⟨34, true, (172929/500000)⟩, ⟨158, true, (560093/1000000)⟩, ⟨367, true, (8921/62500)⟩, ⟨168, true, (42961/250000)⟩, ⟨136, true, (241701/1000000)⟩, ⟨178, false, (273017/1000000)⟩, ⟨478, false, (127111/250000)⟩, ⟨347, false, (580353/1000000)⟩, ⟨178, true, (30309/200000)⟩, ⟨16, true, (288431/1000000)⟩, ⟨678, true, (102811/1000000)⟩, ⟨478, true, (96743/250000)⟩, ⟨78, false, (659989/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨149, true, (139629/1000000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 22, 23, 24, 27, 31, 35, 37, 41, 42, 44, 45, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 89, 90, 91, 92] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 65, [28, 29, 13, 53, 33], ⟨14, true, (71517/200000)⟩⟩, ⟨.polynomial 66, [0, 44, 24, 47, 10], ⟨17, true, (31593/250000)⟩⟩, ⟨.polynomial 13, [55, 45, 20, 48, 11], ⟨137, true, (572/3125)⟩⟩, ⟨.polynomial 67, [52, 25, 49, 18, 35], ⟨157, true, (5877/62500)⟩⟩, ⟨.polynomial 16, [50, 21, 49, 47, 13], ⟨178, true, (84687/500000)⟩⟩, ⟨.polynomial 18, [15, 46, 9, 11, 13], ⟨469, true, (99883/500000)⟩⟩, ⟨.polynomial 68, [52, 30, 31, 49, 25], ⟨467, true, (83419/500000)⟩⟩, ⟨.polynomial 69, [64, 52, 7, 58, 45], ⟨138, true, (29697/250000)⟩⟩]
def state12 : List Endpoint := [⟨138, true, (29697/250000)⟩, ⟨467, true, (83419/500000)⟩, ⟨469, true, (99883/500000)⟩, ⟨178, true, (84687/500000)⟩, ⟨157, true, (5877/62500)⟩, ⟨137, true, (572/3125)⟩, ⟨17, true, (31593/250000)⟩, ⟨14, true, (71517/200000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 20, [0, 49, 58, 13, 16], ⟨389, true, (2316/15625)⟩⟩, ⟨.polynomial 21, [54, 33, 13, 4, 29], ⟨168, true, (22087/125000)⟩⟩, ⟨.polynomial 24, [20, 67, 0, 24, 14, 38, 42], ⟨36, true, (2037/12500)⟩⟩, ⟨.polynomial 25, [57, 68, 6, 25, 36, 39, 43], ⟨37, true, (29083/125000)⟩⟩, ⟨.polynomial 70, [65, 66, 41, 0, 24, 10, 45], ⟨47, true, (53077/250000)⟩⟩, ⟨.polynomial 32, [11, 15, 55, 71, 67, 24, 49], ⟨357, true, (31243/125000)⟩⟩, ⟨.polynomial 71, [60, 64, 9, 66, 59, 30, 34], ⟨136, true, (121409/500000)⟩⟩, ⟨.polynomial 33, [65, 44, 56, 68, 6, 25, 47], ⟨369, true, (168869/1000000)⟩⟩]
def state13 : List Endpoint := [⟨369, true, (168869/1000000)⟩, ⟨136, true, (121409/500000)⟩, ⟨357, true, (31243/125000)⟩, ⟨47, true, (53077/250000)⟩, ⟨37, true, (29083/125000)⟩, ⟨36, true, (2037/12500)⟩, ⟨168, true, (22087/125000)⟩, ⟨389, true, (2316/15625)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [62, 17, 11, 63, 41, 60, 48], ⟨579, true, (23307/250000)⟩⟩, ⟨.polynomial 73, [73, 7, 65, 17, 72, 32, 49], ⟨56, true, (8747/62500)⟩⟩, ⟨.polynomial 74, [1, 18, 72, 33, 21, 13, 49], ⟨57, true, (72997/500000)⟩⟩, ⟨.polynomial 75, [33, 9, 18, 69, 47, 23, 54], ⟨68, true, (35603/250000)⟩⟩, ⟨.polynomial 76, [34, 26, 19, 4, 48, 14, 55], ⟨69, true, (24553/100000)⟩⟩, ⟨.polynomial 77, [28, 75, 44, 4, 3, 63, 58], ⟨679, true, (105769/1000000)⟩⟩, ⟨.polynomial 39, [11, 77, 74], ⟨34, true, (2181/6250)⟩⟩, ⟨.polynomial 40, [10, 21, 69], ⟨14, true, (1349/3125)⟩⟩]
def state14 : List Endpoint := [⟨14, true, (1349/3125)⟩, ⟨34, true, (2181/6250)⟩, ⟨679, true, (105769/1000000)⟩, ⟨69, true, (24553/100000)⟩, ⟨68, true, (35603/250000)⟩, ⟨57, true, (72997/500000)⟩, ⟨56, true, (8747/62500)⟩, ⟨579, true, (23307/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [79, 4, 28], ⟨48, true, (13783/40000)⟩⟩, ⟨.polynomial 78, [6, 23, 21], ⟨15, true, (183199/500000)⟩⟩, ⟨.polynomial 79, [56, 52, 21], ⟨18, false, (369011/500000)⟩⟩, ⟨.polynomial 80, [25, 81, 69], ⟨19, true, (78093/250000)⟩⟩, ⟨.polynomial 42, [80, 12, 22], ⟨349, true, (92327/200000)⟩⟩, ⟨.polynomial 43, [15, 26, 25], ⟨135, true, (65877/125000)⟩⟩, ⟨.polynomial 44, [76, 23, 73], ⟨146, true, (176419/500000)⟩⟩, ⟨.polynomial 45, [63, 35, 21], ⟨146, false, (46713/100000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (46713/100000)⟩, ⟨146, true, (176419/500000)⟩, ⟨135, true, (65877/125000)⟩, ⟨349, true, (92327/200000)⟩, ⟨19, true, (78093/250000)⟩, ⟨18, false, (369011/500000)⟩, ⟨15, true, (183199/500000)⟩, ⟨48, true, (13783/40000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨146, false, (46713/100000)⟩, ⟨146, true, (176419/500000)⟩, ⟨135, true, (65877/125000)⟩, ⟨349, true, (92327/200000)⟩, ⟨19, true, (78093/250000)⟩, ⟨18, false, (369011/500000)⟩, ⟨15, true, (183199/500000)⟩, ⟨48, true, (13783/40000)⟩, ⟨14, true, (1349/3125)⟩, ⟨34, true, (2181/6250)⟩, ⟨679, true, (105769/1000000)⟩, ⟨69, true, (24553/100000)⟩, ⟨68, true, (35603/250000)⟩, ⟨369, true, (168869/1000000)⟩, ⟨136, true, (121409/500000)⟩, ⟨47, true, (53077/250000)⟩, ⟨36, true, (2037/12500)⟩, ⟨168, true, (22087/125000)⟩, ⟨389, true, (2316/15625)⟩, ⟨138, true, (29697/250000)⟩, ⟨469, true, (99883/500000)⟩, ⟨137, true, (572/3125)⟩, ⟨17, true, (31593/250000)⟩, ⟨359, true, (92909/500000)⟩, ⟨468, true, (109163/1000000)⟩, ⟨347, false, (580353/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 21, 22, 23, 24, 26, 29, 30, 34, 36, 53, 59, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.polynomial 46, [24, 20, 38], ⟨489, true, (401929/1000000)⟩⟩, ⟨.polynomial 81, [41, 40, 11], ⟨169, true, (291769/1000000)⟩⟩, ⟨.polynomial 82, [1, 28], ⟨589, true, (54097/250000)⟩⟩, ⟨.polynomial 48, [1, 3], ⟨149, true, (158539/1000000)⟩⟩, ⟨.polynomial 49, [10], ⟨13, true, (183199/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [38, 44, 55, 27, 14, 54, 8], ⟨347, true, (113963/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [39, 45, 56, 28, 60, 8, 29], ⟨357, true, (31023/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [40, 46, 57, 29, 23, 21, 20], ⟨367, true, (90909/500000)⟩⟩]
def state16 : List Endpoint := [⟨367, true, (90909/500000)⟩, ⟨357, true, (31023/100000)⟩, ⟨347, true, (113963/250000)⟩, ⟨13, true, (183199/500000)⟩, ⟨149, true, (158539/1000000)⟩, ⟨589, true, (54097/250000)⟩, ⟨169, true, (291769/1000000)⟩, ⟨489, true, (401929/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [41, 47, 58, 30, 61, 27, 26], ⟨378, true, (22927/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [42, 48, 59, 31, 60, 10, 29], ⟨467, true, (89943/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [43, 49, 60, 32, 17, 52, 9], ⟨478, true, (436277/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [44, 50, 61, 33, 23, 28, 49], ⟨678, true, (60781/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [45, 51, 62, 34, 23, 10], ⟨679, true, (115293/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, true⟩, [45, 14, 27, 61, 50, 49], ⟨36, false, (60303/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [46, 15, 28, 62, 46], ⟨136, false, (430657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [47, 16, 29, 63, 62, 57], ⟨468, true, (55537/500000)⟩⟩]
def state17 : List Endpoint := [⟨468, true, (55537/500000)⟩, ⟨136, false, (430657/1000000)⟩, ⟨36, false, (60303/125000)⟩, ⟨679, true, (115293/1000000)⟩, ⟨678, true, (60781/500000)⟩, ⟨478, true, (436277/1000000)⟩, ⟨467, true, (89943/500000)⟩, ⟨378, true, (22927/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [48, 17, 30, 64, 19, 12], ⟨469, true, (40531/200000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 3,1, true⟩, [42, 7, 9, 65, 66, 38], ⟨136, true, (246753/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [49, 1, 31, 66, 13, 26, 22], ⟨16, true, (17471/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,1, true⟩, [19, 59, 9, 62, 27, 0], ⟨17, true, (155507/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [20, 60, 10, 63, 69, 2], ⟨137, true, (46823/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,6, true⟩, [21, 61, 11, 64, 69, 6], ⟨367, false, (48133/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,9, true⟩, [22, 62, 12, 65, 25, 52, 35], ⟨379, false, (289733/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [23, 63, 13, 66, 65, 40], ⟨178, true, (34669/200000)⟩⟩]
def state18 : List Endpoint := [⟨178, true, (34669/200000)⟩, ⟨379, false, (289733/1000000)⟩, ⟨367, false, (48133/200000)⟩, ⟨137, true, (46823/250000)⟩, ⟨17, true, (155507/1000000)⟩, ⟨16, true, (17471/50000)⟩, ⟨136, true, (246753/1000000)⟩, ⟨469, true, (40531/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,1,8), 6, 0,8, true⟩, [53, 41, 8, 25, 59, 29], ⟨68, false, (397943/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,9, false⟩, [54, 42, 9, 26, 21, 24], ⟨469, true, (211723/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,3, false⟩, [55, 2, 15, 69, 35, 21, 79], ⟨37, true, (310329/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [56, 3, 16, 70, 59, 74], ⟨347, false, (554977/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,1, true⟩, [57, 4, 17, 71, 57], ⟨147, false, (143367/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [58, 5, 18, 72, 58], ⟨478, false, (121661/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 5,9, false⟩, [59, 6, 19, 73, 74, 71, 27], ⟨579, true, (108239/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 1,8, true⟩, [60, 7, 20, 74, 60], ⟨178, false, (6991/31250)⟩⟩]
def state19 : List Endpoint := [⟨178, false, (6991/31250)⟩, ⟨579, true, (108239/1000000)⟩, ⟨478, false, (121661/250000)⟩, ⟨147, false, (143367/1000000)⟩, ⟨347, false, (554977/1000000)⟩, ⟨37, true, (310329/1000000)⟩, ⟨469, true, (211723/1000000)⟩, ⟨68, false, (397943/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨178, false, (6991/31250)⟩, ⟨579, true, (108239/1000000)⟩, ⟨478, false, (121661/250000)⟩, ⟨147, false, (143367/1000000)⟩, ⟨347, false, (554977/1000000)⟩, ⟨37, true, (310329/1000000)⟩, ⟨469, true, (211723/1000000)⟩, ⟨68, false, (397943/1000000)⟩, ⟨178, true, (34669/200000)⟩, ⟨379, false, (289733/1000000)⟩, ⟨367, false, (48133/200000)⟩, ⟨137, true, (46823/250000)⟩, ⟨17, true, (155507/1000000)⟩, ⟨16, true, (17471/50000)⟩, ⟨468, true, (55537/500000)⟩, ⟨136, false, (430657/1000000)⟩, ⟨36, false, (60303/125000)⟩, ⟨679, true, (115293/1000000)⟩, ⟨678, true, (60781/500000)⟩, ⟨478, true, (436277/1000000)⟩, ⟨467, true, (89943/500000)⟩, ⟨378, true, (22927/200000)⟩, ⟨367, true, (90909/500000)⟩, ⟨357, true, (31023/100000)⟩, ⟨347, true, (113963/250000)⟩, ⟨13, true, (183199/500000)⟩, ⟨149, true, (158539/1000000)⟩, ⟨34, true, (2181/6250)⟩, ⟨369, true, (168869/1000000)⟩, ⟨47, true, (53077/250000)⟩, ⟨138, true, (29697/250000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 41, 45, 47, 51, 59, 60, 61, 62, 64, 65, 66, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [2, 18, 14, 20, 27, 5, 53], ⟨36, true, (103271/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [3, 19, 15, 21, 50, 12, 31], ⟨136, true, (278109/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 4,1, true⟩, [4, 20, 16, 22, 5, 35], ⟨146, false, (53219/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [5, 21, 17, 23, 45, 11], ⟨168, true, (212923/1000000)⟩⟩, ⟨.polynomial 53, [3, 55, 52], ⟨34, true, (196271/500000)⟩⟩, ⟨.polynomial 54, [34, 17, 48], ⟨14, true, (92163/200000)⟩⟩, ⟨.polynomial 83, [30, 17, 49], ⟨134, true, (46009/62500)⟩⟩, ⟨.polynomial 56, [55, 35, 13], ⟨349, true, (59199/125000)⟩⟩]
def state20 : List Endpoint := [⟨349, true, (59199/125000)⟩, ⟨134, true, (46009/62500)⟩, ⟨14, true, (92163/200000)⟩, ⟨34, true, (196271/500000)⟩, ⟨168, true, (212923/1000000)⟩, ⟨146, false, (53219/125000)⟩, ⟨136, true, (278109/1000000)⟩, ⟨36, true, (103271/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 58, [51, 28, 48], ⟨146, true, (182943/500000)⟩⟩, ⟨.polynomial 58, [6, 52, 49], ⟨467, false, (29969/125000)⟩⟩, ⟨.polynomial 1, [43, 1, 24], ⟨168, false, (276029/1000000)⟩⟩, ⟨.polynomial 2, [54, 30, 19], ⟨148, true, (351311/500000)⟩⟩, ⟨.polynomial 84, [26, 18, 50], ⟨489, true, (415797/1000000)⟩⟩, ⟨.polynomial 60, [53, 52, 30], ⟨169, true, (301293/1000000)⟩⟩, ⟨.polynomial 85, [39, 60, 67, 12, 30], ⟨138, true, (24849/200000)⟩⟩, ⟨.polynomial 86, [10, 3, 9, 62, 50], ⟨48, true, (363567/1000000)⟩⟩]
def state21 : List Endpoint := [⟨48, true, (363567/1000000)⟩, ⟨138, true, (24849/200000)⟩, ⟨169, true, (301293/1000000)⟩, ⟨489, true, (415797/1000000)⟩, ⟨148, true, (351311/500000)⟩, ⟨168, false, (276029/1000000)⟩, ⟨467, false, (29969/125000)⟩, ⟨146, true, (182943/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 87, [59, 3, 42, 35, 49], ⟨479, true, (14321/100000)⟩⟩, ⟨.polynomial 11, [42, 5, 11, 2, 52], ⟨18, true, (89759/250000)⟩⟩, ⟨.polynomial 13, [11, 58, 16, 61, 15], ⟨137, true, (4431/20000)⟩⟩, ⟨.polynomial 16, [62, 15, 7, 59, 19], ⟨146, true, (95151/250000)⟩⟩, ⟨.polynomial 88, [63, 6, 46, 60, 17], ⟨179, true, (25111/250000)⟩⟩, ⟨.polynomial 89, [20, 61, 34, 43, 36], ⟨67, true, (192123/1000000)⟩⟩, ⟨.polynomial 90, [21, 40, 0, 68, 32], ⟨68, true, (22321/125000)⟩⟩, ⟨.polynomial 91, [36, 41, 0, 63, 12], ⟨67, true, (107023/500000)⟩⟩]
def state22 : List Endpoint := [⟨67, true, (107023/500000)⟩, ⟨68, true, (22321/125000)⟩, ⟨67, true, (192123/1000000)⟩, ⟨179, true, (25111/250000)⟩, ⟨146, true, (95151/250000)⟩, ⟨137, true, (4431/20000)⟩, ⟨18, true, (89759/250000)⟩, ⟨479, true, (14321/100000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 92, [37, 62, 1, 10, 13], ⟨69, true, (156319/500000)⟩⟩, ⟨.polynomial 93, [73, 65, 47, 5, 15], ⟨136, true, (324709/1000000)⟩⟩, ⟨.polynomial 94, [74, 22, 72, 6, 41], ⟨468, true, (128171/1000000)⟩⟩, ⟨.polynomial 17, [1, 65, 73, 13, 16], ⟨369, true, (210913/1000000)⟩⟩, ⟨.polynomial 95, [8, 46, 1, 68, 18], ⟨168, true, (30337/125000)⟩⟩, ⟨.polynomial 96, [34, 12, 79, 53, 38], ⟨47, true, (299711/1000000)⟩⟩, ⟨.polynomial 97, [35, 31, 80, 53, 39], ⟨57, true, (26939/125000)⟩⟩, ⟨.polynomial 98, [36, 10, 81, 12, 62], ⟨379, true, (209269/1000000)⟩⟩]
def state23 : List Endpoint := [⟨379, true, (209269/1000000)⟩, ⟨57, true, (26939/125000)⟩, ⟨47, true, (299711/1000000)⟩, ⟨168, true, (30337/125000)⟩, ⟨369, true, (210913/1000000)⟩, ⟨468, true, (128171/1000000)⟩, ⟨136, true, (324709/1000000)⟩, ⟨69, true, (156319/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨379, true, (209269/1000000)⟩, ⟨57, true, (26939/125000)⟩, ⟨47, true, (299711/1000000)⟩, ⟨168, true, (30337/125000)⟩, ⟨369, true, (210913/1000000)⟩, ⟨468, true, (128171/1000000)⟩, ⟨69, true, (156319/500000)⟩, ⟨67, true, (107023/500000)⟩, ⟨18, true, (89759/250000)⟩, ⟨479, true, (14321/100000)⟩, ⟨48, true, (363567/1000000)⟩, ⟨169, true, (301293/1000000)⟩, ⟨148, true, (351311/500000)⟩, ⟨168, false, (276029/1000000)⟩, ⟨467, false, (29969/125000)⟩, ⟨349, true, (59199/125000)⟩, ⟨134, true, (46009/62500)⟩, ⟨14, true, (92163/200000)⟩, ⟨34, true, (196271/500000)⟩, ⟨178, false, (6991/31250)⟩, ⟨347, false, (554977/1000000)⟩, ⟨68, false, (397943/1000000)⟩, ⟨367, false, (48133/200000)⟩, ⟨136, false, (430657/1000000)⟩, ⟨678, true, (60781/500000)⟩, ⟨478, true, (436277/1000000)⟩, ⟨378, true, (22927/200000)⟩, ⟨367, true, (90909/500000)⟩, ⟨347, true, (113963/250000)⟩, ⟨13, true, (183199/500000)⟩, ⟨149, true, (158539/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨689, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 7, 8, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 32, 36, 39, 42, 47, 50, 51, 53, 54, 56, 57, 58, 64, 65, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 99, [2, 38, 7, 40, 14], ⟨17, true, (99643/500000)⟩⟩, ⟨.polynomial 100, [29, 39, 28, 41, 15], ⟨137, true, (30919/125000)⟩⟩, ⟨.polynomial 101, [28, 11, 2, 27, 22], ⟨789, true, (194091/1000000)⟩⟩, ⟨.polynomial 68, [43, 27, 28, 41, 22], ⟨467, true, (2319/10000)⟩⟩, ⟨.polynomial 68, [44, 28, 29, 42, 18], ⟨178, true, (108193/500000)⟩⟩, ⟨.polynomial 68, [19, 24, 30, 43, 45], ⟨678, false, (4389/31250)⟩⟩, ⟨.polynomial 68, [20, 25, 46, 30, 44], ⟨478, false, (455163/1000000)⟩⟩, ⟨.polynomial 102, [47, 4, 16, 2, 0], ⟨179, true, (107739/1000000)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (107739/1000000)⟩, ⟨478, false, (455163/1000000)⟩, ⟨678, false, (4389/31250)⟩, ⟨178, true, (108193/500000)⟩, ⟨467, true, (2319/10000)⟩, ⟨789, true, (194091/1000000)⟩, ⟨137, true, (30919/125000)⟩, ⟨17, true, (99643/500000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 103, [56, 11, 16, 51, 29], ⟨138, true, (9/64)⟩⟩, ⟨.polynomial 104, [19, 4, 17, 34, 41], ⟨78, true, (312501/1000000)⟩⟩, ⟨.polynomial 105, [20, 34, 0, 15, 3], ⟨68, true, (185097/1000000)⟩⟩, ⟨.polynomial 106, [0, 8, 1, 48, 5], ⟨89, true, (462721/1000000)⟩⟩, ⟨.polynomial 21, [24, 36, 17, 7, 5], ⟨168, true, (31073/125000)⟩⟩, ⟨.polynomial 21, [6, 26, 18, 8, 25], ⟨678, false, (139341/1000000)⟩⟩, ⟨.polynomial 107, [19, 11, 39, 51, 0], ⟨489, true, (93943/200000)⟩⟩, ⟨.polynomial 108, [46, 1, 10, 52, 2], ⟨789, false, (152909/500000)⟩⟩]
def state25 : List Endpoint := [⟨789, false, (152909/500000)⟩, ⟨489, true, (93943/200000)⟩, ⟨678, false, (139341/1000000)⟩, ⟨168, true, (31073/125000)⟩, ⟨89, true, (462721/1000000)⟩, ⟨68, true, (185097/1000000)⟩, ⟨78, true, (312501/1000000)⟩, ⟨138, true, (9/64)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 109, [62, 1, 4, 25, 0], ⟨49, true, (179763/500000)⟩⟩, ⟨.polynomial 110, [23, 9, 63, 28, 52], ⟨679, true, (4449/31250)⟩⟩, ⟨.polynomial 25, [58, 66, 13, 36, 43, 47, 50], ⟨37, true, (336579/1000000)⟩⟩, ⟨.polynomial 111, [15, 67, 43, 37, 24, 0, 12], ⟨36, true, (123499/500000)⟩⟩, ⟨.polynomial 112, [36, 21, 60, 69, 18, 67, 40], ⟨15, true, (85719/200000)⟩⟩, ⟨.polynomial 113, [33, 70, 12, 68, 65, 0, 55], ⟨58, true, (411479/1000000)⟩⟩, ⟨.polynomial 114, [15, 58, 62, 0, 17, 69, 34], ⟨57, false, (809/2500)⟩⟩, ⟨.polynomial 27, [35, 4, 14, 25, 67, 22, 57], ⟨78, true, (339041/1000000)⟩⟩]
def state26 : List Endpoint := [⟨78, true, (339041/1000000)⟩, ⟨57, false, (809/2500)⟩, ⟨58, true, (411479/1000000)⟩, ⟨15, true, (85719/200000)⟩, ⟨36, true, (123499/500000)⟩, ⟨37, true, (336579/1000000)⟩, ⟨679, true, (4449/31250)⟩, ⟨49, true, (179763/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨78, true, (339041/1000000)⟩, ⟨57, false, (809/2500)⟩, ⟨36, true, (123499/500000)⟩, ⟨37, true, (336579/1000000)⟩, ⟨679, true, (4449/31250)⟩, ⟨49, true, (179763/500000)⟩, ⟨68, true, (185097/1000000)⟩, ⟨478, false, (455163/1000000)⟩, ⟨178, true, (108193/500000)⟩, ⟨17, true, (99643/500000)⟩, ⟨379, true, (209269/1000000)⟩, ⟨369, true, (210913/1000000)⟩, ⟨148, true, (351311/500000)⟩, ⟨349, true, (59199/125000)⟩, ⟨134, true, (46009/62500)⟩, ⟨14, true, (92163/200000)⟩, ⟨367, false, (48133/200000)⟩, ⟨136, false, (430657/1000000)⟩, ⟨149, true, (158539/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 4, 5, 6, 7, 13, 17, 19, 23, 24, 28, 36, 39, 40, 41, 46, 47, 54, 57, 59, 63, 64, 65, 66, 69, 70, 72] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 70, [14, 26, 18, 3, 13, 9, 19], ⟨47, true, (313337/1000000)⟩⟩, ⟨.polynomial 115, [25, 27, 22, 0, 24, 10, 2], ⟨149, true, (91409/500000)⟩⟩, ⟨.polynomial 116, [6, 29, 12, 8, 13, 2, 18], ⟨89, true, (128273/250000)⟩⟩, ⟨.polynomial 117, [10, 23, 25, 0, 15, 29, 11], ⟨49, false, (194581/500000)⟩⟩, ⟨.polynomial 117, [26, 1, 12, 9, 16, 30, 11], ⟨19, true, (419317/1000000)⟩⟩, ⟨.polynomial 118, [1, 22, 3, 7, 0, 30, 16], ⟨14, false, (395629/1000000)⟩⟩]
def state27 : List Endpoint := [⟨14, false, (395629/1000000)⟩, ⟨19, true, (419317/1000000)⟩, ⟨49, false, (194581/500000)⟩, ⟨89, true, (128273/250000)⟩, ⟨149, true, (91409/500000)⟩, ⟨47, true, (313337/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : False := by
  have hs := signs_hold p hc hEHQ hAFP hAFQ hAEP hAQS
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
  exact false_of_endpoints (index := areaIndex (0,4,1))
    (l := 21) (u := 0) (low := (92163/200000)) (high := (395629/1000000))
    hstate27 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rpmpmm
