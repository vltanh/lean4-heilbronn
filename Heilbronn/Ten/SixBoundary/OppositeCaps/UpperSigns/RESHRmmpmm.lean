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

/-! The scalar contradiction of the RE/SH route rmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmm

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

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (9,2,6) true, Bracket.fact (8,9,6) false, Bracket.fact (6,9,0) true, Bracket.fact (7,2,4) true, Bracket.fact (7,2,8) true, Bracket.fact (6,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (4,1,7) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  have hbox := p.coarseBox_holds hP hQ
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,0,4) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨4, .hull 4, .central true, .hull 3, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,2,8) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 2, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩]) ht8 (by rfl)
  let tb18 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,2,4) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨4, .hull 5, .central true, .hull 3, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨169, false, (514555822101/759275000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (279/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨124, true, (23343/55000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (1,6,9) true (514555822101/759275000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((514555822101/759275000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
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
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,8,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (2,4,1) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(-1,[134, 157]), (-1,[135, 147]), (1,[137, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨9,0,3,4,1⟩
def clause : Clause := [[(-1,[39, 149]), (1,[49, 139]), (-1,[19, 349])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨9,0,4,1,7⟩
def clause : Clause := [[(-1,[49, 179]), (1,[19, 479]), (-1,[79, 149])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 9 4 5 1 7
def clause : Clause := [[(-1,[145, 79]), (-1,[157, 49]), (-1,[147, 59]), (1,[457, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 5 0 1 7 9
def clause : Clause := [[(-1,[17, 359]), (-1,[179, 35]), (-1,[79, 135]), (1,[19, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 4 1 0 3 5 8
def clause : Clause := [[(-1,[35, 148]), (-1,[358, 14]), (1,[58, 134]), (-1,[38, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 4 1 0 5 7 9
def clause : Clause := [[(1,[57, 149]), (-1,[579, 14]), (-1,[79, 145]), (-1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 4 9 0 3 5 1
def clause : Clause := [[(-1,[35, 149]), (1,[135, 49]), (-1,[15, 349]), (-1,[13, 459])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 5 8 0 1 7 9
def clause : Clause := [[(-1,[17, 589]), (-1,[179, 58]), (-1,[79, 158]), (1,[19, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 8 9 0 3 5 1
def clause : Clause := [[(-1,[35, 189]), (1,[135, 89]), (-1,[15, 389]), (-1,[13, 589])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (1,3,8,6,9) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [((249/1000),[]), (-1,[(8,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def terms : SignedPoly := earSupportTerms (4,3,0,7,9) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.fan (1,8,9) 7
def clause : Clause := [[(1,[189]), (-1,[178]), (-1,[789]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨4,0,3,1,9⟩
def clause : Clause := [[(-1,[34, 149]), (-1,[14, 349]), (1,[49, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (1,[57, 379]), (-1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨7,0,3,1,9⟩
def clause : Clause := [[(-1,[37, 179]), (1,[17, 379]), (-1,[79, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (1,[137, 479]), (-1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨7,4,5,1,8⟩
def clause : Clause := [[(1,[457, 178]), (-1,[147, 578]), (-1,[478, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨9,3,4,5,7⟩
def clause : Clause := [[(-1,[349, 579]), (1,[359, 479]), (-1,[379, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 4 7 8
def clause : Clause := [[(-1,[47, 138]), (-1,[478, 13]), (1,[78, 134]), (-1,[48, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 0 4 8 9
def clause : Clause := [[(-1,[48, 139]), (-1,[489, 13]), (1,[89, 134]), (-1,[49, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 5 1 0 7 8 9
def clause : Clause := [[(-1,[78, 159]), (1,[789, 15]), (-1,[89, 157]), (-1,[79, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(-1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 8 9 0 3 4 1
def clause : Clause := [[(-1,[34, 189]), (1,[134, 89]), (-1,[14, 389]), (-1,[13, 489])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,5,1,8)
def clause : Clause := [[(-1,[145]), (-1,[148]), (1,[458]), (1,[158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.quad (4,5,1,8) [6, 7] true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.quad (4,5,9,8) [6] true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (3,4,9) 6
def clause : Clause := [[(1,[349]), (-1,[346]), (-1,[469]), (-1,[369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,1,6,8,9⟩
def clause : Clause := [[(1,[136, 389]), (-1,[138, 369]), (-1,[139, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨4,3,1,6,9⟩
def clause : Clause := [[(1,[134, 469]), (-1,[346, 149]), (-1,[349, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨9,3,5,1,8⟩
def clause : Clause := [[(1,[359, 189]), (-1,[139, 589]), (-1,[389, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 5 1 3 6 8 9
def clause : Clause := [[(-1,[368, 159]), (-1,[689, 135]), (-1,[389, 156]), (1,[369, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 5 8 0 3 4 1
def clause : Clause := [[(-1,[34, 158]), (1,[134, 58]), (-1,[14, 358]), (-1,[13, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨3,0,4,1,9⟩
def clause : Clause := [[(-1,[34, 139]), (-1,[13, 349]), (1,[39, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 0 4 1 9
def clause : Clause := [[(-1,[14, 689]), (-1,[149, 68]), (-1,[19, 468]), (1,[49, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 9 0 3 4 1
def clause : Clause := [[(-1,[34, 169]), (1,[134, 69]), (-1,[14, 369]), (-1,[13, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨3,0,1,8,9⟩
def clause : Clause := [[(-1,[13, 389]), (-1,[38, 139]), (1,[39, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨9,0,5,7,8⟩
def clause : Clause := [[(1,[59, 789]), (-1,[79, 589]), (-1,[89, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 7 8 0 3 4 1
def clause : Clause := [[(-1,[34, 178]), (1,[134, 78]), (-1,[14, 378]), (-1,[13, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,5,8,9⟩
def clause : Clause := [[(1,[57, 789]), (-1,[78, 579]), (-1,[79, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,3,4,5,1⟩
def clause : Clause := [[(-1,[347, 157]), (-1,[357, 147]), (1,[137, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨9,0,3,1,7⟩
def clause : Clause := [[(-1,[39, 179]), (1,[19, 379]), (-1,[79, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 9 3 5 1 7
def clause : Clause := [[(-1,[135, 79]), (-1,[157, 39]), (-1,[137, 59]), (1,[357, 19])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 5 1 0 4 8 9
def clause : Clause := [[(-1,[48, 159]), (-1,[489, 15]), (-1,[89, 145]), (1,[49, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 5 1 4 7 8 9
def clause : Clause := [[(-1,[478, 159]), (-1,[789, 145]), (-1,[489, 157]), (1,[479, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 1 7 0 3 4 9
def clause : Clause := [[(-1,[34, 179]), (-1,[349, 17]), (1,[49, 137]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 8 9 0 3 1 6
def clause : Clause := [[(-1,[13, 689]), (1,[136, 89]), (-1,[16, 389]), (-1,[36, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨8,0,3,1,9⟩
def clause : Clause := [[(-1,[38, 189]), (-1,[18, 389]), (1,[89, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 6 3 4 1 7
def clause : Clause := [[(1,[134, 67]), (-1,[147, 36]), (-1,[137, 46]), (-1,[347, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (-1,[78, 346]), (1,[68, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (-1,[689, 13]), (1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,3,8,6,9) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C28.terms (by simpa [C28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C29.terms (by
      have h := p.upper_area.1
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.2
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C31.terms (by
      have hO := p.occupied_ear 6 1 (by decide) (triangleTests_sound (a := 9) (b := 1) (c := 0) (x := 7) hs (by decide +kernel))
      have hcap := p.other_ear_area_lt (p.interior 2).2.1 (p.interior 3).2.2.2 (i := 6) (j := 3) (by decide) hO
      change sarea (W 8) (W 4) (W 5) < 249/1000 at hcap
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval]
      linarith only [hcap]) (by decide +kernel),
    ear_support_clause hs 4 3 0 7 9 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,3,0) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,0) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,0,7) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,7,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    quad_cost_clause p.domain hs (4,5,1,8) [6, 7] true (by decide +kernel),
    quad_cost_clause p.domain hs (4,5,9,8) [6] true (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 56, 23], ⟨17, false, (247407/1000000)⟩⟩, ⟨.polynomial 1, [7, 38, 31], ⟨457, false, (194791/500000)⟩⟩, ⟨.polynomial 2, [70, 63, 69, 67, 22], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 3, [68, 61, 0, 63, 17], ⟨39, true, (7711/40000)⟩⟩, ⟨.polynomial 4, [69, 46, 65, 58, 12], ⟨45, true, (174411/1000000)⟩⟩, ⟨.polynomial 5, [72, 40, 63, 60, 16], ⟨14, true, (125403/500000)⟩⟩, ⟨.polynomial 6, [59, 36, 55, 43, 12], ⟨137, true, (137151/1000000)⟩⟩, ⟨.polynomial 7, [3, 42, 65, 57, 14], ⟨49, true, (190761/1000000)⟩⟩]
def state0 : List Endpoint := [⟨49, true, (190761/1000000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨14, true, (125403/500000)⟩, ⟨45, true, (174411/1000000)⟩, ⟨39, true, (7711/40000)⟩, ⟨13, true, (11851/125000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [0, 31, 64, 43, 21], ⟨479, true, (63/625)⟩⟩, ⟨.polynomial 9, [51, 65, 39, 1, 46, 69, 22], ⟨457, true, (30189/250000)⟩⟩, ⟨.polynomial 10, [31, 63, 32, 62, 35, 61, 19], ⟨168, true, (54427/500000)⟩⟩, ⟨.polynomial 11, [70, 58, 34, 76, 67, 60, 24], ⟨357, true, (101049/500000)⟩⟩, ⟨.polynomial 12, [77, 48, 60, 6, 76, 54, 22], ⟨58, true, (11957/62500)⟩⟩, ⟨.polynomial 13, [40, 7, 69, 55, 73, 50, 17], ⟨57, true, (10063/100000)⟩⟩, ⟨.polynomial 14, [59, 49, 35, 67, 57, 52, 19], ⟨369, true, (98363/1000000)⟩⟩, ⟨.polynomial 15, [80, 50, 76, 65, 12, 54, 23], ⟨49, true, (233967/1000000)⟩⟩]
def state1 : List Endpoint := [⟨49, true, (233967/1000000)⟩, ⟨369, true, (98363/1000000)⟩, ⟨57, true, (10063/100000)⟩, ⟨58, true, (11957/62500)⟩, ⟨357, true, (101049/500000)⟩, ⟨168, true, (54427/500000)⟩, ⟨457, true, (30189/250000)⟩, ⟨479, true, (63/625)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 42, 39, 3, 72, 45, 29], ⟨578, true, (967/8000)⟩⟩, ⟨.polynomial 17, [82, 40, 66, 73, 14, 44, 31], ⟨379, true, (13297/100000)⟩⟩, ⟨.polynomial 18, [83, 40, 79, 61, 15, 44, 26], ⟨89, true, (4369/25000)⟩⟩, ⟨.polynomial 19, [5, 78, 49], ⟨15, true, (28663/100000)⟩⟩, ⟨.polynomial 20, [72, 5, 52], ⟨349, true, (284363/1000000)⟩⟩, ⟨.polynomial 21, [9, 14, 51], ⟨135, true, (432249/1000000)⟩⟩, ⟨.polynomial 22, [15, 4, 45], ⟨139, true, (363121/1000000)⟩⟩, ⟨.polynomial 23, [13, 60, 53], ⟨145, true, (76689/250000)⟩⟩]
def state2 : List Endpoint := [⟨145, true, (76689/250000)⟩, ⟨139, true, (363121/1000000)⟩, ⟨135, true, (432249/1000000)⟩, ⟨349, true, (284363/1000000)⟩, ⟨15, true, (28663/100000)⟩, ⟨89, true, (4369/25000)⟩, ⟨379, true, (13297/100000)⟩, ⟨578, true, (967/8000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [62, 57, 13], ⟨148, true, (147427/500000)⟩⟩, ⟨.polynomial 25, [62, 16, 48], ⟨149, true, (717/2500)⟩⟩, ⟨.polynomial 26, [56, 9, 50], ⟨158, true, (491/1600)⟩⟩, ⟨.polynomial 27, [4, 28], ⟨136, true, (15321/125000)⟩⟩, ⟨.polynomial 28, [8], ⟨13, true, (28663/100000)⟩⟩, ⟨.polynomial 29, [5], ⟨134, false, (173311/250000)⟩⟩, ⟨.polynomial 30, [8], ⟨345, false, (567751/1000000)⟩⟩, ⟨.polynomial 31, [], ⟨458, false, (249/1000)⟩⟩]
def state3 : List Endpoint := [⟨458, false, (249/1000)⟩, ⟨345, false, (567751/1000000)⟩, ⟨134, false, (173311/250000)⟩, ⟨13, true, (28663/100000)⟩, ⟨136, true, (15321/125000)⟩, ⟨158, true, (491/1600)⟩, ⟨149, true, (717/2500)⟩, ⟨148, true, (147427/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [45, 55, 88, 91, 98, 85, 11], ⟨347, true, (155677/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [46, 56, 89, 92, 98, 11, 80], ⟨357, true, (236911/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [47, 57, 90, 93, 5, 41], ⟨137, false, (41547/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [48, 58, 91, 94, 30, 11, 74], ⟨457, true, (9771/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [49, 59, 92, 95, 98, 11, 67], ⟨478, true, (282401/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [50, 60, 93, 96, 21, 11], ⟨479, true, (22349/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [51, 61, 94, 97, 25, 11, 64], ⟨578, true, (39997/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [52, 62, 95, 98, 96, 28, 60], ⟨678, true, (96401/1000000)⟩⟩]
def state4 : List Endpoint := [⟨678, true, (96401/1000000)⟩, ⟨578, true, (39997/250000)⟩, ⟨479, true, (22349/200000)⟩, ⟨478, true, (282401/1000000)⟩, ⟨457, true, (9771/62500)⟩, ⟨137, false, (41547/125000)⟩, ⟨357, true, (236911/1000000)⟩, ⟨347, true, (155677/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨678, true, (96401/1000000)⟩, ⟨578, true, (39997/250000)⟩, ⟨479, true, (22349/200000)⟩, ⟨478, true, (282401/1000000)⟩, ⟨457, true, (9771/62500)⟩, ⟨137, false, (41547/125000)⟩, ⟨357, true, (236911/1000000)⟩, ⟨347, true, (155677/500000)⟩, ⟨458, false, (249/1000)⟩, ⟨345, false, (567751/1000000)⟩, ⟨134, false, (173311/250000)⟩, ⟨13, true, (28663/100000)⟩, ⟨136, true, (15321/125000)⟩, ⟨158, true, (491/1600)⟩, ⟨148, true, (147427/500000)⟩, ⟨135, true, (432249/1000000)⟩, ⟨349, true, (284363/1000000)⟩, ⟨89, true, (4369/25000)⟩, ⟨379, true, (13297/100000)⟩, ⟨369, true, (98363/1000000)⟩, ⟨57, true, (10063/100000)⟩, ⟨137, true, (137151/1000000)⟩, ⟨14, true, (125403/500000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨489, false, (1990252117/2772044000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 19, 21, 22, 25, 26, 33, 34, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 67, 68, 70, 71, 72, 73, 74, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 91, 92, 93, 94, 96, 98, 99, 100, 102, 103, 104, 105, 106] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [35, 44, 67, 69, 17, 43], ⟨789, true, (97367/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [11, 54, 13, 65, 32, 29], ⟨169, false, (288603/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [35, 51, 21, 66, 13, 24, 70], ⟨16, true, (257899/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [34, 47, 21, 24, 14, 71], ⟨17, true, (94089/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [34, 51, 56, 8, 79, 78, 15], ⟨37, true, (38071/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [35, 52, 57, 9, 14, 15], ⟨347, false, (560957/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [36, 53, 58, 10, 71, 21], ⟨137, true, (8651/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [37, 54, 59, 11, 23, 68, 38], ⟨379, false, (406053/1000000)⟩⟩]
def state5 : List Endpoint := [⟨379, false, (406053/1000000)⟩, ⟨137, true, (8651/62500)⟩, ⟨347, false, (560957/1000000)⟩, ⟨37, true, (38071/125000)⟩, ⟨17, true, (94089/1000000)⟩, ⟨16, true, (257899/1000000)⟩, ⟨169, false, (288603/500000)⟩, ⟨789, true, (97367/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [38, 55, 60, 12, 16, 37], ⟨478, false, (137473/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [39, 56, 61, 13, 63, 37], ⟨479, false, (93639/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [40, 57, 62, 14, 24, 23], ⟨178, true, (12153/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [2, 11, 61, 62, 86, 6, 84], ⟨36, true, (40347/250000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 6, 3,7, true⟩, [39, 54, 61, 62, 19, 70, 30], ⟨367, true, (126461/1000000)⟩⟩, ⟨.polynomial 32, [7, 3], ⟨349, false, (15807/20000)⟩⟩, ⟨.polynomial 33, [2, 86, 78], ⟨34, true, (86847/250000)⟩⟩, ⟨.polynomial 34, [35, 11, 62], ⟨15, true, (287719/1000000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (287719/1000000)⟩, ⟨34, true, (86847/250000)⟩, ⟨349, false, (15807/20000)⟩, ⟨367, true, (126461/1000000)⟩, ⟨36, true, (40347/250000)⟩, ⟨178, true, (12153/125000)⟩, ⟨479, false, (93639/250000)⟩, ⟨478, false, (137473/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 0, [12, 83, 60], ⟨19, true, (280089/1000000)⟩⟩, ⟨.polynomial 35, [81, 4, 68], ⟨347, true, (312461/1000000)⟩⟩, ⟨.polynomial 36, [24, 11, 65], ⟨135, true, (468327/1000000)⟩⟩, ⟨.polynomial 37, [12, 37, 63], ⟨139, true, (182193/500000)⟩⟩, ⟨.polynomial 1, [24, 72, 67], ⟨145, true, (5349/15625)⟩⟩, ⟨.polynomial 38, [73, 23, 65], ⟨149, true, (59549/200000)⟩⟩, ⟨.polynomial 39, [69, 23, 11], ⟨158, true, (87553/250000)⟩⟩, ⟨.polynomial 40, [12, 67, 22], ⟨189, true, (287591/1000000)⟩⟩]
def state7 : List Endpoint := [⟨189, true, (287591/1000000)⟩, ⟨158, true, (87553/250000)⟩, ⟨149, true, (59549/200000)⟩, ⟨145, true, (5349/15625)⟩, ⟨139, true, (182193/500000)⟩, ⟨135, true, (468327/1000000)⟩, ⟨347, true, (312461/1000000)⟩, ⟨19, true, (280089/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 41, [9, 2, 46, 40, 34], ⟨49, true, (3151/12500)⟩⟩, ⟨.polynomial 42, [36, 3, 8, 90, 56], ⟨14, true, (295967/1000000)⟩⟩, ⟨.polynomial 6, [91, 73, 7, 78, 56], ⟨137, true, (28849/200000)⟩⟩, ⟨.polynomial 43, [22, 72, 94, 33, 19], ⟨57, true, (124017/1000000)⟩⟩, ⟨.polynomial 44, [23, 72, 95, 1, 20], ⟨17, true, (102793/1000000)⟩⟩, ⟨.polynomial 44, [24, 73, 96, 2, 53], ⟨379, true, (42177/250000)⟩⟩, ⟨.polynomial 45, [12, 74, 0, 82, 35], ⟨479, true, (16829/125000)⟩⟩, ⟨.polynomial 46, [83, 32, 34, 78, 54], ⟨178, true, (21121/200000)⟩⟩]
def state8 : List Endpoint := [⟨178, true, (21121/200000)⟩, ⟨479, true, (16829/125000)⟩, ⟨379, true, (42177/250000)⟩, ⟨17, true, (102793/1000000)⟩, ⟨57, true, (124017/1000000)⟩, ⟨137, true, (28849/200000)⟩, ⟨14, true, (295967/1000000)⟩, ⟨49, true, (3151/12500)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨178, true, (21121/200000)⟩, ⟨479, true, (16829/125000)⟩, ⟨379, true, (42177/250000)⟩, ⟨17, true, (102793/1000000)⟩, ⟨57, true, (124017/1000000)⟩, ⟨137, true, (28849/200000)⟩, ⟨14, true, (295967/1000000)⟩, ⟨49, true, (3151/12500)⟩, ⟨189, true, (287591/1000000)⟩, ⟨158, true, (87553/250000)⟩, ⟨149, true, (59549/200000)⟩, ⟨145, true, (5349/15625)⟩, ⟨139, true, (182193/500000)⟩, ⟨135, true, (468327/1000000)⟩, ⟨15, true, (287719/1000000)⟩, ⟨34, true, (86847/250000)⟩, ⟨349, false, (15807/20000)⟩, ⟨36, true, (40347/250000)⟩, ⟨479, false, (93639/250000)⟩, ⟨347, false, (560957/1000000)⟩, ⟨37, true, (38071/125000)⟩, ⟨16, true, (257899/1000000)⟩, ⟨169, false, (288603/500000)⟩, ⟨678, true, (96401/1000000)⟩, ⟨478, true, (282401/1000000)⟩, ⟨137, false, (41547/125000)⟩, ⟨357, true, (236911/1000000)⟩, ⟨458, false, (249/1000)⟩, ⟨134, false, (173311/250000)⟩, ⟨13, true, (28663/100000)⟩, ⟨349, true, (284363/1000000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨148, false, (189/251)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 20, 22, 26, 27, 29, 30, 32, 35, 37, 38, 40, 42, 43, 48, 55, 56, 57, 58, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 91, 92, 94, 95, 96, 97, 98, 99, 102, 103, 104, 105, 106] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [30, 50, 2, 58, 18], ⟨359, true, (56247/500000)⟩⟩, ⟨.polynomial 48, [69, 22, 12, 18, 14, 73, 29], ⟨56, true, (188469/1000000)⟩⟩, ⟨.polynomial 49, [69, 71, 12, 22, 32, 5, 40], ⟨47, true, (14437/62500)⟩⟩, ⟨.polynomial 50, [0, 66, 27, 32, 74, 8, 31], ⟨78, true, (102901/500000)⟩⟩, ⟨.polynomial 51, [75, 16, 57, 33, 11, 67, 32], ⟨89, true, (147911/500000)⟩⟩, ⟨.polynomial 14, [67, 15, 53, 72, 66, 62, 41], ⟨369, true, (100679/1000000)⟩⟩, ⟨.polynomial 52, [19, 78, 20, 72, 35, 66, 52], ⟨146, true, (13829/125000)⟩⟩, ⟨.polynomial 53, [3, 58, 2, 59, 76, 16, 49], ⟨789, true, (120033/1000000)⟩⟩]
def state9 : List Endpoint := [⟨789, true, (120033/1000000)⟩, ⟨146, true, (13829/125000)⟩, ⟨369, true, (100679/1000000)⟩, ⟨89, true, (147911/500000)⟩, ⟨78, true, (102901/500000)⟩, ⟨47, true, (14437/62500)⟩, ⟨56, true, (188469/1000000)⟩, ⟨359, true, (56247/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [23, 60, 76, 11, 82, 64, 33], ⟨45, true, (5083/20000)⟩⟩, ⟨.polynomial 55, [24, 32, 6, 71, 29, 64, 28], ⟨68, true, (18561/125000)⟩⟩, ⟨.polynomial 56, [77, 58, 20, 72, 22, 65, 26], ⟨168, true, (127853/1000000)⟩⟩, ⟨.polynomial 57, [26, 19, 17, 72, 40, 64, 39], ⟨89, true, (299173/1000000)⟩⟩, ⟨.polynomial 58, [3, 83, 39], ⟨58, true, (5683/20000)⟩⟩, ⟨.polynomial 59, [85, 3, 68], ⟨48, true, (41811/125000)⟩⟩, ⟨.polynomial 19, [18, 17, 66], ⟨15, true, (31981/100000)⟩⟩, ⟨.polynomial 60, [18, 84, 64], ⟨19, true, (288793/1000000)⟩⟩]
def state10 : List Endpoint := [⟨19, true, (288793/1000000)⟩, ⟨15, true, (31981/100000)⟩, ⟨48, true, (41811/125000)⟩, ⟨58, true, (5683/20000)⟩, ⟨89, true, (299173/1000000)⟩, ⟨168, true, (127853/1000000)⟩, ⟨68, true, (18561/125000)⟩, ⟨45, true, (5083/20000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 20, [82, 10, 70], ⟨349, true, (286679/1000000)⟩⟩, ⟨.polynomial 61, [36, 19, 35], ⟨349, false, (153361/200000)⟩⟩, ⟨.polynomial 21, [44, 23, 70], ⟨135, true, (118539/250000)⟩⟩, ⟨.polynomial 22, [24, 21, 68], ⟨139, true, (405953/1000000)⟩⟩, ⟨.polynomial 62, [31, 47, 54], ⟨148, false, (372997/500000)⟩⟩, ⟨.polynomial 24, [14, 76, 10], ⟨148, true, (66297/200000)⟩⟩, ⟨.polynomial 25, [78, 23, 71], ⟨149, true, (40079/125000)⟩⟩, ⟨.polynomial 63, [23, 72, 15], ⟨189, true, (159319/500000)⟩⟩]
def state11 : List Endpoint := [⟨189, true, (159319/500000)⟩, ⟨149, true, (40079/125000)⟩, ⟨148, true, (66297/200000)⟩, ⟨148, false, (372997/500000)⟩, ⟨139, true, (405953/1000000)⟩, ⟨135, true, (118539/250000)⟩, ⟨349, false, (153361/200000)⟩, ⟨349, true, (286679/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 64, [51], ⟨158, true, (99/200)⟩⟩, ⟨.polynomial 65, [52], ⟨589, true, (1/5)⟩⟩, ⟨.polynomial 27, [6, 48], ⟨136, true, (88451/500000)⟩⟩, ⟨.polynomial 28, [12], ⟨13, true, (31981/100000)⟩⟩, ⟨.polynomial 29, [39], ⟨134, false, (10276/15625)⟩⟩, ⟨.polynomial 30, [10], ⟨345, false, (131461/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [77, 96, 102, 47, 33, 35, 86], ⟨167, true, (99763/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [75, 86, 21, 103, 16, 42, 6], ⟨156, true, (345889/1000000)⟩⟩]
def state12 : List Endpoint := [⟨156, true, (345889/1000000)⟩, ⟨167, true, (99763/1000000)⟩, ⟨345, false, (131461/250000)⟩, ⟨134, false, (10276/15625)⟩, ⟨13, true, (31981/100000)⟩, ⟨136, true, (88451/500000)⟩, ⟨589, true, (1/5)⟩, ⟨158, true, (99/200)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨156, true, (345889/1000000)⟩, ⟨167, true, (99763/1000000)⟩, ⟨345, false, (131461/250000)⟩, ⟨134, false, (10276/15625)⟩, ⟨13, true, (31981/100000)⟩, ⟨136, true, (88451/500000)⟩, ⟨589, true, (1/5)⟩, ⟨158, true, (99/200)⟩, ⟨189, true, (159319/500000)⟩, ⟨149, true, (40079/125000)⟩, ⟨148, true, (66297/200000)⟩, ⟨148, false, (372997/500000)⟩, ⟨135, true, (118539/250000)⟩, ⟨349, false, (153361/200000)⟩, ⟨349, true, (286679/1000000)⟩, ⟨19, true, (288793/1000000)⟩, ⟨48, true, (41811/125000)⟩, ⟨58, true, (5683/20000)⟩, ⟨89, true, (299173/1000000)⟩, ⟨168, true, (127853/1000000)⟩, ⟨68, true, (18561/125000)⟩, ⟨45, true, (5083/20000)⟩, ⟨146, true, (13829/125000)⟩, ⟨369, true, (100679/1000000)⟩, ⟨56, true, (188469/1000000)⟩, ⟨359, true, (56247/500000)⟩, ⟨379, true, (42177/250000)⟩, ⟨17, true, (102793/1000000)⟩, ⟨57, true, (124017/1000000)⟩, ⟨137, true, (28849/200000)⟩, ⟨14, true, (295967/1000000)⟩, ⟨145, true, (5349/15625)⟩, ⟨34, true, (86847/250000)⟩, ⟨479, false, (93639/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨489, true, (279/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 30, 31, 34, 35, 36, 37, 38, 43, 47, 50, 59, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [47, 58, 20, 72, 71, 60, 6], ⟨569, true, (21243/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [45, 53, 71, 28, 33, 69, 15], ⟨347, true, (329261/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [46, 54, 72, 29, 76, 14, 27], ⟨357, true, (257031/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [47, 55, 73, 30, 7, 44], ⟨137, false, (40657/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [48, 56, 74, 31, 25, 35, 64], ⟨457, true, (181081/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [49, 57, 75, 32, 77, 27, 62], ⟨467, true, (96783/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [50, 58, 76, 33, 22, 16, 62], ⟨478, true, (37771/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [51, 59, 77, 34, 31, 7, 6], ⟨567, true, (87647/500000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (87647/500000)⟩, ⟨478, true, (37771/125000)⟩, ⟨467, true, (96783/1000000)⟩, ⟨457, true, (181081/1000000)⟩, ⟨137, false, (40657/125000)⟩, ⟨357, true, (257031/1000000)⟩, ⟨347, true, (329261/1000000)⟩, ⟨569, true, (21243/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [52, 60, 78, 35, 25, 15, 14], ⟨578, true, (281357/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [53, 61, 79, 36, 29, 28, 60], ⟨678, true, (22477/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [54, 62, 80, 37, 28, 18], ⟨789, true, (132569/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [14, 33, 16, 78, 14], ⟨136, false, (28377/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [15, 34, 17, 79, 26, 21], ⟨469, true, (18713/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [16, 35, 18, 80, 54, 52], ⟨169, false, (561651/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [27, 1, 37, 81, 18, 44, 29], ⟨16, true, (293519/1000000)⟩⟩, ⟨.barycentric ⟨(3,9,1), 7, 0,1, true⟩, [56, 67, 41, 44, 19, 30], ⟨17, true, (103477/1000000)⟩⟩]
def state14 : List Endpoint := [⟨17, true, (103477/1000000)⟩, ⟨16, true, (293519/1000000)⟩, ⟨169, false, (561651/1000000)⟩, ⟨469, true, (18713/200000)⟩, ⟨136, false, (28377/62500)⟩, ⟨789, true, (132569/1000000)⟩, ⟨678, true, (22477/200000)⟩, ⟨578, true, (281357/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [56, 71, 75, 11, 48, 90, 20], ⟨37, true, (21323/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [57, 72, 76, 12, 19, 20], ⟨347, false, (530103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [58, 73, 77, 13, 86, 30], ⟨137, true, (145187/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [59, 74, 78, 14, 33, 44, 60], ⟨379, false, (402529/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [60, 75, 79, 15, 54, 31], ⟨478, false, (272579/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [61, 76, 80, 16, 31, 28], ⟨178, true, (133539/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [1, 12, 80, 16, 54, 5, 95], ⟨36, true, (93889/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,9, false⟩, [2, 13, 81, 17, 83, 76, 29], ⟨569, true, (22399/200000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (22399/200000)⟩, ⟨36, true, (93889/500000)⟩, ⟨178, true, (133539/1000000)⟩, ⟨478, false, (272579/500000)⟩, ⟨379, false, (402529/1000000)⟩, ⟨137, true, (145187/1000000)⟩, ⟨347, false, (530103/1000000)⟩, ⟨37, true, (21323/62500)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 32, [6, 57], ⟨349, false, (746879/1000000)⟩⟩, ⟨.polynomial 33, [2, 97, 92], ⟨34, true, (186889/500000)⟩⟩, ⟨.polynomial 34, [54, 10, 81], ⟨15, true, (160247/500000)⟩⟩, ⟨.polynomial 0, [11, 97, 79], ⟨19, true, (289477/1000000)⟩⟩, ⟨.polynomial 66, [95, 51, 15], ⟨349, true, (71811/250000)⟩⟩, ⟨.polynomial 36, [26, 10, 84], ⟨135, true, (247609/500000)⟩⟩, ⟨.polynomial 37, [11, 56, 82], ⟨139, true, (81379/200000)⟩⟩, ⟨.polynomial 1, [26, 90, 86], ⟨145, true, (367081/1000000)⟩⟩]
def state16 : List Endpoint := [⟨145, true, (367081/1000000)⟩, ⟨139, true, (81379/200000)⟩, ⟨135, true, (247609/500000)⟩, ⟨349, true, (71811/250000)⟩, ⟨19, true, (289477/1000000)⟩, ⟨15, true, (160247/500000)⟩, ⟨34, true, (186889/500000)⟩, ⟨349, false, (746879/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨145, true, (367081/1000000)⟩, ⟨139, true, (81379/200000)⟩, ⟨135, true, (247609/500000)⟩, ⟨349, true, (71811/250000)⟩, ⟨19, true, (289477/1000000)⟩, ⟨15, true, (160247/500000)⟩, ⟨34, true, (186889/500000)⟩, ⟨349, false, (746879/1000000)⟩, ⟨569, true, (22399/200000)⟩, ⟨36, true, (93889/500000)⟩, ⟨178, true, (133539/1000000)⟩, ⟨379, false, (402529/1000000)⟩, ⟨347, false, (530103/1000000)⟩, ⟨37, true, (21323/62500)⟩, ⟨16, true, (293519/1000000)⟩, ⟨169, false, (561651/1000000)⟩, ⟨469, true, (18713/200000)⟩, ⟨136, false, (28377/62500)⟩, ⟨789, true, (132569/1000000)⟩, ⟨678, true, (22477/200000)⟩, ⟨578, true, (281357/1000000)⟩, ⟨567, true, (87647/500000)⟩, ⟨478, true, (37771/125000)⟩, ⟨137, false, (40657/125000)⟩, ⟨357, true, (257031/1000000)⟩, ⟨347, true, (329261/1000000)⟩, ⟨167, true, (99763/1000000)⟩, ⟨134, false, (10276/15625)⟩, ⟨13, true, (31981/100000)⟩, ⟨589, true, (1/5)⟩, ⟨149, true, (40079/125000)⟩, ⟨48, true, (41811/125000)⟩, ⟨146, true, (13829/125000)⟩, ⟨369, true, (100679/1000000)⟩, ⟨14, true, (295967/1000000)⟩, ⟨479, false, (93639/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 28, 29, 30, 33, 35, 36, 38, 41, 48, 54, 55, 62, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 67, [58, 16, 53], ⟨489, true, (55913/200000)⟩⟩, ⟨.polynomial 68, [58, 22, 27], ⟨156, true, (368057/1000000)⟩⟩, ⟨.polynomial 39, [59, 22, 12], ⟨158, true, (63487/125000)⟩⟩, ⟨.polynomial 40, [13, 57, 21], ⟨189, true, (89777/250000)⟩⟩, ⟨.polynomial 69, [68, 37, 5, 67, 21], ⟨389, true, (103967/1000000)⟩⟩, ⟨.polynomial 41, [11, 35, 39, 8, 32], ⟨49, true, (38937/125000)⟩⟩, ⟨.polynomial 70, [73, 36, 9, 38, 33], ⟨469, true, (4683/50000)⟩⟩, ⟨.polynomial 42, [35, 37, 11, 75, 50], ⟨14, true, (326667/1000000)⟩⟩]
def state17 : List Endpoint := [⟨14, true, (326667/1000000)⟩, ⟨469, true, (4683/50000)⟩, ⟨49, true, (38937/125000)⟩, ⟨389, true, (103967/1000000)⟩, ⟨189, true, (89777/250000)⟩, ⟨158, true, (63487/125000)⟩, ⟨156, true, (368057/1000000)⟩, ⟨489, true, (55913/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 6, [76, 65, 10, 67, 50], ⟨137, true, (14859/100000)⟩⟩, ⟨.polynomial 43, [22, 64, 79, 33, 20], ⟨57, true, (138207/1000000)⟩⟩, ⟨.polynomial 44, [23, 64, 80, 1, 21], ⟨17, true, (113153/1000000)⟩⟩, ⟨.polynomial 44, [24, 65, 81, 2, 49], ⟨379, true, (184099/1000000)⟩⟩, ⟨.polynomial 45, [37, 66, 0, 71, 35], ⟨479, true, (4587/31250)⟩⟩, ⟨.polynomial 46, [72, 33, 35, 70, 50], ⟨178, true, (139297/1000000)⟩⟩, ⟨.polynomial 71, [15, 43, 9, 70, 53], ⟨359, true, (131953/1000000)⟩⟩, ⟨.polynomial 48, [84, 29, 15, 24, 17, 86, 42], ⟨56, true, (229959/1000000)⟩⟩]
def state18 : List Endpoint := [⟨56, true, (229959/1000000)⟩, ⟨359, true, (131953/1000000)⟩, ⟨178, true, (139297/1000000)⟩, ⟨479, true, (4587/31250)⟩, ⟨379, true, (184099/1000000)⟩, ⟨17, true, (113153/1000000)⟩, ⟨57, true, (138207/1000000)⟩, ⟨137, true, (14859/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 72, [46, 25, 17, 87, 19, 30, 43], ⟨69, true, (55457/200000)⟩⟩, ⟨.polynomial 49, [85, 87, 47, 30, 20, 6, 60], ⟨47, true, (65711/250000)⟩⟩, ⟨.polynomial 50, [0, 82, 40, 46, 49, 9, 45], ⟨78, true, (1623/6250)⟩⟩, ⟨.polynomial 51, [50, 20, 18, 47, 13, 83, 46], ⟨89, true, (193471/500000)⟩⟩, ⟨.polynomial 52, [22, 91, 25, 87, 48, 82, 71], ⟨146, true, (30121/250000)⟩⟩, ⟨.polynomial 53, [2, 77, 1, 78, 91, 18, 68], ⟨789, true, (40671/250000)⟩⟩, ⟨.polynomial 73, [85, 78, 75, 24, 17, 20, 62], ⟨369, true, (110767/1000000)⟩⟩, ⟨.polynomial 74, [29, 20, 15, 88, 51, 84, 50], ⟨58, true, (95019/250000)⟩⟩]
def state19 : List Endpoint := [⟨58, true, (95019/250000)⟩, ⟨369, true, (110767/1000000)⟩, ⟨789, true, (40671/250000)⟩, ⟨146, true, (30121/250000)⟩, ⟨89, true, (193471/500000)⟩, ⟨78, true, (1623/6250)⟩, ⟨47, true, (65711/250000)⟩, ⟨69, true, (55457/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 54, [30, 81, 93, 13, 97, 83, 47], ⟨45, true, (271193/1000000)⟩⟩, ⟨.polynomial 55, [31, 44, 7, 88, 38, 83, 37], ⟨68, true, (185209/1000000)⟩⟩, ⟨.polynomial 56, [94, 79, 56, 89, 27, 84, 33], ⟨168, true, (71719/500000)⟩⟩, ⟨.polynomial 57, [33, 23, 19, 22, 55, 26, 54], ⟨89, true, (97921/250000)⟩⟩, ⟨.polynomial 59, [99, 2, 86], ⟨48, true, (371209/1000000)⟩⟩, ⟨.polynomial 19, [19, 18, 86], ⟨15, true, (8609/25000)⟩⟩, ⟨.polynomial 60, [19, 100, 84], ⟨19, true, (299153/1000000)⟩⟩, ⟨.polynomial 20, [98, 8, 24], ⟨349, true, (297427/1000000)⟩⟩]
def state20 : List Endpoint := [⟨349, true, (297427/1000000)⟩, ⟨19, true, (299153/1000000)⟩, ⟨15, true, (8609/25000)⟩, ⟨48, true, (371209/1000000)⟩, ⟨89, true, (97921/250000)⟩, ⟨168, true, (71719/500000)⟩, ⟨68, true, (185209/1000000)⟩, ⟨45, true, (271193/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨349, true, (297427/1000000)⟩, ⟨19, true, (299153/1000000)⟩, ⟨15, true, (8609/25000)⟩, ⟨48, true, (371209/1000000)⟩, ⟨89, true, (97921/250000)⟩, ⟨168, true, (71719/500000)⟩, ⟨68, true, (185209/1000000)⟩, ⟨45, true, (271193/1000000)⟩, ⟨58, true, (95019/250000)⟩, ⟨369, true, (110767/1000000)⟩, ⟨789, true, (40671/250000)⟩, ⟨146, true, (30121/250000)⟩, ⟨69, true, (55457/200000)⟩, ⟨56, true, (229959/1000000)⟩, ⟨359, true, (131953/1000000)⟩, ⟨178, true, (139297/1000000)⟩, ⟨479, true, (4587/31250)⟩, ⟨379, true, (184099/1000000)⟩, ⟨17, true, (113153/1000000)⟩, ⟨137, true, (14859/100000)⟩, ⟨14, true, (326667/1000000)⟩, ⟨469, true, (4683/50000)⟩, ⟨145, true, (367081/1000000)⟩, ⟨34, true, (186889/500000)⟩, ⟨569, true, (22399/200000)⟩, ⟨36, true, (93889/500000)⟩, ⟨347, false, (530103/1000000)⟩, ⟨169, false, (561651/1000000)⟩, ⟨578, true, (281357/1000000)⟩, ⟨357, true, (257031/1000000)⟩, ⟨589, true, (1/5)⟩, ⟨479, false, (93639/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 32, 38, 40, 41, 44, 47, 52, 56, 61, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 61, [26, 17, 31], ⟨349, false, (9007/12500)⟩⟩, ⟨.polynomial 21, [30, 20, 54], ⟨135, true, (498621/1000000)⟩⟩, ⟨.polynomial 22, [21, 19, 52], ⟨139, true, (425689/1000000)⟩⟩, ⟨.polynomial 62, [25, 35, 39], ⟨148, false, (721249/1000000)⟩⟩, ⟨.polynomial 24, [15, 58, 9], ⟨148, true, (178461/500000)⟩⟩, ⟨.polynomial 25, [60, 21, 55], ⟨149, true, (20799/62500)⟩⟩, ⟨.polynomial 75, [60, 27, 55], ⟨489, true, (13983/50000)⟩⟩, ⟨.polynomial 26, [60, 35, 22], ⟨158, true, (256827/500000)⟩⟩]
def state21 : List Endpoint := [⟨158, true, (256827/500000)⟩, ⟨489, true, (13983/50000)⟩, ⟨149, true, (20799/62500)⟩, ⟨148, true, (178461/500000)⟩, ⟨148, false, (721249/1000000)⟩, ⟨139, true, (425689/1000000)⟩, ⟨135, true, (498621/1000000)⟩, ⟨349, false, (9007/12500)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [23, 58, 18], ⟨189, true, (394981/1000000)⟩⟩, ⟨.polynomial 27, [6, 36], ⟨136, true, (7679/40000)⟩⟩, ⟨.polynomial 28, [12], ⟨13, true, (8609/25000)⟩⟩, ⟨.polynomial 29, [33], ⟨134, false, (632919/1000000)⟩⟩, ⟨.polynomial 30, [10], ⟨345, false, (501379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [61, 75, 79, 38, 31, 32, 68], ⟨167, true, (6337/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [62, 76, 80, 39, 15, 11, 8], ⟨169, true, (320697/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [60, 69, 21, 81, 17, 37, 7], ⟨156, true, (370857/1000000)⟩⟩]
def state22 : List Endpoint := [⟨156, true, (370857/1000000)⟩, ⟨169, true, (320697/1000000)⟩, ⟨167, true, (6337/62500)⟩, ⟨345, false, (501379/1000000)⟩, ⟨134, false, (632919/1000000)⟩, ⟨13, true, (8609/25000)⟩, ⟨136, true, (7679/40000)⟩, ⟨189, true, (394981/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [58, 66, 81, 34, 39, 79, 16], ⟨347, true, (17053/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [59, 67, 82, 35, 85, 15, 31], ⟨357, true, (273389/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [60, 68, 83, 36, 7, 57], ⟨137, false, (319989/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [61, 69, 84, 37, 26, 41, 75], ⟨457, true, (5939/31250)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [62, 70, 85, 38, 86, 31, 41], ⟨467, true, (99069/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [63, 71, 86, 39, 24, 16, 14], ⟨478, true, (315883/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [64, 72, 87, 40, 35, 6, 46], ⟨567, true, (96427/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [65, 73, 88, 41, 31, 15, 53], ⟨578, true, (38243/125000)⟩⟩]
def state23 : List Endpoint := [⟨578, true, (38243/125000)⟩, ⟨567, true, (96427/500000)⟩, ⟨478, true, (315883/1000000)⟩, ⟨467, true, (99069/1000000)⟩, ⟨457, true, (5939/31250)⟩, ⟨137, false, (319989/1000000)⟩, ⟨357, true, (273389/1000000)⟩, ⟨347, true, (17053/50000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [66, 74, 89, 42, 30, 29, 73], ⟨678, true, (123609/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [67, 75, 90, 43, 37, 10], ⟨679, true, (64157/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [68, 76, 91, 44, 30, 17], ⟨789, true, (84401/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [15, 38, 17, 89, 15], ⟨136, false, (83887/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [16, 39, 18, 90, 28, 22], ⟨469, true, (105517/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [17, 40, 19, 91, 68, 66], ⟨169, false, (138477/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [29, 1, 39, 92, 19, 50, 31], ⟨16, true, (155001/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,3, false⟩, [69, 84, 86, 11, 54, 99, 20], ⟨37, true, (5657/15625)⟩⟩]
def state24 : List Endpoint := [⟨37, true, (5657/15625)⟩, ⟨16, true, (155001/500000)⟩, ⟨169, false, (138477/250000)⟩, ⟨469, true, (105517/1000000)⟩, ⟨136, false, (83887/200000)⟩, ⟨789, true, (84401/500000)⟩, ⟨679, true, (64157/500000)⟩, ⟨678, true, (123609/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [70, 85, 87, 12, 19, 20], ⟨347, false, (254701/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [71, 86, 88, 13, 96, 31], ⟨137, true, (7457/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [72, 87, 89, 14, 34, 48, 73], ⟨379, false, (397649/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [73, 88, 90, 15, 67, 31], ⟨478, false, (528409/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [74, 89, 91, 16, 31, 28], ⟨178, true, (140663/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [1, 12, 91, 16, 60, 5, 104], ⟨36, true, (206033/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 5,9, false⟩, [2, 13, 92, 17, 94, 89, 68], ⟨569, true, (5653/50000)⟩⟩, ⟨.polynomial 33, [1, 105, 101], ⟨34, true, (392033/1000000)⟩⟩]
def state25 : List Endpoint := [⟨34, true, (392033/1000000)⟩, ⟨569, true, (5653/50000)⟩, ⟨36, true, (206033/1000000)⟩, ⟨178, true, (140663/1000000)⟩, ⟨478, false, (528409/1000000)⟩, ⟨379, false, (397649/1000000)⟩, ⟨137, true, (7457/50000)⟩, ⟨347, false, (254701/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨34, true, (392033/1000000)⟩, ⟨569, true, (5653/50000)⟩, ⟨36, true, (206033/1000000)⟩, ⟨178, true, (140663/1000000)⟩, ⟨379, false, (397649/1000000)⟩, ⟨137, true, (7457/50000)⟩, ⟨347, false, (254701/500000)⟩, ⟨37, true, (5657/15625)⟩, ⟨16, true, (155001/500000)⟩, ⟨169, false, (138477/250000)⟩, ⟨469, true, (105517/1000000)⟩, ⟨136, false, (83887/200000)⟩, ⟨789, true, (84401/500000)⟩, ⟨679, true, (64157/500000)⟩, ⟨678, true, (123609/1000000)⟩, ⟨578, true, (38243/125000)⟩, ⟨567, true, (96427/500000)⟩, ⟨478, true, (315883/1000000)⟩, ⟨457, true, (5939/31250)⟩, ⟨137, false, (319989/1000000)⟩, ⟨357, true, (273389/1000000)⟩, ⟨347, true, (17053/50000)⟩, ⟨167, true, (6337/62500)⟩, ⟨134, false, (632919/1000000)⟩, ⟨13, true, (8609/25000)⟩, ⟨149, true, (20799/62500)⟩, ⟨19, true, (299153/1000000)⟩, ⟨15, true, (8609/25000)⟩, ⟨48, true, (371209/1000000)⟩, ⟨369, true, (110767/1000000)⟩, ⟨146, true, (30121/250000)⟩, ⟨379, true, (184099/1000000)⟩, ⟨14, true, (326667/1000000)⟩, ⟨589, true, (1/5)⟩, ⟨479, false, (93639/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 26, 28, 29, 34, 41, 42, 43, 49, 51, 57, 60, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 66, [64, 29, 10], ⟨349, true, (77321/250000)⟩⟩, ⟨.polynomial 36, [21, 6, 56], ⟨135, true, (515529/1000000)⟩⟩, ⟨.polynomial 37, [7, 33, 54], ⟨139, true, (426239/1000000)⟩⟩, ⟨.polynomial 1, [21, 60, 58], ⟨145, true, (23503/62500)⟩⟩, ⟨.polynomial 67, [60, 14, 55], ⟨489, true, (291517/1000000)⟩⟩, ⟨.polynomial 68, [60, 21, 27], ⟨156, true, (193623/500000)⟩⟩, ⟨.polynomial 39, [61, 21, 9], ⟨158, true, (539607/1000000)⟩⟩, ⟨.polynomial 76, [29, 59, 20], ⟨169, true, (161353/500000)⟩⟩]
def state26 : List Endpoint := [⟨169, true, (161353/500000)⟩, ⟨158, true, (539607/1000000)⟩, ⟨156, true, (193623/500000)⟩, ⟨489, true, (291517/1000000)⟩, ⟨145, true, (23503/62500)⟩, ⟨139, true, (426239/1000000)⟩, ⟨135, true, (515529/1000000)⟩, ⟨349, true, (77321/250000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [11, 60, 20], ⟨189, true, (80493/200000)⟩⟩, ⟨.polynomial 77, [9, 6, 33, 8, 32], ⟨39, true, (43229/100000)⟩⟩, ⟨.polynomial 78, [76, 72, 73, 8, 33], ⟨358, true, (46949/500000)⟩⟩, ⟨.polynomial 69, [73, 40, 8, 72, 22], ⟨389, true, (29767/250000)⟩⟩, ⟨.polynomial 79, [12, 8, 44, 78, 35], ⟨45, true, (29667/100000)⟩⟩, ⟨.polynomial 41, [13, 38, 45, 12, 36], ⟨49, true, (365757/1000000)⟩⟩, ⟨.polynomial 70, [78, 39, 13, 44, 37], ⟨469, true, (53887/500000)⟩⟩, ⟨.polynomial 42, [39, 40, 41, 80, 57], ⟨14, true, (350091/1000000)⟩⟩]
def state27 : List Endpoint := [⟨14, true, (350091/1000000)⟩, ⟨469, true, (53887/500000)⟩, ⟨49, true, (365757/1000000)⟩, ⟨45, true, (29667/100000)⟩, ⟨389, true, (29767/250000)⟩, ⟨358, true, (46949/500000)⟩, ⟨39, true, (43229/100000)⟩, ⟨189, true, (80493/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 6, [81, 71, 14, 73, 57], ⟨137, true, (2373/15625)⟩⟩, ⟨.polynomial 43, [24, 70, 84, 37, 21], ⟨57, true, (37153/250000)⟩⟩, ⟨.polynomial 44, [25, 70, 85, 1, 22], ⟨17, true, (1878/15625)⟩⟩, ⟨.polynomial 44, [26, 71, 86, 2, 56], ⟨379, true, (193181/1000000)⟩⟩, ⟨.polynomial 45, [41, 72, 0, 77, 39], ⟨479, true, (155269/1000000)⟩⟩, ⟨.polynomial 46, [78, 36, 38, 76, 57], ⟨178, true, (3711/25000)⟩⟩, ⟨.polynomial 71, [19, 55, 10, 76, 60], ⟨359, true, (27919/200000)⟩⟩, ⟨.polynomial 48, [89, 31, 19, 25, 21, 91, 46], ⟨56, true, (129329/500000)⟩⟩]
def state28 : List Endpoint := [⟨56, true, (129329/500000)⟩, ⟨359, true, (27919/200000)⟩, ⟨178, true, (3711/25000)⟩, ⟨479, true, (155269/1000000)⟩, ⟨379, true, (193181/1000000)⟩, ⟨17, true, (1878/15625)⟩, ⟨57, true, (37153/250000)⟩, ⟨137, true, (2373/15625)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 49, [89, 91, 49, 31, 23, 5, 66], ⟨47, true, (71423/250000)⟩⟩, ⟨.polynomial 50, [0, 87, 42, 49, 53, 8, 48], ⟨78, true, (151459/500000)⟩⟩, ⟨.polynomial 51, [54, 23, 21, 50, 12, 88, 49], ⟨89, true, (462343/1000000)⟩⟩, ⟨.polynomial 52, [25, 95, 54, 91, 51, 87, 77], ⟨146, true, (3993/31250)⟩⟩, ⟨.polynomial 53, [2, 82, 1, 83, 95, 21, 74], ⟨789, true, (18387/100000)⟩⟩, ⟨.polynomial 73, [90, 83, 80, 27, 17, 23, 68], ⟨369, true, (122361/1000000)⟩⟩, ⟨.polynomial 74, [30, 23, 14, 19, 54, 89, 53], ⟨58, true, (436773/1000000)⟩⟩, ⟨.polynomial 55, [31, 45, 6, 92, 38, 87, 37], ⟨68, true, (26673/125000)⟩⟩]
def state29 : List Endpoint := [⟨68, true, (26673/125000)⟩, ⟨58, true, (436773/1000000)⟩, ⟨369, true, (122361/1000000)⟩, ⟨789, true, (18387/100000)⟩, ⟨146, true, (3993/31250)⟩, ⟨89, true, (462343/1000000)⟩, ⟨78, true, (151459/500000)⟩, ⟨47, true, (71423/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨68, true, (26673/125000)⟩, ⟨58, true, (436773/1000000)⟩, ⟨369, true, (122361/1000000)⟩, ⟨789, true, (18387/100000)⟩, ⟨146, true, (3993/31250)⟩, ⟨56, true, (129329/500000)⟩, ⟨359, true, (27919/200000)⟩, ⟨178, true, (3711/25000)⟩, ⟨479, true, (155269/1000000)⟩, ⟨379, true, (193181/1000000)⟩, ⟨17, true, (1878/15625)⟩, ⟨57, true, (37153/250000)⟩, ⟨137, true, (2373/15625)⟩, ⟨14, true, (350091/1000000)⟩, ⟨469, true, (53887/500000)⟩, ⟨45, true, (29667/100000)⟩, ⟨389, true, (29767/250000)⟩, ⟨39, true, (43229/100000)⟩, ⟨189, true, (80493/200000)⟩, ⟨169, true, (161353/500000)⟩, ⟨489, true, (291517/1000000)⟩, ⟨145, true, (23503/62500)⟩, ⟨34, true, (392033/1000000)⟩, ⟨569, true, (5653/50000)⟩, ⟨347, false, (254701/500000)⟩, ⟨169, false, (138477/250000)⟩, ⟨578, true, (38243/125000)⟩, ⟨357, true, (273389/1000000)⟩, ⟨134, false, (632919/1000000)⟩, ⟨13, true, (8609/25000)⟩, ⟨149, true, (20799/62500)⟩, ⟨19, true, (299153/1000000)⟩, ⟨589, true, (1/5)⟩, ⟨479, false, (93639/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨138, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 27, 28, 32, 33, 38, 41, 47, 52, 55, 56, 57, 58, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 80, [13, 49, 30, 0, 31, 54, 46], ⟨168, true, (78271/500000)⟩⟩, ⟨.polynomial 81, [23, 20, 14, 3, 30, 15, 29], ⟨69, true, (65241/200000)⟩⟩, ⟨.polynomial 57, [24, 20, 15, 18, 31, 22, 30], ⟨89, true, (236879/500000)⟩⟩, ⟨.polynomial 59, [68, 3, 57], ⟨48, true, (49923/125000)⟩⟩, ⟨.polynomial 19, [15, 14, 57], ⟨15, true, (90451/250000)⟩⟩, ⟨.polynomial 60, [15, 69, 55], ⟨19, true, (19137/62500)⟩⟩, ⟨.polynomial 20, [67, 8, 20], ⟨349, true, (64627/200000)⟩⟩, ⟨.polynomial 61, [31, 16, 40], ⟨349, false, (690777/1000000)⟩⟩]
def state30 : List Endpoint := [⟨349, false, (690777/1000000)⟩, ⟨349, true, (64627/200000)⟩, ⟨19, true, (19137/62500)⟩, ⟨15, true, (90451/250000)⟩, ⟨48, true, (49923/125000)⟩, ⟨89, true, (236879/500000)⟩, ⟨69, true, (65241/200000)⟩, ⟨168, true, (78271/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 21, [35, 20, 61], ⟨135, true, (518261/1000000)⟩⟩, ⟨.polynomial 22, [21, 18, 59], ⟨139, true, (438053/1000000)⟩⟩, ⟨.polynomial 62, [31, 44, 48], ⟨148, false, (356141/500000)⟩⟩, ⟨.polynomial 24, [15, 65, 10], ⟨148, true, (188659/500000)⟩⟩, ⟨.polynomial 25, [67, 20, 62], ⟨149, true, (341269/1000000)⟩⟩, ⟨.polynomial 75, [67, 27, 62], ⟨489, true, (146887/500000)⟩⟩, ⟨.polynomial 26, [67, 40, 21], ⟨158, true, (68423/125000)⟩⟩, ⟨.polynomial 63, [22, 65, 18], ⟨189, true, (42531/100000)⟩⟩]
def state31 : List Endpoint := [⟨189, true, (42531/100000)⟩, ⟨158, true, (68423/125000)⟩, ⟨489, true, (146887/500000)⟩, ⟨149, true, (341269/1000000)⟩, ⟨148, true, (188659/500000)⟩, ⟨148, false, (356141/500000)⟩, ⟨139, true, (438053/1000000)⟩, ⟨135, true, (518261/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 27, [6, 41], ⟨136, true, (200867/1000000)⟩⟩, ⟨.polynomial 28, [12], ⟨13, true, (90451/250000)⟩⟩, ⟨.polynomial 29, [39], ⟨134, false, (38997/62500)⟩⟩, ⟨.polynomial 30, [10], ⟨345, false, (481739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [67, 74, 20, 85, 15, 41, 5], ⟨156, true, (388761/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [68, 75, 21, 86, 31, 76, 28], ⟨167, true, (20641/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [69, 76, 22, 87, 16, 9, 6], ⟨169, true, (82711/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [67, 73, 87, 33, 45, 85, 16], ⟨347, true, (89913/250000)⟩⟩]
def state32 : List Endpoint := [⟨347, true, (89913/250000)⟩, ⟨169, true, (82711/250000)⟩, ⟨167, true, (20641/200000)⟩, ⟨156, true, (388761/1000000)⟩, ⟨345, false, (481739/1000000)⟩, ⟨134, false, (38997/62500)⟩, ⟨13, true, (90451/250000)⟩, ⟨136, true, (200867/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [68, 74, 88, 34, 91, 15, 30], ⟨357, true, (140983/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [69, 75, 89, 35, 7, 66], ⟨137, false, (63249/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [70, 76, 90, 36, 92, 85, 42], ⟨378, true, (100229/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [71, 77, 91, 37, 42, 48, 83], ⟨457, true, (197439/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [72, 78, 92, 38, 93, 32, 42], ⟨467, true, (104559/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [73, 79, 93, 39, 25, 17, 15], ⟨478, true, (167181/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [74, 80, 94, 40, 35, 9, 53], ⟨567, true, (101731/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [75, 81, 95, 41, 32, 16, 63], ⟨578, true, (325347/1000000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (325347/1000000)⟩, ⟨567, true, (101731/500000)⟩, ⟨478, true, (167181/500000)⟩, ⟨467, true, (104559/1000000)⟩, ⟨457, true, (197439/1000000)⟩, ⟨378, true, (100229/1000000)⟩, ⟨137, false, (63249/200000)⟩, ⟨357, true, (140983/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [76, 82, 96, 42, 32, 31, 81], ⟨678, true, (66233/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [77, 83, 97, 43, 31, 10], ⟨679, true, (140989/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [78, 84, 98, 44, 31, 18], ⟨789, true, (192921/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [16, 39, 18, 96, 16], ⟨136, false, (50397/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [17, 40, 19, 97, 29, 23], ⟨469, true, (117039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 1,9, false⟩, [18, 41, 20, 98, 78, 76], ⟨169, false, (275161/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [30, 1, 40, 99, 20, 51, 32], ⟨16, true, (32339/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [79, 92, 94, 11, 19, 20], ⟨347, false, (500159/1000000)⟩⟩]
def state34 : List Endpoint := [⟨347, false, (500159/1000000)⟩, ⟨16, true, (32339/100000)⟩, ⟨169, false, (275161/500000)⟩, ⟨469, true, (117039/1000000)⟩, ⟨136, false, (50397/125000)⟩, ⟨789, true, (192921/1000000)⟩, ⟨679, true, (140989/1000000)⟩, ⟨678, true, (66233/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨347, false, (500159/1000000)⟩, ⟨16, true, (32339/100000)⟩, ⟨169, false, (275161/500000)⟩, ⟨469, true, (117039/1000000)⟩, ⟨136, false, (50397/125000)⟩, ⟨789, true, (192921/1000000)⟩, ⟨679, true, (140989/1000000)⟩, ⟨678, true, (66233/500000)⟩, ⟨578, true, (325347/1000000)⟩, ⟨567, true, (101731/500000)⟩, ⟨478, true, (167181/500000)⟩, ⟨467, true, (104559/1000000)⟩, ⟨457, true, (197439/1000000)⟩, ⟨378, true, (100229/1000000)⟩, ⟨137, false, (63249/200000)⟩, ⟨357, true, (140983/500000)⟩, ⟨347, true, (89913/250000)⟩, ⟨167, true, (20641/200000)⟩, ⟨134, false, (38997/62500)⟩, ⟨13, true, (90451/250000)⟩, ⟨136, true, (200867/1000000)⟩, ⟨158, true, (68423/125000)⟩, ⟨489, true, (146887/500000)⟩, ⟨149, true, (341269/1000000)⟩, ⟨148, true, (188659/500000)⟩, ⟨148, false, (356141/500000)⟩, ⟨135, true, (518261/1000000)⟩, ⟨349, true, (64627/200000)⟩, ⟨19, true, (19137/62500)⟩, ⟨48, true, (49923/125000)⟩, ⟨89, true, (236879/500000)⟩, ⟨369, true, (122361/1000000)⟩, ⟨146, true, (3993/31250)⟩, ⟨359, true, (27919/200000)⟩, ⟨479, true, (155269/1000000)⟩, ⟨379, true, (193181/1000000)⟩, ⟨14, true, (350091/1000000)⟩, ⟨389, true, (29767/250000)⟩, ⟨39, true, (43229/100000)⟩, ⟨34, true, (392033/1000000)⟩, ⟨589, true, (1/5)⟩, ⟨479, false, (93639/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨457, false, (194791/500000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨145, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21, 22, 23, 25, 26, 27, 28, 29, 31, 33, 34, 36, 37, 42, 44, 46, 48, 49, 53, 56, 57, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [48, 61, 63, 12, 69, 26], ⟨137, true, (152313/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [49, 62, 64, 13, 28, 34, 50], ⟨379, false, (19613/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [50, 63, 65, 14, 44, 27], ⟨478, false, (26117/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [51, 64, 66, 15, 27, 24], ⟨178, true, (149409/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [52, 65, 67, 16, 26, 44, 49], ⟨789, false, (96811/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [52, 63, 39, 68, 44, 24, 43], ⟨37, true, (378077/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [3, 13, 68, 17, 45, 0, 79], ⟨36, true, (219591/1000000)⟩⟩, ⟨.polynomial 33, [0, 79, 75], ⟨34, true, (405591/1000000)⟩⟩]
def state35 : List Endpoint := [⟨34, true, (405591/1000000)⟩, ⟨36, true, (219591/1000000)⟩, ⟨37, true, (378077/1000000)⟩, ⟨789, false, (96811/250000)⟩, ⟨178, true, (149409/1000000)⟩, ⟨478, false, (26117/50000)⟩, ⟨379, false, (19613/50000)⟩, ⟨137, true, (152313/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 66, [76, 39, 11], ⟨349, true, (831/2500)⟩⟩, ⟨.polynomial 36, [24, 8, 70], ⟨135, true, (527279/1000000)⟩⟩, ⟨.polynomial 37, [9, 45, 68], ⟨139, true, (219247/500000)⟩⟩, ⟨.polynomial 1, [23, 74, 72], ⟨145, true, (383439/1000000)⟩⟩, ⟨.polynomial 67, [74, 15, 69], ⟨489, true, (303039/1000000)⟩⟩, ⟨.polynomial 68, [74, 22, 30], ⟨156, true, (399667/1000000)⟩⟩, ⟨.polynomial 39, [75, 22, 10], ⟨158, true, (141939/250000)⟩⟩, ⟨.polynomial 76, [32, 73, 21], ⟨169, true, (168597/500000)⟩⟩]
def state36 : List Endpoint := [⟨169, true, (168597/500000)⟩, ⟨158, true, (141939/250000)⟩, ⟨156, true, (399667/1000000)⟩, ⟨489, true, (303039/1000000)⟩, ⟨145, true, (383439/1000000)⟩, ⟨139, true, (219247/500000)⟩, ⟨135, true, (527279/1000000)⟩, ⟨349, true, (831/2500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 40, [12, 74, 21], ⟨189, true, (43533/100000)⟩⟩, ⟨.polynomial 77, [9, 6, 36, 8, 35], ⟨39, true, (477781/1000000)⟩⟩, ⟨.polynomial 82, [37, 55, 91, 7, 74], ⟨138, true, (12489/125000)⟩⟩, ⟨.polynomial 78, [89, 0, 86, 9, 37], ⟨358, true, (98367/1000000)⟩⟩, ⟨.polynomial 69, [1, 51, 9, 86, 24], ⟨389, true, (131469/1000000)⟩⟩, ⟨.polynomial 79, [13, 9, 57, 91, 39], ⟨45, true, (159273/500000)⟩⟩, ⟨.polynomial 41, [14, 45, 58, 13, 40], ⟨49, true, (204171/500000)⟩⟩, ⟨.polynomial 70, [91, 46, 14, 55, 41], ⟨469, true, (14867/125000)⟩⟩]
def state37 : List Endpoint := [⟨469, true, (14867/125000)⟩, ⟨49, true, (204171/500000)⟩, ⟨45, true, (159273/500000)⟩, ⟨389, true, (131469/1000000)⟩, ⟨358, true, (98367/1000000)⟩, ⟨138, true, (12489/125000)⟩, ⟨39, true, (477781/1000000)⟩, ⟨189, true, (43533/100000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 42, [43, 47, 52, 93, 73], ⟨14, true, (367283/1000000)⟩⟩, ⟨.polynomial 6, [94, 86, 15, 88, 73], ⟨137, true, (153771/1000000)⟩⟩, ⟨.polynomial 43, [20, 85, 97, 41, 24], ⟨57, true, (19561/125000)⟩⟩, ⟨.polynomial 44, [21, 85, 98, 1, 25], ⟨17, true, (63047/500000)⟩⟩, ⟨.polynomial 44, [22, 86, 99, 2, 72], ⟨379, true, (199921/1000000)⟩⟩, ⟨.polynomial 45, [45, 87, 0, 92, 43], ⟨479, true, (41139/250000)⟩⟩, ⟨.polynomial 46, [93, 38, 40, 91, 73], ⟨178, true, (39371/250000)⟩⟩, ⟨.polynomial 83, [102, 71, 61, 90, 26], ⟨59, true, (10113/62500)⟩⟩]
def state38 : List Endpoint := [⟨59, true, (10113/62500)⟩, ⟨178, true, (39371/250000)⟩, ⟨479, true, (41139/250000)⟩, ⟨379, true, (199921/1000000)⟩, ⟨17, true, (63047/500000)⟩, ⟨57, true, (19561/125000)⟩, ⟨137, true, (153771/1000000)⟩, ⟨14, true, (367283/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨59, true, (10113/62500)⟩, ⟨178, true, (39371/250000)⟩, ⟨479, true, (41139/250000)⟩, ⟨379, true, (199921/1000000)⟩, ⟨17, true, (63047/500000)⟩, ⟨57, true, (19561/125000)⟩, ⟨137, true, (153771/1000000)⟩, ⟨14, true, (367283/1000000)⟩, ⟨469, true, (14867/125000)⟩, ⟨49, true, (204171/500000)⟩, ⟨45, true, (159273/500000)⟩, ⟨389, true, (131469/1000000)⟩, ⟨358, true, (98367/1000000)⟩, ⟨138, true, (12489/125000)⟩, ⟨39, true, (477781/1000000)⟩, ⟨189, true, (43533/100000)⟩, ⟨169, true, (168597/500000)⟩, ⟨158, true, (141939/250000)⟩, ⟨156, true, (399667/1000000)⟩, ⟨489, true, (303039/1000000)⟩, ⟨145, true, (383439/1000000)⟩, ⟨139, true, (219247/500000)⟩, ⟨135, true, (527279/1000000)⟩, ⟨349, true, (831/2500)⟩, ⟨34, true, (405591/1000000)⟩, ⟨36, true, (219591/1000000)⟩, ⟨37, true, (378077/1000000)⟩, ⟨347, false, (500159/1000000)⟩, ⟨16, true, (32339/100000)⟩, ⟨169, false, (275161/500000)⟩, ⟨678, true, (66233/500000)⟩, ⟨578, true, (325347/1000000)⟩, ⟨478, true, (167181/500000)⟩, ⟨378, true, (100229/1000000)⟩, ⟨357, true, (140983/500000)⟩, ⟨347, true, (89913/250000)⟩, ⟨134, false, (38997/62500)⟩, ⟨13, true, (90451/250000)⟩, ⟨136, true, (200867/1000000)⟩, ⟨149, true, (341269/1000000)⟩, ⟨19, true, (19137/62500)⟩, ⟨48, true, (49923/125000)⟩, ⟨589, true, (1/5)⟩, ⟨479, false, (93639/250000)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (23343/55000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 33, 34, 39, 40, 42, 45, 47, 48, 50, 51, 52, 55, 60, 61, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 71, [21, 42, 11, 60, 46], ⟨359, true, (144819/1000000)⟩⟩, ⟨.polynomial 48, [71, 29, 21, 26, 23, 73, 37], ⟨56, true, (277549/1000000)⟩⟩, ⟨.polynomial 49, [71, 73, 41, 28, 25, 6, 51], ⟨47, true, (152471/500000)⟩⟩, ⟨.polynomial 9, [23, 74, 64, 12, 66, 3, 55], ⟨457, true, (10231/50000)⟩⟩, ⟨.polynomial 50, [1, 17, 36, 41, 45, 10, 40], ⟨78, true, (341139/1000000)⟩⟩, ⟨.polynomial 51, [46, 26, 24, 42, 14, 18, 41], ⟨89, true, (521781/1000000)⟩⟩, ⟨.polynomial 84, [43, 14, 27, 78, 46, 74, 62], ⟨146, true, (66891/500000)⟩⟩, ⟨.polynomial 85, [44, 9, 47, 42, 21, 70, 56], ⟨47, true, (7757/25000)⟩⟩]
def state39 : List Endpoint := [⟨47, true, (7757/25000)⟩, ⟨146, true, (66891/500000)⟩, ⟨89, true, (521781/1000000)⟩, ⟨78, true, (341139/1000000)⟩, ⟨457, true, (10231/50000)⟩, ⟨47, true, (152471/500000)⟩, ⟨56, true, (277549/1000000)⟩, ⟨359, true, (144819/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 53, [3, 68, 2, 69, 79, 25, 61], ⟨789, true, (100799/500000)⟩⟩, ⟨.polynomial 73, [75, 69, 66, 31, 20, 27, 56], ⟨369, true, (13133/100000)⟩⟩, ⟨.polynomial 74, [34, 27, 17, 22, 47, 75, 46], ⟨58, true, (480891/1000000)⟩⟩, ⟨.polynomial 55, [35, 41, 3, 77, 37, 73, 38], ⟨68, true, (235413/1000000)⟩⟩, ⟨.polynomial 80, [19, 69, 51, 0, 52, 74, 66], ⟨168, true, (170341/1000000)⟩⟩, ⟨.polynomial 81, [37, 29, 20, 3, 50, 21, 49], ⟨69, true, (18273/50000)⟩⟩, ⟨.polynomial 86, [38, 15, 21, 47, 51, 46, 50], ⟨78, true, (355251/1000000)⟩⟩, ⟨.polynomial 57, [39, 30, 22, 26, 52, 34, 51], ⟨89, true, (536087/1000000)⟩⟩]
def state40 : List Endpoint := [⟨89, true, (536087/1000000)⟩, ⟨78, true, (355251/1000000)⟩, ⟨69, true, (18273/50000)⟩, ⟨168, true, (170341/1000000)⟩, ⟨68, true, (235413/1000000)⟩, ⟨58, true, (480891/1000000)⟩, ⟨369, true, (13133/100000)⟩, ⟨789, true, (100799/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 59, [88, 4, 78], ⟨48, true, (421413/1000000)⟩⟩, ⟨.polynomial 19, [22, 21, 78], ⟨15, true, (187791/500000)⟩⟩, ⟨.polynomial 60, [22, 89, 76], ⟨19, true, (156047/500000)⟩⟩, ⟨.polynomial 87, [87, 57, 12], ⟨134, true, (427649/1000000)⟩⟩, ⟨.polynomial 20, [88, 10, 28], ⟨349, true, (171633/500000)⟩⟩, ⟨.polynomial 61, [48, 24, 64], ⟨349, false, (337397/500000)⟩⟩, ⟨.polynomial 21, [56, 28, 83], ⟨135, true, (528737/1000000)⟩⟩, ⟨.polynomial 22, [29, 26, 81], ⟨139, true, (111673/250000)⟩⟩]
def state41 : List Endpoint := [⟨139, true, (111673/250000)⟩, ⟨135, true, (528737/1000000)⟩, ⟨349, false, (337397/500000)⟩, ⟨349, true, (171633/500000)⟩, ⟨134, true, (427649/1000000)⟩, ⟨19, true, (156047/500000)⟩, ⟨15, true, (187791/500000)⟩, ⟨48, true, (421413/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨139, true, (111673/250000)⟩, ⟨135, true, (528737/1000000)⟩, ⟨349, false, (337397/500000)⟩, ⟨349, true, (171633/500000)⟩, ⟨134, true, (427649/1000000)⟩, ⟨19, true, (156047/500000)⟩, ⟨15, true, (187791/500000)⟩, ⟨48, true, (421413/1000000)⟩, ⟨89, true, (536087/1000000)⟩, ⟨78, true, (355251/1000000)⟩, ⟨69, true, (18273/50000)⟩, ⟨168, true, (170341/1000000)⟩, ⟨68, true, (235413/1000000)⟩, ⟨58, true, (480891/1000000)⟩, ⟨369, true, (13133/100000)⟩, ⟨789, true, (100799/500000)⟩, ⟨146, true, (66891/500000)⟩, ⟨457, true, (10231/50000)⟩, ⟨56, true, (277549/1000000)⟩, ⟨359, true, (144819/1000000)⟩, ⟨59, true, (10113/62500)⟩, ⟨178, true, (39371/250000)⟩, ⟨479, true, (41139/250000)⟩, ⟨379, true, (199921/1000000)⟩, ⟨17, true, (63047/500000)⟩, ⟨14, true, (367283/1000000)⟩, ⟨469, true, (14867/125000)⟩, ⟨45, true, (159273/500000)⟩, ⟨389, true, (131469/1000000)⟩, ⟨39, true, (477781/1000000)⟩, ⟨34, true, (405591/1000000)⟩, ⟨169, false, (275161/500000)⟩, ⟨578, true, (325347/1000000)⟩, ⟨589, true, (1/5)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 22, 23, 24, 25, 26, 27, 28, 31, 32, 34, 35, 38, 48, 53, 55, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 94, 95, 96, 97, 98] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 23, [17, 53, 51], ⟨145, true, (19531/50000)⟩⟩, ⟨.polynomial 62, [0, 35, 38], ⟨148, false, (69771/100000)⟩⟩, ⟨.polynomial 24, [18, 54, 13], ⟨148, true, (397123/1000000)⟩⟩, ⟨.polynomial 25, [56, 25, 51], ⟨149, true, (87639/250000)⟩⟩, ⟨.polynomial 75, [56, 30, 51], ⟨489, true, (38117/125000)⟩⟩, ⟨.polynomial 26, [56, 37, 26], ⟨158, true, (575831/1000000)⟩⟩, ⟨.polynomial 63, [27, 54, 21], ⟨189, true, (226041/500000)⟩⟩, ⟨.polynomial 27, [7, 38], ⟨136, true, (103197/500000)⟩⟩]
def state42 : List Endpoint := [⟨136, true, (103197/500000)⟩, ⟨189, true, (226041/500000)⟩, ⟨158, true, (575831/1000000)⟩, ⟨489, true, (38117/125000)⟩, ⟨149, true, (87639/250000)⟩, ⟨148, true, (397123/1000000)⟩, ⟨148, false, (69771/100000)⟩, ⟨145, true, (19531/50000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 28, [14], ⟨13, true, (187791/500000)⟩⟩, ⟨.polynomial 29, [8], ⟨134, false, (30469/50000)⟩⟩, ⟨.polynomial 29, [14], ⟨145, false, (572351/1000000)⟩⟩, ⟨.polynomial 30, [12], ⟨345, false, (471263/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [57, 64, 24, 72, 18, 11, 6], ⟨156, true, (81003/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [58, 65, 25, 73, 33, 67, 46], ⟨569, true, (114713/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [59, 66, 26, 74, 38, 67, 35], ⟨167, true, (105051/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [60, 67, 27, 75, 20, 11, 8], ⟨169, true, (10669/31250)⟩⟩]
def state43 : List Endpoint := [⟨169, true, (10669/31250)⟩, ⟨167, true, (105051/1000000)⟩, ⟨569, true, (114713/1000000)⟩, ⟨156, true, (81003/200000)⟩, ⟨345, false, (471263/1000000)⟩, ⟨145, false, (572351/1000000)⟩, ⟨134, false, (30469/50000)⟩, ⟨13, true, (187791/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [58, 64, 75, 40, 46, 20, 19], ⟨347, true, (187373/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [59, 65, 76, 41, 79, 18, 36], ⟨357, true, (71799/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,1, false⟩, [60, 66, 77, 42, 9, 57], ⟨137, false, (313289/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [61, 67, 78, 43, 46, 18, 73], ⟨457, true, (10263/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [62, 68, 79, 44, 80, 36, 46], ⟨467, true, (6831/62500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [63, 69, 80, 45, 28, 18, 16], ⟨478, true, (34971/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [64, 70, 81, 46, 40, 9, 8], ⟨567, true, (211947/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,8, true⟩, [65, 71, 82, 47, 36, 17, 56], ⟨578, true, (170459/500000)⟩⟩]
def state44 : List Endpoint := [⟨578, true, (170459/500000)⟩, ⟨567, true, (211947/1000000)⟩, ⟨478, true, (34971/100000)⟩, ⟨467, true, (6831/62500)⟩, ⟨457, true, (10263/50000)⟩, ⟨137, false, (313289/1000000)⟩, ⟨357, true, (71799/250000)⟩, ⟨347, true, (187373/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [66, 72, 83, 48, 36, 35, 71], ⟨678, true, (70077/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [67, 73, 84, 49, 35, 9], ⟨679, true, (151679/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [68, 74, 85, 50, 34, 19], ⟨789, true, (5301/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [17, 43, 19, 84, 17], ⟨136, false, (191299/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [18, 44, 20, 85, 31, 24], ⟨469, true, (128859/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [31, 0, 43, 86, 20, 54, 34], ⟨16, true, (167479/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [19, 81, 83, 10, 18, 20], ⟨347, false, (487921/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [20, 82, 84, 11, 35, 32], ⟨137, true, (777/5000)⟩⟩]
def state45 : List Endpoint := [⟨137, true, (777/5000)⟩, ⟨347, false, (487921/1000000)⟩, ⟨16, true, (167479/500000)⟩, ⟨469, true, (128859/1000000)⟩, ⟨136, false, (191299/500000)⟩, ⟨789, true, (5301/25000)⟩, ⟨679, true, (151679/1000000)⟩, ⟨678, true, (70077/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [21, 83, 85, 12, 35, 51, 71], ⟨379, false, (19323/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [22, 84, 86, 13, 22], ⟨457, false, (386351/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [23, 85, 87, 14, 68, 32], ⟨478, false, (511431/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,9, true⟩, [24, 86, 88, 15, 89, 73], ⟨479, false, (373421/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [25, 87, 89, 16, 33, 30], ⟨178, true, (158093/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [26, 88, 90, 17, 32, 70, 73], ⟨789, false, (191861/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [76, 86, 60, 91, 68, 29, 67], ⟨37, true, (396943/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [4, 14, 91, 18, 69, 0, 100], ⟨36, true, (233933/1000000)⟩⟩]
def state46 : List Endpoint := [⟨36, true, (233933/1000000)⟩, ⟨37, true, (396943/1000000)⟩, ⟨789, false, (191861/500000)⟩, ⟨178, true, (158093/1000000)⟩, ⟨479, false, (373421/1000000)⟩, ⟨478, false, (511431/1000000)⟩, ⟨457, false, (386351/1000000)⟩, ⟨379, false, (19323/50000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨36, true, (233933/1000000)⟩, ⟨37, true, (396943/1000000)⟩, ⟨789, false, (191861/500000)⟩, ⟨178, true, (158093/1000000)⟩, ⟨479, false, (373421/1000000)⟩, ⟨457, false, (386351/1000000)⟩, ⟨379, false, (19323/50000)⟩, ⟨137, true, (777/5000)⟩, ⟨347, false, (487921/1000000)⟩, ⟨16, true, (167479/500000)⟩, ⟨469, true, (128859/1000000)⟩, ⟨136, false, (191299/500000)⟩, ⟨789, true, (5301/25000)⟩, ⟨679, true, (151679/1000000)⟩, ⟨678, true, (70077/500000)⟩, ⟨578, true, (170459/500000)⟩, ⟨567, true, (211947/1000000)⟩, ⟨478, true, (34971/100000)⟩, ⟨457, true, (10263/50000)⟩, ⟨137, false, (313289/1000000)⟩, ⟨357, true, (71799/250000)⟩, ⟨347, true, (187373/500000)⟩, ⟨167, true, (105051/1000000)⟩, ⟨145, false, (572351/1000000)⟩, ⟨134, false, (30469/50000)⟩, ⟨13, true, (187791/500000)⟩, ⟨136, true, (103197/500000)⟩, ⟨149, true, (87639/250000)⟩, ⟨19, true, (156047/500000)⟩, ⟨15, true, (187791/500000)⟩, ⟨48, true, (421413/1000000)⟩, ⟨89, true, (536087/1000000)⟩, ⟨78, true, (355251/1000000)⟩, ⟨369, true, (13133/100000)⟩, ⟨146, true, (66891/500000)⟩, ⟨379, true, (199921/1000000)⟩, ⟨14, true, (367283/1000000)⟩, ⟨389, true, (131469/1000000)⟩, ⟨589, true, (1/5)⟩, ⟨458, false, (249/1000)⟩, ⟨17, false, (247407/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 29, 30, 31, 32, 36, 45, 46, 47, 48, 49, 54, 56, 63, 65, 68, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 33, [0, 64, 61], ⟨34, true, (419933/1000000)⟩⟩, ⟨.polynomial 88, [62, 27, 35], ⟨134, true, (54147/125000)⟩⟩, ⟨.polynomial 66, [63, 35, 12], ⟨349, true, (353189/1000000)⟩⟩, ⟨.polynomial 36, [23, 10, 59], ⟨135, true, (133899/250000)⟩⟩, ⟨.polynomial 37, [11, 39, 57], ⟨139, true, (448321/1000000)⟩⟩, ⟨.polynomial 1, [23, 63, 61], ⟨145, true, (19563/50000)⟩⟩, ⟨.polynomial 67, [63, 16, 58], ⟨489, true, (314859/1000000)⟩⟩, ⟨.polynomial 68, [63, 23, 29], ⟨156, true, (204999/500000)⟩⟩]
def state47 : List Endpoint := [⟨156, true, (204999/500000)⟩, ⟨489, true, (314859/1000000)⟩, ⟨145, true, (19563/50000)⟩, ⟨139, true, (448321/1000000)⟩, ⟨135, true, (133899/250000)⟩, ⟨349, true, (353189/1000000)⟩, ⟨134, true, (54147/125000)⟩, ⟨34, true, (419933/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 39, [64, 23, 11], ⟨158, true, (592011/1000000)⟩⟩, ⟨.polynomial 76, [31, 62, 22], ⟨169, true, (34973/100000)⟩⟩, ⟨.polynomial 40, [13, 63, 22], ⟨189, true, (463133/1000000)⟩⟩, ⟨.polynomial 89, [10, 7, 36, 73, 35], ⟨35, true, (55651/125000)⟩⟩, ⟨.polynomial 77, [11, 7, 37, 9, 36], ⟨39, true, (526627/1000000)⟩⟩, ⟨.polynomial 82, [38, 50, 78, 8, 64], ⟨138, true, (13563/125000)⟩⟩, ⟨.polynomial 69, [0, 47, 9, 73, 25], ⟨389, true, (7311/50000)⟩⟩, ⟨.polynomial 41, [14, 42, 51, 12, 39], ⟨49, true, (227223/500000)⟩⟩]
def state48 : List Endpoint := [⟨49, true, (227223/500000)⟩, ⟨389, true, (7311/50000)⟩, ⟨138, true, (13563/125000)⟩, ⟨39, true, (526627/1000000)⟩, ⟨35, true, (55651/125000)⟩, ⟨189, true, (463133/1000000)⟩, ⟨169, true, (34973/100000)⟩, ⟨158, true, (592011/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 70, [77, 43, 13, 50, 40], ⟨469, true, (65519/500000)⟩⟩, ⟨.polynomial 42, [42, 44, 45, 15, 61], ⟨14, true, (77349/200000)⟩⟩, ⟨.polynomial 6, [16, 74, 14, 76, 41], ⟨137, true, (157413/1000000)⟩⟩, ⟨.polynomial 44, [20, 72, 82, 0, 25], ⟨17, true, (133403/1000000)⟩⟩, ⟨.polynomial 44, [21, 73, 83, 1, 60], ⟨379, true, (208381/1000000)⟩⟩, ⟨.polynomial 90, [53, 75, 84, 36, 23], ⟨57, true, (6749/40000)⟩⟩, ⟨.polynomial 91, [43, 78, 42, 80, 27], ⟨137, true, (79669/500000)⟩⟩, ⟨.polynomial 45, [44, 76, 2, 81, 42], ⟨479, true, (173101/1000000)⟩⟩]
def state49 : List Endpoint := [⟨479, true, (173101/1000000)⟩, ⟨137, true, (79669/500000)⟩, ⟨57, true, (6749/40000)⟩, ⟨379, true, (208381/1000000)⟩, ⟨17, true, (133403/1000000)⟩, ⟨137, true, (157413/1000000)⟩, ⟨14, true, (77349/200000)⟩, ⟨469, true, (65519/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 46, [82, 39, 41, 80, 29], ⟨178, true, (166243/1000000)⟩⟩, ⟨.polynomial 92, [12, 78, 88, 20, 72], ⟨379, true, (209203/1000000)⟩⟩, ⟨.polynomial 83, [89, 64, 57, 80, 28], ⟨59, true, (223/1250)⟩⟩, ⟨.polynomial 71, [22, 65, 12, 82, 68], ⟨359, true, (18707/125000)⟩⟩, ⟨.polynomial 49, [26, 91, 55, 29, 25, 8, 72], ⟨47, true, (328337/1000000)⟩⟩, ⟨.polynomial 93, [25, 92, 85, 16, 6, 2, 76], ⟨357, true, (146759/500000)⟩⟩, ⟨.polynomial 9, [24, 93, 86, 14, 88, 3, 77], ⟨457, true, (219751/1000000)⟩⟩, ⟨.polynomial 50, [2, 17, 48, 56, 61, 8, 55], ⟨78, true, (38419/100000)⟩⟩]
def state50 : List Endpoint := [⟨78, true, (38419/100000)⟩, ⟨457, true, (219751/1000000)⟩, ⟨357, true, (146759/500000)⟩, ⟨47, true, (328337/1000000)⟩, ⟨359, true, (18707/125000)⟩, ⟨59, true, (223/1250)⟩, ⟨379, true, (209203/1000000)⟩, ⟨178, true, (166243/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 51, [62, 27, 25, 57, 16, 18, 56], ⟨89, true, (585009/1000000)⟩⟩, ⟨.polynomial 84, [58, 16, 28, 97, 61, 94, 84], ⟨146, true, (35723/250000)⟩⟩, ⟨.polynomial 85, [59, 10, 62, 55, 21, 92, 78], ⟨47, true, (20919/62500)⟩⟩, ⟨.polynomial 94, [65, 90, 28, 64, 2, 29, 77], ⟨49, true, (115073/250000)⟩⟩, ⟨.polynomial 53, [4, 91, 3, 92, 99, 27, 84], ⟨789, true, (27499/125000)⟩⟩, ⟨.polynomial 73, [96, 92, 89, 33, 22, 29, 79], ⟨369, true, (35269/250000)⟩⟩, ⟨.polynomial 95, [55, 93, 1, 32, 31, 94, 80], ⟨479, true, (176187/1000000)⟩⟩, ⟨.polynomial 96, [38, 92, 36, 19, 26, 97, 88], ⟨137, true, (161017/1000000)⟩⟩]
def state51 : List Endpoint := [⟨137, true, (161017/1000000)⟩, ⟨479, true, (176187/1000000)⟩, ⟨369, true, (35269/250000)⟩, ⟨789, true, (27499/125000)⟩, ⟨49, true, (115073/250000)⟩, ⟨47, true, (20919/62500)⟩, ⟨146, true, (35723/250000)⟩, ⟨89, true, (585009/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨137, true, (161017/1000000)⟩, ⟨479, true, (176187/1000000)⟩, ⟨369, true, (35269/250000)⟩, ⟨789, true, (27499/125000)⟩, ⟨49, true, (115073/250000)⟩, ⟨47, true, (20919/62500)⟩, ⟨146, true, (35723/250000)⟩, ⟨457, true, (219751/1000000)⟩, ⟨357, true, (146759/500000)⟩, ⟨359, true, (18707/125000)⟩, ⟨379, true, (209203/1000000)⟩, ⟨178, true, (166243/1000000)⟩, ⟨57, true, (6749/40000)⟩, ⟨17, true, (133403/1000000)⟩, ⟨14, true, (77349/200000)⟩, ⟨469, true, (65519/500000)⟩, ⟨389, true, (7311/50000)⟩, ⟨138, true, (13563/125000)⟩, ⟨39, true, (526627/1000000)⟩, ⟨35, true, (55651/125000)⟩, ⟨189, true, (463133/1000000)⟩, ⟨169, true, (34973/100000)⟩, ⟨489, true, (314859/1000000)⟩, ⟨34, true, (419933/1000000)⟩, ⟨36, true, (233933/1000000)⟩, ⟨37, true, (396943/1000000)⟩, ⟨479, false, (373421/1000000)⟩, ⟨347, false, (487921/1000000)⟩, ⟨16, true, (167479/500000)⟩, ⟨678, true, (70077/500000)⟩, ⟨578, true, (170459/500000)⟩, ⟨134, false, (30469/50000)⟩, ⟨13, true, (187791/500000)⟩, ⟨149, true, (87639/250000)⟩, ⟨19, true, (156047/500000)⟩, ⟨589, true, (1/5)⟩, ⟨458, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 14, 15, 18, 20, 22, 23, 25, 26, 27, 28, 29, 30, 33, 39, 40, 41, 44, 48, 49, 54, 55, 64, 65, 67, 68, 78, 79, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 55, [23, 29, 5, 54, 25, 52, 27], ⟨68, true, (260079/1000000)⟩⟩, ⟨.polynomial 80, [15, 48, 34, 0, 35, 53, 45], ⟨168, true, (93029/500000)⟩⟩, ⟨.polynomial 81, [25, 23, 16, 4, 34, 17, 33], ⟨69, true, (411301/1000000)⟩⟩, ⟨.polynomial 57, [26, 23, 17, 19, 35, 25, 34], ⟨89, true, (606009/1000000)⟩⟩, ⟨.polynomial 97, [36, 51, 32, 20, 28, 24, 46], ⟨136, true, (109669/500000)⟩⟩, ⟨.polynomial 59, [63, 4, 57], ⟨48, true, (446079/1000000)⟩⟩, ⟨.polynomial 19, [18, 19, 57], ⟨15, true, (49391/125000)⟩⟩, ⟨.polynomial 60, [20, 64, 55], ⟨19, true, (319403/1000000)⟩⟩]
def state52 : List Endpoint := [⟨19, true, (319403/1000000)⟩, ⟨15, true, (49391/125000)⟩, ⟨48, true, (446079/1000000)⟩, ⟨136, true, (109669/500000)⟩, ⟨89, true, (606009/1000000)⟩, ⟨69, true, (411301/1000000)⟩, ⟨168, true, (93029/500000)⟩, ⟨68, true, (260079/1000000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 87, [64, 3, 14], ⟨134, true, (45523/100000)⟩⟩, ⟨.polynomial 20, [65, 11, 24], ⟨349, true, (182557/500000)⟩⟩, ⟨.polynomial 61, [37, 20, 36], ⟨349, false, (652139/1000000)⟩⟩, ⟨.polynomial 21, [19, 11, 62], ⟨135, true, (109507/200000)⟩⟩, ⟨.polynomial 22, [12, 22, 60], ⟨139, true, (23161/50000)⟩⟩, ⟨.polynomial 23, [20, 66, 64], ⟨145, true, (405751/1000000)⟩⟩, ⟨.polynomial 62, [0, 50, 52], ⟨148, false, (682579/1000000)⟩⟩, ⟨.polynomial 24, [21, 67, 13], ⟨148, true, (8439/20000)⟩⟩]
def state53 : List Endpoint := [⟨148, true, (8439/20000)⟩, ⟨148, false, (682579/1000000)⟩, ⟨145, true, (405751/1000000)⟩, ⟨139, true, (23161/50000)⟩, ⟨135, true, (109507/200000)⟩, ⟨349, false, (652139/1000000)⟩, ⟨349, true, (182557/500000)⟩, ⟨134, true, (45523/100000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 25, [69, 17, 64], ⟨149, true, (362187/1000000)⟩⟩, ⟨.polynomial 75, [69, 32, 64], ⟨489, true, (158519/500000)⟩⟩, ⟨.polynomial 26, [69, 48, 29], ⟨158, true, (600161/1000000)⟩⟩, ⟨.polynomial 63, [30, 67, 22], ⟨189, true, (95847/200000)⟩⟩, ⟨.polynomial 28, [13], ⟨13, true, (49391/125000)⟩⟩, ⟨.polynomial 29, [7], ⟨134, false, (594249/1000000)⟩⟩, ⟨.polynomial 29, [13], ⟨145, false, (54477/100000)⟩⟩, ⟨.polynomial 30, [11], ⟨345, false, (90493/200000)⟩⟩]
def state54 : List Endpoint := [⟨345, false, (90493/200000)⟩, ⟨145, false, (54477/100000)⟩, ⟨134, false, (594249/1000000)⟩, ⟨13, true, (49391/125000)⟩, ⟨189, true, (95847/200000)⟩, ⟨158, true, (600161/1000000)⟩, ⟨489, true, (158519/500000)⟩, ⟨149, true, (362187/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 5,1, false⟩, [69, 76, 23, 82, 17, 10, 5], ⟨156, true, (10603/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,7, true⟩, [70, 77, 24, 83, 38, 78, 36], ⟨167, true, (26759/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [71, 78, 25, 84, 18, 9, 6], ⟨169, true, (1106/3125)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [70, 75, 84, 40, 50, 18, 17], ⟨347, true, (198107/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [71, 76, 85, 41, 47, 16, 37], ⟨357, true, (298451/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,8, false⟩, [72, 77, 86, 42, 88, 46, 45], ⟨378, true, (28177/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,9, false⟩, [73, 78, 87, 43, 48, 17], ⟨379, true, (531/2500)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,6, true⟩, [74, 79, 88, 44, 89, 37, 46], ⟨467, true, (115413/1000000)⟩⟩]
def state55 : List Endpoint := [⟨467, true, (115413/1000000)⟩, ⟨379, true, (531/2500)⟩, ⟨378, true, (28177/250000)⟩, ⟨357, true, (298451/1000000)⟩, ⟨347, true, (198107/500000)⟩, ⟨169, true, (1106/3125)⟩, ⟨167, true, (26759/250000)⟩, ⟨156, true, (10603/25000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 4,8, true⟩, [75, 80, 89, 45, 26, 16, 14], ⟨478, true, (367239/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,9, false⟩, [76, 81, 90, 46, 37, 16], ⟨479, true, (88243/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,8, true⟩, [77, 82, 91, 47, 33, 32, 81], ⟨678, true, (7441/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 6,9, false⟩, [78, 83, 92, 48, 32, 8], ⟨679, true, (821/5000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, false⟩, [79, 84, 93, 49, 32, 16], ⟨789, true, (23287/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,1, false⟩, [15, 43, 32, 93, 15], ⟨136, false, (358357/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,9, false⟩, [16, 44, 33, 94, 28, 21], ⟨469, true, (36119/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [28, 0, 41, 95, 18, 53, 31], ⟨16, true, (350747/1000000)⟩⟩]
def state56 : List Endpoint := [⟨16, true, (350747/1000000)⟩, ⟨469, true, (36119/250000)⟩, ⟨136, false, (358357/1000000)⟩, ⟨789, true, (23287/100000)⟩, ⟨679, true, (821/5000)⟩, ⟨678, true, (7441/50000)⟩, ⟨479, true, (88243/500000)⟩, ⟨478, true, (367239/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨16, true, (350747/1000000)⟩, ⟨469, true, (36119/250000)⟩, ⟨136, false, (358357/1000000)⟩, ⟨789, true, (23287/100000)⟩, ⟨679, true, (821/5000)⟩, ⟨678, true, (7441/50000)⟩, ⟨479, true, (88243/500000)⟩, ⟨478, true, (367239/1000000)⟩, ⟨467, true, (115413/1000000)⟩, ⟨379, true, (531/2500)⟩, ⟨378, true, (28177/250000)⟩, ⟨357, true, (298451/1000000)⟩, ⟨347, true, (198107/500000)⟩, ⟨167, true, (26759/250000)⟩, ⟨156, true, (10603/25000)⟩, ⟨345, false, (90493/200000)⟩, ⟨145, false, (54477/100000)⟩, ⟨134, false, (594249/1000000)⟩, ⟨13, true, (49391/125000)⟩, ⟨158, true, (600161/1000000)⟩, ⟨489, true, (158519/500000)⟩, ⟨148, true, (8439/20000)⟩, ⟨148, false, (682579/1000000)⟩, ⟨145, true, (405751/1000000)⟩, ⟨135, true, (109507/200000)⟩, ⟨349, true, (182557/500000)⟩, ⟨134, true, (45523/100000)⟩, ⟨15, true, (49391/125000)⟩, ⟨89, true, (606009/1000000)⟩, ⟨369, true, (35269/250000)⟩, ⟨47, true, (20919/62500)⟩, ⟨146, true, (35723/250000)⟩, ⟨457, true, (219751/1000000)⟩, ⟨359, true, (18707/125000)⟩, ⟨57, true, (6749/40000)⟩, ⟨14, true, (77349/200000)⟩, ⟨389, true, (7311/50000)⟩, ⟨138, true, (13563/125000)⟩, ⟨39, true, (526627/1000000)⟩, ⟨34, true, (419933/1000000)⟩, ⟨589, true, (1/5)⟩, ⟨458, false, (249/1000)⟩, ⟨189, false, (69/100)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨149, false, (31657/55000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 22, 24, 25, 26, 28, 30, 31, 33, 36, 42, 45, 46, 47, 49, 52, 54, 56, 57, 58, 63, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,1, true⟩, [16, 55, 57, 32, 35, 27], ⟨17, true, (33369/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [17, 56, 58, 33, 16, 18], ⟨347, false, (234299/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,1, true⟩, [18, 57, 59, 34, 28, 26], ⟨137, true, (85593/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,9, true⟩, [19, 58, 60, 35, 28, 36, 48], ⟨379, false, (45817/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,5, true⟩, [20, 59, 61, 36, 20], ⟨457, false, (35877/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 4,8, false⟩, [21, 60, 62, 37, 46, 27], ⟨478, false, (98407/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 1,8, false⟩, [22, 61, 63, 38, 27, 25], ⟨178, true, (21811/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 8,9, true⟩, [23, 62, 64, 39, 27, 47, 49], ⟨789, false, (366149/1000000)⟩⟩]
def state57 : List Endpoint := [⟨789, false, (366149/1000000)⟩, ⟨178, true, (21811/125000)⟩, ⟨478, false, (98407/200000)⟩, ⟨457, false, (35877/100000)⟩, ⟨379, false, (45817/125000)⟩, ⟨137, true, (85593/500000)⟩, ⟨347, false, (234299/500000)⟩, ⟨17, true, (33369/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,3, false⟩, [52, 60, 14, 65, 47, 26, 46], ⟨37, true, (210191/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,3, false⟩, [3, 14, 65, 17, 48, 0, 72], ⟨36, true, (126881/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [4, 15, 66, 18, 36, 7, 47], ⟨136, true, (225221/1000000)⟩⟩, ⟨.polynomial 33, [1, 73, 71], ⟨34, true, (219881/500000)⟩⟩, ⟨.polynomial 34, [46, 11, 67], ⟨15, true, (395201/1000000)⟩⟩, ⟨.polynomial 0, [12, 74, 65], ⟨19, true, (79869/250000)⟩⟩, ⟨.polynomial 88, [74, 3, 45], ⟨134, true, (461113/1000000)⟩⟩, ⟨.polynomial 66, [75, 44, 16], ⟨349, true, (47319/125000)⟩⟩]
def state58 : List Endpoint := [⟨349, true, (47319/125000)⟩, ⟨134, true, (461113/1000000)⟩, ⟨19, true, (79869/250000)⟩, ⟨15, true, (395201/1000000)⟩, ⟨34, true, (219881/500000)⟩, ⟨136, true, (225221/1000000)⟩, ⟨36, true, (126881/500000)⟩, ⟨37, true, (210191/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 36, [27, 13, 71], ⟨135, true, (562637/1000000)⟩⟩, ⟨.polynomial 37, [14, 26, 69], ⟨139, true, (238293/500000)⟩⟩, ⟨.polynomial 38, [75, 24, 70], ⟨149, true, (181243/500000)⟩⟩, ⟨.polynomial 76, [32, 71, 23], ⟨169, true, (91059/250000)⟩⟩, ⟨.polynomial 40, [13, 72, 23], ⟨189, true, (250179/500000)⟩⟩, ⟨.polynomial 77, [9, 3, 39, 5, 38], ⟨39, true, (302197/500000)⟩⟩, ⟨.polynomial 82, [40, 58, 85, 4, 72], ⟨138, true, (60821/500000)⟩⟩, ⟨.polynomial 69, [0, 52, 5, 81, 25], ⟨389, true, (171569/1000000)⟩⟩]
def state59 : List Endpoint := [⟨389, true, (171569/1000000)⟩, ⟨138, true, (60821/500000)⟩, ⟨39, true, (302197/500000)⟩, ⟨189, true, (250179/500000)⟩, ⟨169, true, (91059/250000)⟩, ⟨149, true, (181243/500000)⟩, ⟨139, true, (238293/500000)⟩, ⟨135, true, (562637/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨389, true, (171569/1000000)⟩, ⟨138, true, (60821/500000)⟩, ⟨39, true, (302197/500000)⟩, ⟨189, true, (250179/500000)⟩, ⟨169, true, (91059/250000)⟩, ⟨149, true, (181243/500000)⟩, ⟨139, true, (238293/500000)⟩, ⟨135, true, (562637/1000000)⟩, ⟨349, true, (47319/125000)⟩, ⟨134, true, (461113/1000000)⟩, ⟨19, true, (79869/250000)⟩, ⟨15, true, (395201/1000000)⟩, ⟨34, true, (219881/500000)⟩, ⟨36, true, (126881/500000)⟩, ⟨37, true, (210191/500000)⟩, ⟨789, false, (366149/1000000)⟩, ⟨457, false, (35877/100000)⟩, ⟨379, false, (45817/125000)⟩, ⟨347, false, (234299/500000)⟩, ⟨16, true, (350747/1000000)⟩, ⟨136, false, (358357/1000000)⟩, ⟨678, true, (7441/50000)⟩, ⟨478, true, (367239/1000000)⟩, ⟨378, true, (28177/250000)⟩, ⟨357, true, (298451/1000000)⟩, ⟨347, true, (198107/500000)⟩, ⟨156, true, (10603/25000)⟩, ⟨145, false, (54477/100000)⟩, ⟨134, false, (594249/1000000)⟩, ⟨13, true, (49391/125000)⟩, ⟨148, true, (8439/20000)⟩, ⟨145, true, (405751/1000000)⟩, ⟨89, true, (606009/1000000)⟩, ⟨369, true, (35269/250000)⟩, ⟨47, true, (20919/62500)⟩, ⟨146, true, (35723/250000)⟩, ⟨14, true, (77349/200000)⟩, ⟨589, true, (1/5)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨135, false, (220/251)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 24, 26, 29, 31, 34, 35, 36, 38, 40, 41, 42, 45, 47, 52, 53, 54, 55, 59, 64, 67, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 41, [12, 5, 36, 8, 28], ⟨49, true, (514617/1000000)⟩⟩, ⟨.polynomial 98, [30, 32, 12, 10, 40], ⟨14, true, (15633/40000)⟩⟩, ⟨.polynomial 99, [31, 32, 0, 3, 30], ⟨18, true, (90141/250000)⟩⟩, ⟨.polynomial 6, [12, 51, 10, 52, 30], ⟨137, true, (10923/62500)⟩⟩, ⟨.polynomial 100, [56, 8, 37, 39, 24], ⟨469, true, (75389/500000)⟩⟩, ⟨.polynomial 101, [19, 27, 39, 28, 23], ⟨78, true, (81991/200000)⟩⟩, ⟨.polynomial 44, [20, 51, 59, 2, 23], ⟨17, true, (30201/200000)⟩⟩, ⟨.polynomial 91, [32, 55, 31, 56, 23], ⟨137, true, (18007/100000)⟩⟩]
def state60 : List Endpoint := [⟨137, true, (18007/100000)⟩, ⟨17, true, (30201/200000)⟩, ⟨78, true, (81991/200000)⟩, ⟨469, true, (75389/500000)⟩, ⟨137, true, (10923/62500)⟩, ⟨18, true, (90141/250000)⟩, ⟨14, true, (15633/40000)⟩, ⟨49, true, (514617/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 102, [63, 11, 5, 8, 48], ⟨138, true, (30917/250000)⟩⟩, ⟨.polynomial 83, [62, 46, 41, 55, 24], ⟨59, true, (102361/500000)⟩⟩, ⟨.polynomial 103, [59, 23, 2, 64, 35, 29, 38], ⟨67, true, (150877/500000)⟩⟩, ⟨.polynomial 72, [16, 24, 17, 65, 19, 30, 39], ⟨69, true, (113203/250000)⟩⟩, ⟨.polynomial 93, [19, 65, 60, 14, 4, 2, 53], ⟨357, true, (335477/1000000)⟩⟩, ⟨.polynomial 9, [44, 66, 61, 12, 62, 3, 54], ⟨457, true, (241421/1000000)⟩⟩, ⟨.polynomial 104, [3, 65, 35, 26, 8, 66, 32], ⟨68, true, (28091/100000)⟩⟩, ⟨.polynomial 105, [0, 21, 59, 44, 3, 6, 55], ⟨136, true, (64639/250000)⟩⟩]
def state61 : List Endpoint := [⟨136, true, (64639/250000)⟩, ⟨68, true, (28091/100000)⟩, ⟨457, true, (241421/1000000)⟩, ⟨357, true, (335477/1000000)⟩, ⟨69, true, (113203/250000)⟩, ⟨67, true, (150877/500000)⟩, ⟨59, true, (102361/500000)⟩, ⟨138, true, (30917/250000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨136, true, (64639/250000)⟩, ⟨457, true, (241421/1000000)⟩, ⟨357, true, (335477/1000000)⟩, ⟨17, true, (30201/200000)⟩, ⟨469, true, (75389/500000)⟩, ⟨389, true, (171569/1000000)⟩, ⟨39, true, (302197/500000)⟩, ⟨139, true, (238293/500000)⟩, ⟨135, true, (562637/1000000)⟩, ⟨349, true, (47319/125000)⟩, ⟨19, true, (79869/250000)⟩, ⟨34, true, (219881/500000)⟩, ⟨156, true, (10603/25000)⟩, ⟨13, true, (49391/125000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 2, 3, 9, 11, 16, 18, 22, 23, 24, 26, 28, 42, 45, 54, 57, 58, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 84, [13, 4, 7, 26, 10, 24, 17], ⟨146, true, (159187/1000000)⟩⟩, ⟨.polynomial 73, [24, 21, 19, 9, 6, 13, 15], ⟨369, true, (159341/1000000)⟩⟩, ⟨.polynomial 96, [13, 21, 11, 5, 8, 24, 18], ⟨137, true, (183801/1000000)⟩⟩, ⟨.polynomial 87, [27, 3, 2], ⟨134, true, (510743/1000000)⟩⟩, ⟨.polynomial 20, [28, 2, 8], ⟨349, true, (403119/1000000)⟩⟩, ⟨.polynomial 21, [7, 2, 26], ⟨135, true, (306139/500000)⟩⟩, ⟨.polynomial 23, [7, 28, 27], ⟨145, true, (427421/1000000)⟩⟩, ⟨.polynomial 29, [0], ⟨134, false, (572579/1000000)⟩⟩]
def state62 : List Endpoint := [⟨134, false, (572579/1000000)⟩, ⟨145, true, (427421/1000000)⟩, ⟨135, true, (306139/500000)⟩, ⟨349, true, (403119/1000000)⟩, ⟨134, true, (510743/1000000)⟩, ⟨137, true, (183801/1000000)⟩, ⟨369, true, (159341/1000000)⟩, ⟨146, true, (159187/1000000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 29, [4], ⟨145, false, (489257/1000000)⟩⟩, ⟨.polynomial 30, [3], ⟨345, false, (193861/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [25, 29, 35, 13, 21, 6, 5], ⟨347, true, (17363/40000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, true⟩, [2, 32, 33, 12, 1, 3], ⟨347, false, (428603/1000000)⟩⟩]
def state63 : List Endpoint := [⟨347, false, (428603/1000000)⟩, ⟨347, true, (17363/40000)⟩, ⟨345, false, (193861/500000)⟩, ⟨145, false, (489257/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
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
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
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
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  exact false_of_endpoints (index := areaIndex (3,4,7))
    (l := 1) (u := 0) (low := (17363/40000)) (high := (428603/1000000))
    hstate63 (by decide +kernel) (by decide +kernel) (by norm_num)

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rmmpmm
