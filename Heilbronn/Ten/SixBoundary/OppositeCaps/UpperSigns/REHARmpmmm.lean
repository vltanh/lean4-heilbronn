module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal

/-! The scalar contradiction of the RE/HA route rmpmmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmmm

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

open UpperSigns.RE_HA (base)

def facts : List SFact := [Bracket.fact (9,3,6) true, Bracket.fact (6,9,4) false, Bracket.fact (6,9,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (5,6,2) false, Bracket.fact (4,7,9) false, Bracket.fact (7,2,1) false, Bracket.fact (3,7,9) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,8,9) true, Bracket.fact (7,8,5) true, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,9) false, Bracket.fact (2,7,5) false, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) false, Bracket.fact (2,4,6) false] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) false :: Bracket.fact (2,4,6) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) false hAQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) false hBEP, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,8,9) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,9) false) :: (Bracket.fact (2,7,5) false) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨6, .hull 3, .central true, .hull 2, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨5, .hull 6, .central true, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 2, false, true⟩]) ht0 (by rfl)
  let tb16 := (Bracket.fact (7,4,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (5,6,2) false) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,9) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: tb8
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨6, .hull 4, .central true, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨1, .hull 4, .central false, .hull 3, false, false⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central true, .hull 3, .hull 4, false, false⟩]) ht8 (by rfl)
  let tb19 := (Bracket.fact (6,9,4) false) :: (Bracket.fact (6,9,2) true) :: (Bracket.fact (6,9,0) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨1, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩]) ht16 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (9,3,6) true) := by
    have hp : InTriangle (W 7) (W 3) (W 9) (W 1) := ⟨Bracket.read_sound (b := (3,9,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (9,1,7)) (sg := true) ht19 (by decide), Bracket.read_sound (b := (1,3,7)) (sg := true) ht19 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 3) (W 9) (W 1) := by
      intro hq
      have hc := p.two_triangle_cost (i := 2) (j := 6) (k := 7) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.2.2.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 3 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (1,3,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (9,3,6) true
    change 0 < sarea (W 9) (W 3) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (9,3,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨16, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨146, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨259, true, (93/1000)⟩, ⟨125, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨27, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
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
    cap_seed hs (0,1,6) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((41580/63001))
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
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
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
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (23343/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-23343/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(-1,[23, 15]), (1,[25, 13]), (-1,[12, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,3,1,6⟩
def clause : Clause := [[(1,[234, 146]), (-1,[124, 346]), (-1,[246, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (1,[136, 147]), (-1,[137, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(1,[36, 146]), (-1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 7 2 3 4 1
def clause : Clause := [[(-1,[234, 17]), (-1,[134, 27]), (1,[124, 37]), (-1,[123, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 7 3 4 1 9
def clause : Clause := [[(-1,[134, 79]), (-1,[149, 37]), (1,[139, 47]), (-1,[349, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 9 2 1 6 7
def clause : Clause := [[(-1,[126, 79]), (-1,[167, 29]), (1,[267, 19]), (-1,[127, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 9 3 1 6 7
def clause : Clause := [[(-1,[136, 79]), (-1,[167, 39]), (1,[367, 19]), (-1,[137, 69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 5 0 1 7 9
def clause : Clause := [[(-1,[17, 259]), (-1,[179, 25]), (-1,[79, 125]), (1,[19, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 6 3 4 1 9
def clause : Clause := [[(1,[134, 269]), (-1,[149, 236]), (-1,[139, 246]), (-1,[349, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (-1,[135, 79]), (1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(1,[125]), (-1,[127]), (-1,[257]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportPent (6,3,2,0,1) false
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.supportPent (0,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C26

namespace C27
def rel : Relation := Relation.supportPent (0,6,4,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (2,4,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C31

namespace C32
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (0,5,1) 7
def clause : Clause := [[(1,[15]), (-1,[57]), (-1,[157]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.fan (2,5,1) 7
def clause : Clause := [[(1,[125]), (-1,[257]), (-1,[157]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.fan (3,1,6) 7
def clause : Clause := [[(1,[136]), (-1,[137]), (-1,[167]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 0 9 2 3 4 1
def clause : Clause := [[(-1,[234, 19]), (-1,[134, 29]), (1,[124, 39]), (-1,[123, 49])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 3 1 0 4 7 9
def clause : Clause := [[(1,[47, 139]), (-1,[479, 13]), (-1,[79, 134]), (-1,[49, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 3 1 0 5 7 9
def clause : Clause := [[(1,[57, 139]), (-1,[579, 13]), (-1,[79, 135]), (-1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 3 1 2 4 5 9
def clause : Clause := [[(-1,[245, 139]), (-1,[459, 123]), (-1,[259, 134]), (1,[249, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 7 9 0 3 4 1
def clause : Clause := [[(-1,[34, 179]), (-1,[134, 79]), (1,[14, 379]), (-1,[13, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,1,9) 7
def clause : Clause := [[(1,[19]), (-1,[17]), (-1,[179]), (-1,[79])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨1,0,3,6,7⟩
def clause : Clause := [[(-1,[13, 167]), (-1,[16, 137]), (1,[17, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,2,4,1,9⟩
def clause : Clause := [[(-1,[24, 19]), (-1,[12, 49]), (1,[29, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (-1,[567, 13]), (1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.supportPent (7,0,2,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C62

namespace C63
def rel : Relation := Relation.six 3 1 2 4 5 6
def clause : Clause := [[(-1,[245, 136]), (-1,[456, 123]), (1,[256, 134]), (-1,[246, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (-1,[569, 123]), (1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 7 9 0 2 5 1
def clause : Clause := [[(-1,[25, 179]), (-1,[125, 79]), (1,[15, 279]), (-1,[12, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (-1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨0,2,5,1,9⟩
def clause : Clause := [[(-1,[25, 19]), (-1,[12, 59]), (1,[29, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨1,3,6,7,9⟩
def clause : Clause := [[(1,[136, 179]), (-1,[137, 169]), (-1,[139, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 4 6 0 2 3 1
def clause : Clause := [[(-1,[23, 146]), (1,[123, 46]), (-1,[13, 246]), (-1,[12, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 4 6 2 3 5 1
def clause : Clause := [[(1,[235, 146]), (-1,[135, 246]), (-1,[125, 346]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,3,1,9)
def clause : Clause := [[(-1,[13]), (1,[19]), (1,[39]), (-1,[139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨4,2,5,1,6⟩
def clause : Clause := [[(1,[245, 146]), (-1,[124, 456]), (-1,[246, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 4 6 3 5 1 9
def clause : Clause := [[(1,[135, 469]), (-1,[159, 346]), (-1,[139, 456]), (-1,[359, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [[(-1,[13]), (1,[17]), (1,[37]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (3,4,6,9)
def clause : Clause := [[(-1,[346]), (-1,[369]), (1,[349]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (3,4,7) 6
def clause : Clause := [[(1,[347]), (-1,[346]), (-1,[467]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨3,2,4,1,7⟩
def clause : Clause := [[(-1,[234, 137]), (-1,[123, 347]), (1,[237, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (1,[347, 68]), (-1,[47, 368]), (-1,[37, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 8 2 3 4 7
def clause : Clause := [[(-1,[234, 678]), (1,[347, 268]), (-1,[247, 368]), (-1,[237, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,1,7,9)
def clause : Clause := [[(-1,[17]), (-1,[79]), (1,[19]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (2,4,6,8)
def clause : Clause := [[(-1,[246]), (-1,[268]), (1,[248]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.supportPent (8,4,5,9,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C86

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,3,2,0,1) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,6,4,9,1) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,4,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C30.terms (by simpa [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    signed_clause hs C31.terms (by
      have h := p.upper_area.1
      norm_num [C31.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,0,2,6,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,4,5,9,7) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [4, 43, 29], ⟨136, false, (138099/200000)⟩⟩, ⟨.polynomial 0, [5, 44, 39], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [78, 66, 75, 71, 22], ⟨13, true, (11851/125000)⟩⟩, ⟨.polynomial 2, [72, 62, 0, 65, 17], ⟨39, true, (7711/40000)⟩⟩, ⟨.polynomial 3, [80, 48, 1, 59, 23], ⟨123, true, (27103/250000)⟩⟩, ⟨.polynomial 4, [57, 48, 56, 49, 15], ⟨146, true, (157597/1000000)⟩⟩, ⟨.polynomial 5, [79, 50, 73, 1, 13], ⟨13, true, (21629/200000)⟩⟩, ⟨.polynomial 6, [51, 32, 43, 40, 9], ⟨149, true, (2259/20000)⟩⟩]
def state0 : List Endpoint := [⟨149, true, (2259/20000)⟩, ⟨13, true, (21629/200000)⟩, ⟨146, true, (157597/1000000)⟩, ⟨123, true, (27103/250000)⟩, ⟨39, true, (7711/40000)⟩, ⟨13, true, (11851/125000)⟩, ⟨146, false, (100899/200000)⟩, ⟨136, false, (138099/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [52, 31, 45, 2, 7], ⟨147, true, (57349/500000)⟩⟩, ⟨.polynomial 8, [75, 47, 70, 52, 7], ⟨36, true, (102863/1000000)⟩⟩, ⟨.polynomial 9, [61, 48, 58, 53, 8], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 10, [3, 1, 47, 77, 52, 72, 15], ⟨69, true, (32917/250000)⟩⟩, ⟨.polynomial 11, [67, 72, 56, 83, 7, 77, 19], ⟨37, true, (57371/500000)⟩⟩, ⟨.polynomial 12, [57, 69, 5, 0, 54, 73, 14], ⟨47, true, (74963/500000)⟩⟩, ⟨.polynomial 13, [62, 70, 37, 84, 61, 2, 26], ⟨267, true, (27019/250000)⟩⟩, ⟨.polynomial 14, [53, 71, 38, 11, 52, 3, 27], ⟨367, true, (64743/500000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (64743/500000)⟩, ⟨267, true, (27019/250000)⟩, ⟨47, true, (74963/500000)⟩, ⟨37, true, (57371/500000)⟩, ⟨69, true, (32917/250000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨36, true, (102863/1000000)⟩, ⟨147, true, (57349/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [76, 65, 38, 90, 72, 66, 28], ⟨257, true, (1143/10000)⟩⟩, ⟨.polynomial 16, [9, 6, 53, 68, 58, 65, 21], ⟨269, true, (32917/250000)⟩⟩, ⟨.polynomial 17, [87, 40, 58, 74, 11, 42, 32], ⟨379, true, (134849/1000000)⟩⟩, ⟨.polynomial 18, [9, 85, 62], ⟨34, true, (288863/1000000)⟩⟩, ⟨.polynomial 19, [6, 80, 11], ⟨14, true, (44703/125000)⟩⟩, ⟨.polynomial 20, [10, 72, 64], ⟨234, true, (288863/1000000)⟩⟩, ⟨.polynomial 21, [5, 69, 48], ⟨125, true, (3003/10000)⟩⟩, ⟨.polynomial 22, [70, 8, 46], ⟨126, true, (73519/250000)⟩⟩]
def state2 : List Endpoint := [⟨126, true, (73519/250000)⟩, ⟨125, true, (3003/10000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨14, true, (44703/125000)⟩, ⟨34, true, (288863/1000000)⟩, ⟨379, true, (134849/1000000)⟩, ⟨269, true, (32917/250000)⟩, ⟨257, true, (1143/10000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [61, 8, 47], ⟨136, true, (157743/500000)⟩⟩, ⟨.polynomial 24, [62, 6, 47], ⟨139, true, (320849/1000000)⟩⟩, ⟨.polynomial 25, [1, 39], ⟨36, true, (111949/1000000)⟩⟩, ⟨.polynomial 26, [6, 39], ⟨49, true, (6441/31250)⟩⟩, ⟨.polynomial 27, [89, 40], ⟨69, true, (80399/500000)⟩⟩, ⟨.polynomial 28, [81, 34], ⟨249, true, (185623/1000000)⟩⟩, ⟨.polynomial 29, [8], ⟨123, true, (288863/1000000)⟩⟩, ⟨.polynomial 30, [95], ⟨13, true, (279/1000)⟩⟩]
def state3 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨123, true, (288863/1000000)⟩, ⟨249, true, (185623/1000000)⟩, ⟨69, true, (80399/500000)⟩, ⟨49, true, (6441/31250)⟩, ⟨36, true, (111949/1000000)⟩, ⟨139, true, (320849/1000000)⟩, ⟨136, true, (157743/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [76], ⟨145, false, (153/500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [52, 76, 99, 6, 51, 49], ⟨16, false, (659251/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [49, 62, 91, 100, 110, 12, 88], ⟨236, true, (11719/100000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,9, false⟩, [1, 58, 93, 95, 7, 27, 62], ⟨479, true, (11177/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [48, 58, 92, 96, 111, 88, 6], ⟨247, true, (222619/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [49, 59, 93, 97, 111, 14, 86], ⟨257, true, (76001/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [50, 60, 94, 98, 110, 14, 20], ⟨267, true, (36111/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,4, false⟩, [51, 61, 95, 99, 19, 83, 80], ⟨347, true, (185083/500000)⟩⟩]
def state4 : List Endpoint := [⟨347, true, (185083/500000)⟩, ⟨267, true, (36111/250000)⟩, ⟨257, true, (76001/500000)⟩, ⟨247, true, (222619/1000000)⟩, ⟨479, true, (11177/100000)⟩, ⟨236, true, (11719/100000)⟩, ⟨16, false, (659251/1000000)⟩, ⟨145, false, (153/500)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨347, true, (185083/500000)⟩, ⟨267, true, (36111/250000)⟩, ⟨257, true, (76001/500000)⟩, ⟨247, true, (222619/1000000)⟩, ⟨479, true, (11177/100000)⟩, ⟨236, true, (11719/100000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨123, true, (288863/1000000)⟩, ⟨69, true, (80399/500000)⟩, ⟨49, true, (6441/31250)⟩, ⟨36, true, (111949/1000000)⟩, ⟨139, true, (320849/1000000)⟩, ⟨136, true, (157743/500000)⟩, ⟨125, true, (3003/10000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨34, true, (288863/1000000)⟩, ⟨379, true, (134849/1000000)⟩, ⟨47, true, (74963/500000)⟩, ⟨147, true, (57349/500000)⟩, ⟨149, true, (2259/20000)⟩, ⟨146, true, (157597/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨279, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 20, 21, 26, 31, 32, 34, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 56, 57, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 91, 93, 94, 96, 99, 100, 103, 106, 108, 109, 110, 113, 114, 115, 116] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [33, 38, 63, 65, 69, 52, 51], ⟨357, true, (23523/100000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [34, 39, 64, 66, 12, 14, 49], ⟨367, true, (72403/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 4,5, false⟩, [35, 40, 65, 67, 70, 49, 46], ⟨457, true, (57033/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,5, true⟩, [34, 58, 63, 8, 75, 72, 71], ⟨56, true, (39567/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [35, 59, 64, 9, 12, 30], ⟨136, false, (23551/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [36, 60, 65, 10, 19, 57, 52], ⟨156, true, (9541/50000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 7,9, true⟩, [37, 61, 66, 11, 64, 23, 10], ⟨679, true, (102229/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [33, 28, 20, 62, 81, 80, 78], ⟨26, true, (117357/1000000)⟩⟩]
def state5 : List Endpoint := [⟨26, true, (117357/1000000)⟩, ⟨679, true, (102229/1000000)⟩, ⟨156, true, (9541/50000)⟩, ⟨136, false, (23551/40000)⟩, ⟨56, true, (39567/200000)⟩, ⟨457, true, (57033/500000)⟩, ⟨367, true, (72403/500000)⟩, ⟨357, true, (23523/100000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [34, 29, 21, 63, 24, 15], ⟨36, true, (16697/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [35, 30, 22, 64, 24, 17], ⟨236, true, (134623/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [36, 29, 60, 10, 84, 83, 81], ⟨27, true, (5009/50000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [6, 50, 9, 61, 67, 32], ⟨147, true, (67257/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [7, 51, 10, 62, 65, 32, 54], ⟨479, true, (63643/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [8, 52, 11, 63, 65, 7], ⟨157, true, (97179/1000000)⟩⟩, ⟨.polynomial 32, [5, 81, 69], ⟨34, true, (39947/125000)⟩⟩, ⟨.polynomial 33, [81, 80, 1], ⟨15, true, (283179/1000000)⟩⟩]
def state6 : List Endpoint := [⟨15, true, (283179/1000000)⟩, ⟨34, true, (39947/125000)⟩, ⟨157, true, (97179/1000000)⟩, ⟨479, true, (63643/500000)⟩, ⟨147, true, (67257/500000)⟩, ⟨27, true, (5009/50000)⟩, ⟨236, true, (134623/1000000)⟩, ⟨36, true, (16697/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 34, [6, 76, 71], ⟨234, true, (320623/1000000)⟩⟩, ⟨.polynomial 35, [20, 76, 5], ⟨124, true, (450133/1000000)⟩⟩, ⟨.polynomial 36, [20, 77, 4], ⟨125, true, (342181/1000000)⟩⟩, ⟨.polynomial 37, [78, 20, 58], ⟨126, true, (82611/250000)⟩⟩, ⟨.polynomial 38, [19, 70, 6], ⟨135, true, (425409/1000000)⟩⟩, ⟨.polynomial 39, [71, 19, 60], ⟨136, true, (165403/500000)⟩⟩, ⟨.polynomial 40, [7, 0, 29, 77, 48], ⟨36, true, (150217/1000000)⟩⟩, ⟨.polynomial 41, [6, 1, 31, 78, 49], ⟨236, true, (151659/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (151659/1000000)⟩, ⟨36, true, (150217/1000000)⟩, ⟨136, true, (165403/500000)⟩, ⟨135, true, (425409/1000000)⟩, ⟨126, true, (82611/250000)⟩, ⟨125, true, (342181/1000000)⟩, ⟨124, true, (450133/1000000)⟩, ⟨234, true, (320623/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 4, [6, 79, 84, 80, 55], ⟨146, true, (161221/1000000)⟩⟩, ⟨.polynomial 42, [93, 66, 9, 69, 31], ⟨59, true, (26979/200000)⟩⟩, ⟨.polynomial 43, [87, 67, 7, 70, 32], ⟨259, true, (152827/1000000)⟩⟩, ⟨.polynomial 44, [84, 68, 6, 71, 33], ⟨359, true, (166827/1000000)⟩⟩, ⟨.polynomial 45, [36, 67, 8, 78, 23], ⟨127, true, (48911/500000)⟩⟩, ⟨.polynomial 6, [85, 70, 41, 76, 53], ⟨149, true, (118847/1000000)⟩⟩, ⟨.polynomial 7, [86, 69, 80, 5, 25], ⟨147, true, (67543/500000)⟩⟩, ⟨.polynomial 46, [10, 70, 81, 25, 26], ⟨157, true, (12167/125000)⟩⟩]
def state8 : List Endpoint := [⟨157, true, (12167/125000)⟩, ⟨147, true, (67543/500000)⟩, ⟨149, true, (118847/1000000)⟩, ⟨127, true, (48911/500000)⟩, ⟨359, true, (166827/1000000)⟩, ⟨259, true, (152827/1000000)⟩, ⟨59, true, (26979/200000)⟩, ⟨146, true, (161221/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 11, [15, 97, 88, 21, 40, 50, 60], ⟨37, true, (162751/1000000)⟩⟩, ⟨.polynomial 47, [16, 97, 89, 103, 41, 43, 61], ⟨39, true, (121811/500000)⟩⟩, ⟨.polynomial 14, [12, 97, 73, 0, 84, 43, 67], ⟨367, true, (39441/250000)⟩⟩, ⟨.polynomial 16, [5, 11, 47, 95, 88, 15, 61], ⟨269, true, (9987/62500)⟩⟩, ⟨.polynomial 48, [23, 43, 99, 92, 46, 86, 59], ⟨47, true, (172787/1000000)⟩⟩, ⟨.polynomial 49, [77, 44, 100, 16, 11, 87, 60], ⟨57, true, (113123/1000000)⟩⟩, ⟨.polynomial 50, [31, 45, 101, 16, 47, 88, 61], ⟨67, true, (21519/200000)⟩⟩, ⟨.polynomial 51, [100, 51, 83, 47, 12, 95, 63], ⟨249, true, (210471/1000000)⟩⟩]
def state9 : List Endpoint := [⟨249, true, (210471/1000000)⟩, ⟨67, true, (21519/200000)⟩, ⟨57, true, (113123/1000000)⟩, ⟨47, true, (172787/1000000)⟩, ⟨269, true, (9987/62500)⟩, ⟨367, true, (39441/250000)⟩, ⟨39, true, (121811/500000)⟩, ⟨37, true, (162751/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨249, true, (210471/1000000)⟩, ⟨67, true, (21519/200000)⟩, ⟨57, true, (113123/1000000)⟩, ⟨47, true, (172787/1000000)⟩, ⟨269, true, (9987/62500)⟩, ⟨367, true, (39441/250000)⟩, ⟨37, true, (162751/1000000)⟩, ⟨157, true, (12167/125000)⟩, ⟨147, true, (67543/500000)⟩, ⟨149, true, (118847/1000000)⟩, ⟨127, true, (48911/500000)⟩, ⟨359, true, (166827/1000000)⟩, ⟨259, true, (152827/1000000)⟩, ⟨236, true, (151659/1000000)⟩, ⟨36, true, (150217/1000000)⟩, ⟨34, true, (39947/125000)⟩, ⟨479, true, (63643/500000)⟩, ⟨27, true, (5009/50000)⟩, ⟨26, true, (117357/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨457, true, (57033/500000)⟩, ⟨357, true, (23523/100000)⟩, ⟨267, true, (36111/250000)⟩, ⟨257, true, (76001/500000)⟩, ⟨247, true, (222619/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨13, true, (279/1000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (279/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 25, 27, 29, 32, 36, 37, 39, 41, 42, 43, 46, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [15, 43, 58, 63, 26, 16, 40], ⟨379, true, (172347/1000000)⟩⟩, ⟨.polynomial 18, [15, 67, 58], ⟨34, true, (336217/1000000)⟩⟩, ⟨.polynomial 19, [5, 67, 10], ⟨14, true, (400873/1000000)⟩⟩, ⟨.polynomial 53, [5, 68, 10], ⟨15, true, (303459/1000000)⟩⟩, ⟨.polynomial 54, [69, 5, 48], ⟨16, true, (58719/200000)⟩⟩, ⟨.polynomial 20, [18, 65, 62], ⟨234, true, (337659/1000000)⟩⟩, ⟨.polynomial 55, [30, 16, 14], ⟨124, true, (455527/1000000)⟩⟩, ⟨.polynomial 21, [30, 17, 14], ⟨125, true, (8679/25000)⟩⟩]
def state10 : List Endpoint := [⟨125, true, (8679/25000)⟩, ⟨124, true, (455527/1000000)⟩, ⟨234, true, (337659/1000000)⟩, ⟨16, true, (58719/200000)⟩, ⟨15, true, (303459/1000000)⟩, ⟨14, true, (400873/1000000)⟩, ⟨34, true, (336217/1000000)⟩, ⟨379, true, (172347/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [18, 30, 52], ⟨126, true, (167633/500000)⟩⟩, ⟨.polynomial 56, [30, 63, 16], ⟨135, true, (212783/500000)⟩⟩, ⟨.polynomial 23, [64, 15, 54], ⟨136, true, (85941/250000)⟩⟩, ⟨.polynomial 24, [65, 10, 54], ⟨139, true, (358347/1000000)⟩⟩, ⟨.polynomial 26, [9, 50], ⟨49, true, (115519/500000)⟩⟩, ⟨.polynomial 27, [8, 51], ⟨69, true, (169209/1000000)⟩⟩, ⟨.polynomial 29, [8], ⟨123, true, (337659/1000000)⟩⟩, ⟨.polynomial 30, [11], ⟨13, true, (303459/1000000)⟩⟩]
def state11 : List Endpoint := [⟨13, true, (303459/1000000)⟩, ⟨123, true, (337659/1000000)⟩, ⟨69, true, (169209/1000000)⟩, ⟨49, true, (115519/500000)⟩, ⟨139, true, (358347/1000000)⟩, ⟨136, true, (85941/250000)⟩, ⟨135, true, (212783/500000)⟩, ⟨126, true, (167633/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [54, 59, 79, 81, 88, 9, 16], ⟨247, true, (117313/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [55, 60, 80, 82, 88, 9, 29], ⟨257, true, (196209/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [56, 61, 81, 83, 36, 9, 22], ⟨267, true, (173221/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [57, 62, 82, 84, 87, 9, 30], ⟨357, true, (13881/50000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,6, false⟩, [58, 63, 83, 85, 34, 9, 72], ⟨367, true, (79543/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [57, 78, 81, 34, 38, 27, 24], ⟨67, true, (125681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [58, 79, 82, 35, 7, 53], ⟨136, false, (581899/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [59, 80, 83, 36, 16, 81], ⟨146, true, (161981/1000000)⟩⟩]
def state12 : List Endpoint := [⟨146, true, (161981/1000000)⟩, ⟨136, false, (581899/1000000)⟩, ⟨67, true, (125681/1000000)⟩, ⟨367, true, (79543/500000)⟩, ⟨357, true, (13881/50000)⟩, ⟨267, true, (173221/1000000)⟩, ⟨257, true, (196209/1000000)⟩, ⟨247, true, (117313/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [60, 81, 84, 37, 16, 14, 75], ⟨156, true, (39517/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [61, 82, 85, 38, 37, 36, 73], ⟨569, true, (111833/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [57, 2, 15, 83, 99, 98, 96], ⟨26, true, (5977/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [58, 3, 16, 84, 25, 11], ⟨36, true, (164063/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [59, 4, 17, 85, 22, 13], ⟨236, true, (84129/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 6, 0,1, true⟩, [59, 75, 81, 86, 13, 26, 93], ⟨16, true, (295213/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 74, 9, 84, 14, 0], ⟨17, true, (299/3125)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 75, 10, 85, 16, 22], ⟨127, true, (107547/1000000)⟩⟩]
def state13 : List Endpoint := [⟨127, true, (107547/1000000)⟩, ⟨17, true, (299/3125)⟩, ⟨16, true, (295213/1000000)⟩, ⟨236, true, (84129/500000)⟩, ⟨36, true, (164063/1000000)⟩, ⟨26, true, (5977/50000)⟩, ⟨569, true, (111833/1000000)⟩, ⟨156, true, (39517/200000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨127, true, (107547/1000000)⟩, ⟨17, true, (299/3125)⟩, ⟨236, true, (84129/500000)⟩, ⟨36, true, (164063/1000000)⟩, ⟨26, true, (5977/50000)⟩, ⟨569, true, (111833/1000000)⟩, ⟨156, true, (39517/200000)⟩, ⟨146, true, (161981/1000000)⟩, ⟨136, false, (581899/1000000)⟩, ⟨67, true, (125681/1000000)⟩, ⟨367, true, (79543/500000)⟩, ⟨357, true, (13881/50000)⟩, ⟨267, true, (173221/1000000)⟩, ⟨257, true, (196209/1000000)⟩, ⟨247, true, (117313/500000)⟩, ⟨13, true, (303459/1000000)⟩, ⟨123, true, (337659/1000000)⟩, ⟨69, true, (169209/1000000)⟩, ⟨49, true, (115519/500000)⟩, ⟨139, true, (358347/1000000)⟩, ⟨135, true, (212783/500000)⟩, ⟨57, true, (113123/1000000)⟩, ⟨47, true, (172787/1000000)⟩, ⟨149, true, (118847/1000000)⟩, ⟨359, true, (166827/1000000)⟩, ⟨27, true, (5009/50000)⟩, ⟨56, true, (39567/200000)⟩, ⟨457, true, (57033/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 34, 35, 41, 43, 49, 51, 52, 57, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 45, 10, 55, 59, 7], ⟨147, true, (34201/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [9, 46, 11, 56, 57, 24, 48], ⟨479, true, (129793/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 47, 12, 57, 22, 8], ⟨157, true, (12449/125000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 48, 13, 58, 27, 49, 8], ⟨579, true, (107809/1000000)⟩⟩, ⟨.polynomial 32, [7, 69, 62], ⟨34, true, (350063/1000000)⟩⟩, ⟨.polynomial 33, [26, 6, 2], ⟨15, true, (61679/200000)⟩⟩, ⟨.polynomial 57, [7, 15, 51], ⟨16, true, (314361/1000000)⟩⟩, ⟨.polynomial 58, [8, 71, 51], ⟨19, true, (3521/12500)⟩⟩]
def state14 : List Endpoint := [⟨19, true, (3521/12500)⟩, ⟨16, true, (314361/1000000)⟩, ⟨15, true, (61679/200000)⟩, ⟨34, true, (350063/1000000)⟩, ⟨579, true, (107809/1000000)⟩, ⟨157, true, (12449/125000)⟩, ⟨479, true, (129793/1000000)⟩, ⟨147, true, (34201/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 34, [10, 69, 66], ⟨234, true, (177129/500000)⟩⟩, ⟨.polynomial 35, [23, 9, 8], ⟨124, true, (478977/1000000)⟩⟩, ⟨.polynomial 36, [23, 10, 7], ⟨125, true, (100837/250000)⟩⟩, ⟨.polynomial 37, [11, 23, 56], ⟨126, true, (46721/125000)⟩⟩, ⟨.polynomial 38, [23, 67, 9], ⟨135, true, (117553/250000)⟩⟩, ⟨.polynomial 39, [68, 23, 58], ⟨136, true, (172543/500000)⟩⟩, ⟨.polynomial 40, [9, 0, 29, 72, 46], ⟨36, true, (85011/500000)⟩⟩, ⟨.polynomial 41, [6, 1, 31, 73, 47], ⟨236, true, (87651/500000)⟩⟩]
def state15 : List Endpoint := [⟨236, true, (87651/500000)⟩, ⟨36, true, (85011/500000)⟩, ⟨136, true, (172543/500000)⟩, ⟨135, true, (117553/250000)⟩, ⟨126, true, (46721/125000)⟩, ⟨125, true, (100837/250000)⟩, ⟨124, true, (478977/1000000)⟩, ⟨234, true, (177129/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 4, [6, 74, 77, 75, 53], ⟨146, true, (33057/200000)⟩⟩, ⟨.polynomial 42, [83, 63, 11, 66, 45], ⟨59, true, (142559/1000000)⟩⟩, ⟨.polynomial 43, [80, 64, 7, 67, 46], ⟨259, true, (171417/1000000)⟩⟩, ⟨.polynomial 44, [79, 65, 6, 68, 47], ⟨359, true, (180443/1000000)⟩⟩, ⟨.polynomial 59, [35, 65, 13, 75, 28], ⟨17, true, (4937/50000)⟩⟩, ⟨.polynomial 45, [37, 66, 9, 76, 29], ⟨127, true, (113701/1000000)⟩⟩, ⟨.polynomial 6, [81, 68, 41, 74, 53], ⟨149, true, (12413/100000)⟩⟩, ⟨.polynomial 7, [82, 68, 78, 6, 31], ⟨147, true, (34333/250000)⟩⟩]
def state16 : List Endpoint := [⟨147, true, (34333/250000)⟩, ⟨149, true, (12413/100000)⟩, ⟨127, true, (113701/1000000)⟩, ⟨17, true, (4937/50000)⟩, ⟨359, true, (180443/1000000)⟩, ⟨259, true, (171417/1000000)⟩, ⟨59, true, (142559/1000000)⟩, ⟨146, true, (33057/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 46, [11, 69, 79, 30, 32], ⟨157, true, (13341/125000)⟩⟩, ⟨.polynomial 11, [16, 4, 84, 50, 41, 47, 59], ⟨37, true, (92897/500000)⟩⟩, ⟨.polynomial 47, [17, 18, 85, 94, 42, 44, 60], ⟨39, true, (276489/1000000)⟩⟩, ⟨.polynomial 14, [13, 91, 72, 0, 82, 44, 66], ⟨367, true, (33937/200000)⟩⟩, ⟨.polynomial 16, [5, 12, 47, 89, 84, 16, 60], ⟨269, true, (2841/15625)⟩⟩, ⟨.polynomial 48, [27, 44, 93, 88, 47, 84, 59], ⟨47, true, (181761/1000000)⟩⟩, ⟨.polynomial 49, [26, 45, 94, 17, 12, 85, 60], ⟨57, true, (32501/250000)⟩⟩, ⟨.polynomial 51, [93, 50, 80, 47, 12, 90, 62], ⟨249, true, (118621/500000)⟩⟩]
def state17 : List Endpoint := [⟨249, true, (118621/500000)⟩, ⟨57, true, (32501/250000)⟩, ⟨47, true, (181761/1000000)⟩, ⟨269, true, (2841/15625)⟩, ⟨367, true, (33937/200000)⟩, ⟨39, true, (276489/1000000)⟩, ⟨37, true, (92897/500000)⟩, ⟨157, true, (13341/125000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨249, true, (118621/500000)⟩, ⟨57, true, (32501/250000)⟩, ⟨47, true, (181761/1000000)⟩, ⟨269, true, (2841/15625)⟩, ⟨367, true, (33937/200000)⟩, ⟨37, true, (92897/500000)⟩, ⟨157, true, (13341/125000)⟩, ⟨147, true, (34333/250000)⟩, ⟨149, true, (12413/100000)⟩, ⟨127, true, (113701/1000000)⟩, ⟨17, true, (4937/50000)⟩, ⟨359, true, (180443/1000000)⟩, ⟨259, true, (171417/1000000)⟩, ⟨236, true, (87651/500000)⟩, ⟨36, true, (85011/500000)⟩, ⟨34, true, (350063/1000000)⟩, ⟨479, true, (129793/1000000)⟩, ⟨26, true, (5977/50000)⟩, ⟨67, true, (125681/1000000)⟩, ⟨357, true, (13881/50000)⟩, ⟨267, true, (173221/1000000)⟩, ⟨257, true, (196209/1000000)⟩, ⟨247, true, (117313/500000)⟩, ⟨13, true, (303459/1000000)⟩, ⟨27, true, (5009/50000)⟩, ⟨56, true, (39567/200000)⟩, ⟨457, true, (57033/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 27, 30, 36, 41, 43, 44, 45, 46, 47, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 52, [15, 43, 58, 63, 23, 16, 40], ⟨379, true, (181257/1000000)⟩⟩, ⟨.polynomial 18, [15, 65, 58], ⟨34, true, (178011/500000)⟩⟩, ⟨.polynomial 19, [4, 12, 9], ⟨14, true, (417833/1000000)⟩⟩, ⟨.polynomial 53, [4, 13, 9], ⟨15, true, (20967/62500)⟩⟩, ⟨.polynomial 54, [14, 22, 48], ⟨16, true, (317421/1000000)⟩⟩, ⟨.polynomial 20, [18, 65, 62], ⟨234, true, (180651/500000)⟩⟩, ⟨.polynomial 55, [28, 15, 13], ⟨124, true, (485659/1000000)⟩⟩, ⟨.polynomial 21, [28, 16, 13], ⟨125, true, (208319/500000)⟩⟩]
def state18 : List Endpoint := [⟨125, true, (208319/500000)⟩, ⟨124, true, (485659/1000000)⟩, ⟨234, true, (180651/500000)⟩, ⟨16, true, (317421/1000000)⟩, ⟨15, true, (20967/62500)⟩, ⟨14, true, (417833/1000000)⟩, ⟨34, true, (178011/500000)⟩, ⟨379, true, (181257/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 22, [17, 28, 52], ⟨126, true, (189961/500000)⟩⟩, ⟨.polynomial 56, [28, 63, 15], ⟨135, true, (119337/250000)⟩⟩, ⟨.polynomial 23, [64, 14, 54], ⟨136, true, (71137/200000)⟩⟩, ⟨.polynomial 24, [65, 10, 54], ⟨139, true, (367257/1000000)⟩⟩, ⟨.polynomial 26, [9, 50], ⟨49, true, (240813/1000000)⟩⟩, ⟨.polynomial 27, [8, 51], ⟨69, true, (182941/1000000)⟩⟩, ⟨.polynomial 29, [8], ⟨123, true, (180651/500000)⟩⟩, ⟨.polynomial 30, [11], ⟨13, true, (20967/62500)⟩⟩]
def state19 : List Endpoint := [⟨13, true, (20967/62500)⟩, ⟨123, true, (180651/500000)⟩, ⟨69, true, (182941/1000000)⟩, ⟨49, true, (240813/1000000)⟩, ⟨139, true, (367257/1000000)⟩, ⟨136, true, (71137/200000)⟩, ⟨135, true, (119337/250000)⟩, ⟨126, true, (189961/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [54, 59, 79, 26, 86, 9, 16], ⟨247, true, (247851/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [55, 60, 80, 27, 86, 9, 29], ⟨257, true, (54511/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [56, 61, 81, 28, 35, 9, 21], ⟨267, true, (94801/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [57, 62, 82, 29, 85, 9, 30], ⟨357, true, (37063/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [56, 77, 80, 33, 44, 25, 22], ⟨67, true, (16739/125000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [57, 78, 81, 34, 6, 52], ⟨136, false, (578567/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [58, 79, 82, 35, 15, 80], ⟨146, true, (166227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [59, 80, 83, 36, 15, 13, 74], ⟨156, true, (214671/1000000)⟩⟩]
def state20 : List Endpoint := [⟨156, true, (214671/1000000)⟩, ⟨146, true, (166227/1000000)⟩, ⟨136, false, (578567/1000000)⟩, ⟨67, true, (16739/125000)⟩, ⟨357, true, (37063/125000)⟩, ⟨267, true, (94801/500000)⟩, ⟨257, true, (54511/250000)⟩, ⟨247, true, (247851/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [60, 81, 84, 37, 36, 35, 72], ⟨569, true, (116371/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [56, 2, 14, 82, 96, 95, 93], ⟨26, true, (6023/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [57, 3, 15, 83, 24, 10], ⟨36, true, (18007/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [58, 4, 16, 84, 21, 12], ⟨236, true, (184953/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 72, 32, 82, 12, 23], ⟨17, true, (104947/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 73, 33, 83, 14, 20], ⟨127, true, (23829/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 74, 34, 84, 88, 7], ⟨147, true, (69137/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [9, 75, 35, 85, 86, 39, 77], ⟨479, true, (132027/1000000)⟩⟩]
def state21 : List Endpoint := [⟨479, true, (132027/1000000)⟩, ⟨147, true, (69137/500000)⟩, ⟨127, true, (23829/200000)⟩, ⟨17, true, (104947/1000000)⟩, ⟨236, true, (184953/1000000)⟩, ⟨36, true, (18007/100000)⟩, ⟨26, true, (6023/50000)⟩, ⟨569, true, (116371/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 76, 36, 86, 22, 8], ⟨157, true, (27809/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 77, 37, 87, 44, 78, 8], ⟨579, true, (27703/250000)⟩⟩, ⟨.polynomial 32, [7, 98, 91], ⟨34, true, (36607/100000)⟩⟩, ⟨.polynomial 33, [36, 6, 2], ⟨15, true, (346187/1000000)⟩⟩, ⟨.polynomial 57, [7, 15, 80], ⟨16, true, (331859/1000000)⟩⟩, ⟨.polynomial 58, [8, 100, 80], ⟨19, true, (290947/1000000)⟩⟩, ⟨.polynomial 34, [10, 98, 95], ⟨234, true, (370953/1000000)⟩⟩, ⟨.polynomial 35, [22, 9, 8], ⟨124, true, (50527/100000)⟩⟩]
def state22 : List Endpoint := [⟨124, true, (50527/100000)⟩, ⟨234, true, (370953/1000000)⟩, ⟨19, true, (290947/1000000)⟩, ⟨16, true, (331859/1000000)⟩, ⟨15, true, (346187/1000000)⟩, ⟨34, true, (36607/100000)⟩, ⟨579, true, (27703/250000)⟩, ⟨157, true, (27809/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨124, true, (50527/100000)⟩, ⟨234, true, (370953/1000000)⟩, ⟨19, true, (290947/1000000)⟩, ⟨16, true, (331859/1000000)⟩, ⟨15, true, (346187/1000000)⟩, ⟨34, true, (36607/100000)⟩, ⟨579, true, (27703/250000)⟩, ⟨157, true, (27809/250000)⟩, ⟨479, true, (132027/1000000)⟩, ⟨127, true, (23829/200000)⟩, ⟨26, true, (6023/50000)⟩, ⟨156, true, (214671/1000000)⟩, ⟨136, false, (578567/1000000)⟩, ⟨67, true, (16739/125000)⟩, ⟨357, true, (37063/125000)⟩, ⟨267, true, (94801/500000)⟩, ⟨257, true, (54511/250000)⟩, ⟨247, true, (247851/1000000)⟩, ⟨13, true, (20967/62500)⟩, ⟨123, true, (180651/500000)⟩, ⟨69, true, (182941/1000000)⟩, ⟨49, true, (240813/1000000)⟩, ⟨139, true, (367257/1000000)⟩, ⟨136, true, (71137/200000)⟩, ⟨47, true, (181761/1000000)⟩, ⟨27, true, (5009/50000)⟩, ⟨56, true, (39567/200000)⟩, ⟨457, true, (57033/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨29, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 42, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 36, [16, 9, 7], ⟨125, true, (17937/40000)⟩⟩, ⟨.polynomial 37, [10, 16, 46], ⟨126, true, (401747/1000000)⟩⟩, ⟨.polynomial 38, [16, 57, 9], ⟨135, true, (25037/50000)⟩⟩, ⟨.polynomial 40, [8, 26, 21, 61, 35], ⟨36, true, (184147/1000000)⟩⟩, ⟨.polynomial 41, [5, 27, 23, 62, 36], ⟨236, true, (18887/100000)⟩⟩, ⟨.polynomial 4, [5, 63, 66, 64, 42], ⟨146, true, (16899/100000)⟩⟩, ⟨.polynomial 42, [72, 52, 10, 55, 34], ⟨59, true, (38511/250000)⟩⟩, ⟨.polynomial 43, [69, 53, 6, 56, 35], ⟨259, true, (185117/1000000)⟩⟩]
def state23 : List Endpoint := [⟨259, true, (185117/1000000)⟩, ⟨59, true, (38511/250000)⟩, ⟨146, true, (16899/100000)⟩, ⟨236, true, (18887/100000)⟩, ⟨36, true, (184147/1000000)⟩, ⟨135, true, (25037/50000)⟩, ⟨126, true, (401747/1000000)⟩, ⟨125, true, (17937/40000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 44, [68, 54, 5, 57, 36], ⟨359, true, (189721/1000000)⟩⟩, ⟨.polynomial 59, [27, 54, 12, 64, 21], ⟨17, true, (26817/250000)⟩⟩, ⟨.polynomial 45, [29, 55, 8, 65, 22], ⟨127, true, (61327/500000)⟩⟩, ⟨.polynomial 6, [70, 57, 33, 63, 42], ⟨149, true, (62693/500000)⟩⟩, ⟨.polynomial 7, [71, 57, 67, 6, 24], ⟨147, true, (69359/500000)⟩⟩, ⟨.polynomial 46, [10, 58, 68, 24, 25], ⟨157, true, (28749/250000)⟩⟩, ⟨.polynomial 11, [15, 4, 73, 39, 33, 38, 48], ⟨37, true, (49911/250000)⟩⟩, ⟨.polynomial 47, [16, 17, 74, 83, 34, 36, 49], ⟨39, true, (148019/500000)⟩⟩]
def state24 : List Endpoint := [⟨39, true, (148019/500000)⟩, ⟨37, true, (49911/250000)⟩, ⟨157, true, (28749/250000)⟩, ⟨147, true, (69359/500000)⟩, ⟨149, true, (62693/500000)⟩, ⟨127, true, (61327/500000)⟩, ⟨17, true, (26817/250000)⟩, ⟨359, true, (189721/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 14, [39, 80, 61, 0, 71, 36, 55], ⟨367, true, (179101/1000000)⟩⟩, ⟨.polynomial 16, [5, 12, 39, 78, 73, 15, 49], ⟨269, true, (193867/1000000)⟩⟩, ⟨.polynomial 48, [26, 36, 82, 77, 39, 73, 48], ⟨47, true, (95093/500000)⟩⟩, ⟨.polynomial 49, [25, 37, 83, 16, 12, 74, 49], ⟨57, true, (142129/1000000)⟩⟩, ⟨.polynomial 51, [82, 42, 69, 39, 12, 79, 51], ⟨249, true, (252231/1000000)⟩⟩, ⟨.polynomial 52, [26, 65, 80, 85, 39, 29, 62], ⟨379, true, (189747/1000000)⟩⟩, ⟨.polynomial 18, [18, 87, 80], ⟨34, true, (370147/1000000)⟩⟩, ⟨.polynomial 19, [4, 13, 10], ⟨14, true, (109043/250000)⟩⟩]
def state25 : List Endpoint := [⟨14, true, (109043/250000)⟩, ⟨34, true, (370147/1000000)⟩, ⟨379, true, (189747/1000000)⟩, ⟨249, true, (252231/1000000)⟩, ⟨57, true, (142129/1000000)⟩, ⟨47, true, (95093/500000)⟩, ⟨269, true, (193867/1000000)⟩, ⟨367, true, (179101/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 53, [4, 14, 10], ⟨15, true, (364393/1000000)⟩⟩, ⟨.polynomial 54, [15, 38, 70], ⟨16, true, (16709/50000)⟩⟩, ⟨.polynomial 20, [21, 87, 84], ⟨234, true, (37487/100000)⟩⟩, ⟨.polynomial 55, [44, 16, 14], ⟨124, true, (509223/1000000)⟩⟩, ⟨.polynomial 21, [44, 17, 14], ⟨125, true, (227847/500000)⟩⟩, ⟨.polynomial 22, [18, 44, 74], ⟨126, true, (50657/125000)⟩⟩, ⟨.polynomial 56, [44, 85, 16], ⟨135, true, (1009/2000)⟩⟩, ⟨.polynomial 23, [86, 14, 76], ⟨136, true, (365101/1000000)⟩⟩]
def state26 : List Endpoint := [⟨136, true, (365101/1000000)⟩, ⟨135, true, (1009/2000)⟩, ⟨126, true, (50657/125000)⟩, ⟨125, true, (227847/500000)⟩, ⟨124, true, (509223/1000000)⟩, ⟨234, true, (37487/100000)⟩, ⟨16, true, (16709/50000)⟩, ⟨15, true, (364393/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨136, true, (365101/1000000)⟩, ⟨135, true, (1009/2000)⟩, ⟨126, true, (50657/125000)⟩, ⟨125, true, (227847/500000)⟩, ⟨124, true, (509223/1000000)⟩, ⟨234, true, (37487/100000)⟩, ⟨16, true, (16709/50000)⟩, ⟨15, true, (364393/1000000)⟩, ⟨14, true, (109043/250000)⟩, ⟨34, true, (370147/1000000)⟩, ⟨379, true, (189747/1000000)⟩, ⟨249, true, (252231/1000000)⟩, ⟨57, true, (142129/1000000)⟩, ⟨47, true, (95093/500000)⟩, ⟨269, true, (193867/1000000)⟩, ⟨367, true, (179101/1000000)⟩, ⟨37, true, (49911/250000)⟩, ⟨149, true, (62693/500000)⟩, ⟨17, true, (26817/250000)⟩, ⟨359, true, (189721/1000000)⟩, ⟨259, true, (185117/1000000)⟩, ⟨236, true, (18887/100000)⟩, ⟨26, true, (6023/50000)⟩, ⟨27, true, (5009/50000)⟩, ⟨56, true, (39567/200000)⟩, ⟨457, true, (57033/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 20, 22, 23, 24, 27, 42, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 24, [53, 10, 42], ⟨139, true, (375747/1000000)⟩⟩, ⟨.polynomial 26, [9, 38], ⟨49, true, (125691/500000)⟩⟩, ⟨.polynomial 27, [8, 39], ⟨69, true, (963/5000)⟩⟩, ⟨.polynomial 29, [8], ⟨123, true, (37487/100000)⟩⟩, ⟨.polynomial 30, [11], ⟨13, true, (364393/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [42, 47, 67, 23, 73, 9, 16], ⟨247, true, (258123/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [43, 48, 68, 24, 73, 9, 26], ⟨257, true, (115013/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [44, 49, 69, 25, 29, 9, 21], ⟨267, true, (199739/1000000)⟩⟩]
def state27 : List Endpoint := [⟨267, true, (199739/1000000)⟩, ⟨257, true, (115013/500000)⟩, ⟨247, true, (258123/1000000)⟩, ⟨13, true, (364393/1000000)⟩, ⟨123, true, (37487/100000)⟩, ⟨69, true, (963/5000)⟩, ⟨49, true, (125691/500000)⟩, ⟨139, true, (375747/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [45, 50, 70, 26, 73, 9, 27], ⟨357, true, (307627/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 0,7, true⟩, [44, 65, 68, 30, 32, 25, 22], ⟨67, true, (8747/62500)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [45, 66, 69, 31, 6, 40], ⟨136, false, (115331/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [46, 67, 70, 32, 15, 68], ⟨146, true, (169547/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [47, 68, 71, 33, 15, 13, 62], ⟨156, true, (224001/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [48, 69, 72, 34, 6, 4, 38], ⟨567, true, (157681/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [49, 70, 73, 35, 34, 33, 61], ⟨569, true, (119609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [45, 3, 15, 71, 84, 83, 81], ⟨26, true, (121187/1000000)⟩⟩]
def state28 : List Endpoint := [⟨26, true, (121187/1000000)⟩, ⟨569, true, (119609/1000000)⟩, ⟨567, true, (157681/1000000)⟩, ⟨156, true, (224001/1000000)⟩, ⟨146, true, (169547/1000000)⟩, ⟨136, false, (115331/200000)⟩, ⟨67, true, (8747/62500)⟩, ⟨357, true, (307627/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [46, 4, 16, 72, 25, 11], ⟨36, true, (192847/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [47, 5, 17, 73, 22, 13], ⟨236, true, (97963/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [48, 6, 18, 74, 48], ⟨146, false, (209197/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 62, 34, 72, 14, 25], ⟨17, true, (56331/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 63, 35, 73, 16, 22], ⟨127, true, (62907/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [10, 64, 36, 74, 78, 9], ⟨147, true, (34817/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,6, false⟩, [11, 65, 37, 75, 78, 3], ⟨467, false, (268443/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [12, 66, 38, 76, 77, 40, 68], ⟨479, true, (26611/200000)⟩⟩]
def state29 : List Endpoint := [⟨479, true, (26611/200000)⟩, ⟨467, false, (268443/1000000)⟩, ⟨147, true, (34817/250000)⟩, ⟨127, true, (62907/500000)⟩, ⟨17, true, (56331/500000)⟩, ⟨146, false, (209197/500000)⟩, ⟨236, true, (97963/500000)⟩, ⟨36, true, (192847/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 67, 39, 77, 25, 11], ⟨157, true, (7343/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 68, 40, 78, 44, 69, 10], ⟨579, true, (11289/100000)⟩⟩, ⟨.polynomial 32, [9, 89, 82], ⟨34, true, (378847/1000000)⟩⟩, ⟨.polynomial 33, [39, 7, 2], ⟨15, true, (372279/1000000)⟩⟩, ⟨.polynomial 57, [8, 18, 71], ⟨16, true, (172807/500000)⟩⟩, ⟨.polynomial 58, [9, 91, 71], ⟨19, true, (149331/500000)⟩⟩, ⟨.polynomial 34, [12, 89, 86], ⟨234, true, (190963/500000)⟩⟩, ⟨.polynomial 35, [25, 10, 9], ⟨124, true, (104641/200000)⟩⟩]
def state30 : List Endpoint := [⟨124, true, (104641/200000)⟩, ⟨234, true, (190963/500000)⟩, ⟨19, true, (149331/500000)⟩, ⟨16, true, (172807/500000)⟩, ⟨15, true, (372279/1000000)⟩, ⟨34, true, (378847/1000000)⟩, ⟨579, true, (11289/100000)⟩, ⟨157, true, (7343/62500)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [25, 11, 7], ⟨125, true, (29583/62500)⟩⟩, ⟨.polynomial 37, [12, 25, 76], ⟨126, true, (418553/1000000)⟩⟩, ⟨.polynomial 38, [25, 87, 9], ⟨135, true, (103623/200000)⟩⟩, ⟨.polynomial 60, [103, 5, 101, 33, 74], ⟨29, true, (3791/40000)⟩⟩, ⟨.polynomial 40, [9, 36, 31, 92, 66], ⟨36, true, (196471/1000000)⟩⟩, ⟨.polynomial 41, [6, 37, 33, 93, 67], ⟨236, true, (39773/200000)⟩⟩, ⟨.polynomial 4, [6, 94, 97, 95, 73], ⟨146, true, (171517/1000000)⟩⟩, ⟨.polynomial 42, [103, 83, 11, 86, 65], ⟨59, true, (80987/500000)⟩⟩]
def state31 : List Endpoint := [⟨59, true, (80987/500000)⟩, ⟨146, true, (171517/1000000)⟩, ⟨236, true, (39773/200000)⟩, ⟨36, true, (196471/1000000)⟩, ⟨29, true, (3791/40000)⟩, ⟨135, true, (103623/200000)⟩, ⟨126, true, (418553/1000000)⟩, ⟨125, true, (29583/62500)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨59, true, (80987/500000)⟩, ⟨146, true, (171517/1000000)⟩, ⟨236, true, (39773/200000)⟩, ⟨36, true, (196471/1000000)⟩, ⟨29, true, (3791/40000)⟩, ⟨135, true, (103623/200000)⟩, ⟨126, true, (418553/1000000)⟩, ⟨125, true, (29583/62500)⟩, ⟨234, true, (190963/500000)⟩, ⟨19, true, (149331/500000)⟩, ⟨16, true, (172807/500000)⟩, ⟨34, true, (378847/1000000)⟩, ⟨579, true, (11289/100000)⟩, ⟨479, true, (26611/200000)⟩, ⟨467, false, (268443/1000000)⟩, ⟨26, true, (121187/1000000)⟩, ⟨567, true, (157681/1000000)⟩, ⟨156, true, (224001/1000000)⟩, ⟨136, false, (115331/200000)⟩, ⟨357, true, (307627/1000000)⟩, ⟨267, true, (199739/1000000)⟩, ⟨257, true, (115013/500000)⟩, ⟨247, true, (258123/1000000)⟩, ⟨13, true, (364393/1000000)⟩, ⟨123, true, (37487/100000)⟩, ⟨69, true, (963/5000)⟩, ⟨49, true, (125691/500000)⟩, ⟨139, true, (375747/1000000)⟩, ⟨136, true, (365101/1000000)⟩, ⟨57, true, (142129/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨457, true, (57033/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 16, 17, 24, 26, 27, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 52, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 43, [66, 50, 7, 53, 32], ⟨259, true, (38537/200000)⟩⟩, ⟨.polynomial 44, [65, 51, 6, 54, 33], ⟨359, true, (97501/500000)⟩⟩, ⟨.polynomial 59, [25, 51, 12, 61, 20], ⟨17, true, (57253/500000)⟩⟩, ⟨.polynomial 45, [27, 52, 9, 62, 21], ⟨127, true, (127959/1000000)⟩⟩, ⟨.polynomial 6, [67, 54, 31, 60, 39], ⟨149, true, (63291/500000)⟩⟩, ⟨.polynomial 7, [68, 54, 64, 6, 23], ⟨147, true, (69793/500000)⟩⟩, ⟨.polynomial 46, [11, 55, 65, 23, 24], ⟨157, true, (29921/250000)⟩⟩, ⟨.polynomial 47, [15, 16, 70, 11, 31, 33, 45], ⟨39, true, (39087/125000)⟩⟩]
def state32 : List Endpoint := [⟨39, true, (39087/125000)⟩, ⟨157, true, (29921/250000)⟩, ⟨147, true, (69793/500000)⟩, ⟨149, true, (63291/500000)⟩, ⟨127, true, (127959/1000000)⟩, ⟨17, true, (57253/500000)⟩, ⟨359, true, (97501/500000)⟩, ⟨259, true, (38537/200000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 14, [36, 76, 57, 0, 67, 33, 51], ⟨367, true, (186769/1000000)⟩⟩, ⟨.polynomial 16, [4, 11, 36, 74, 69, 15, 45], ⟨269, true, (201819/1000000)⟩⟩, ⟨.polynomial 48, [23, 33, 78, 73, 36, 69, 44], ⟨47, true, (24711/125000)⟩⟩, ⟨.polynomial 61, [41, 70, 27, 34, 40, 39, 46], ⟨67, true, (36437/250000)⟩⟩, ⟨.polynomial 49, [24, 35, 80, 17, 12, 71, 46], ⟨57, true, (75641/500000)⟩⟩, ⟨.polynomial 51, [79, 40, 66, 37, 12, 76, 48], ⟨249, true, (261219/1000000)⟩⟩, ⟨.polynomial 52, [25, 62, 77, 82, 37, 27, 59], ⟨379, true, (98447/500000)⟩⟩, ⟨.polynomial 18, [18, 84, 77], ⟨34, true, (382471/1000000)⟩⟩]
def state33 : List Endpoint := [⟨34, true, (382471/1000000)⟩, ⟨379, true, (98447/500000)⟩, ⟨249, true, (261219/1000000)⟩, ⟨57, true, (75641/500000)⟩, ⟨67, true, (36437/250000)⟩, ⟨47, true, (24711/125000)⟩, ⟨269, true, (201819/1000000)⟩, ⟨367, true, (186769/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 19, [5, 13, 10], ⟨14, true, (22589/50000)⟩⟩, ⟨.polynomial 53, [4, 14, 10], ⟨15, true, (6023/15625)⟩⟩, ⟨.polynomial 54, [15, 6, 67], ⟨16, true, (176627/500000)⟩⟩, ⟨.polynomial 20, [21, 84, 81], ⟨234, true, (76973/200000)⟩⟩, ⟨.polynomial 55, [42, 16, 14], ⟨124, true, (131417/250000)⟩⟩, ⟨.polynomial 21, [42, 17, 14], ⟨125, true, (477669/1000000)⟩⟩, ⟨.polynomial 22, [18, 42, 71], ⟨126, true, (210349/500000)⟩⟩, ⟨.polynomial 56, [42, 82, 16], ⟨135, true, (520311/1000000)⟩⟩]
def state34 : List Endpoint := [⟨135, true, (520311/1000000)⟩, ⟨126, true, (210349/500000)⟩, ⟨125, true, (477669/1000000)⟩, ⟨124, true, (131417/250000)⟩, ⟨234, true, (76973/200000)⟩, ⟨16, true, (176627/500000)⟩, ⟨15, true, (6023/15625)⟩, ⟨14, true, (22589/50000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨135, true, (520311/1000000)⟩, ⟨126, true, (210349/500000)⟩, ⟨125, true, (477669/1000000)⟩, ⟨124, true, (131417/250000)⟩, ⟨234, true, (76973/200000)⟩, ⟨16, true, (176627/500000)⟩, ⟨15, true, (6023/15625)⟩, ⟨14, true, (22589/50000)⟩, ⟨34, true, (382471/1000000)⟩, ⟨379, true, (98447/500000)⟩, ⟨249, true, (261219/1000000)⟩, ⟨57, true, (75641/500000)⟩, ⟨47, true, (24711/125000)⟩, ⟨269, true, (201819/1000000)⟩, ⟨367, true, (186769/1000000)⟩, ⟨149, true, (63291/500000)⟩, ⟨17, true, (57253/500000)⟩, ⟨359, true, (97501/500000)⟩, ⟨259, true, (38537/200000)⟩, ⟨236, true, (39773/200000)⟩, ⟨467, false, (268443/1000000)⟩, ⟨26, true, (121187/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨457, true, (57033/500000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 19, 21, 22, 23, 26, 38, 39, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 23, [51, 14, 41], ⟨136, true, (372769/1000000)⟩⟩, ⟨.polynomial 24, [52, 10, 41], ⟨139, true, (191447/500000)⟩⟩, ⟨.polynomial 62, [14, 22], ⟨67, true, (145813/1000000)⟩⟩, ⟨.polynomial 26, [10, 38], ⟨49, true, (260377/1000000)⟩⟩, ⟨.polynomial 27, [9, 39], ⟨69, true, (203593/1000000)⟩⟩, ⟨.polynomial 29, [9], ⟨123, true, (76973/200000)⟩⟩, ⟨.polynomial 30, [12], ⟨13, true, (6023/15625)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [42, 47, 67, 23, 73, 10, 17], ⟨247, true, (66389/250000)⟩⟩]
def state35 : List Endpoint := [⟨247, true, (66389/250000)⟩, ⟨13, true, (6023/15625)⟩, ⟨123, true, (76973/200000)⟩, ⟨69, true, (203593/1000000)⟩, ⟨49, true, (260377/1000000)⟩, ⟨67, true, (145813/1000000)⟩, ⟨139, true, (191447/500000)⟩, ⟨136, true, (372769/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [43, 48, 68, 24, 73, 10, 26], ⟨257, true, (4743/20000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [44, 49, 69, 25, 30, 10, 22], ⟨267, true, (103379/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [45, 50, 70, 26, 73, 10, 27], ⟨357, true, (157017/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [44, 65, 68, 30, 5, 39], ⟨136, false, (575247/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [45, 66, 69, 31, 15, 67], ⟨146, true, (34373/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [46, 67, 70, 32, 15, 13, 61], ⟨156, true, (9173/40000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [47, 68, 71, 33, 5, 3, 37], ⟨567, true, (159587/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [48, 69, 72, 34, 33, 32, 60], ⟨569, true, (121419/1000000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (121419/1000000)⟩, ⟨567, true, (159587/1000000)⟩, ⟨156, true, (9173/40000)⟩, ⟨146, true, (34373/200000)⟩, ⟨136, false, (575247/1000000)⟩, ⟨357, true, (157017/500000)⟩, ⟨267, true, (103379/500000)⟩, ⟨257, true, (4743/20000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 3, 15, 70, 83, 82, 80], ⟨26, true, (121779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [45, 4, 16, 71, 25, 10], ⟨36, true, (203563/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [46, 5, 17, 72, 22, 12], ⟨236, true, (204517/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 60, 33, 70, 12, 24], ⟨17, true, (119429/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 61, 34, 71, 14, 21], ⟨127, true, (26047/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 62, 35, 72, 76, 8], ⟨147, true, (8749/62500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 63, 36, 73, 74, 37, 65], ⟨479, true, (133973/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 64, 37, 74, 23, 9], ⟨157, true, (121193/1000000)⟩⟩]
def state37 : List Endpoint := [⟨157, true, (121193/1000000)⟩, ⟨479, true, (133973/1000000)⟩, ⟨147, true, (8749/62500)⟩, ⟨127, true, (26047/200000)⟩, ⟨17, true, (119429/1000000)⟩, ⟨236, true, (204517/1000000)⟩, ⟨36, true, (203563/1000000)⟩, ⟨26, true, (121779/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [12, 65, 38, 75, 41, 66, 8], ⟨579, true, (22817/200000)⟩⟩, ⟨.polynomial 32, [7, 86, 79], ⟨34, true, (389563/1000000)⟩⟩, ⟨.polynomial 33, [37, 6, 2], ⟨15, true, (12247/31250)⟩⟩, ⟨.polynomial 57, [7, 24, 68], ⟨16, true, (179121/500000)⟩⟩, ⟨.polynomial 58, [8, 88, 68], ⟨19, true, (305429/1000000)⟩⟩, ⟨.polynomial 34, [10, 86, 83], ⟨234, true, (390517/1000000)⟩⟩, ⟨.polynomial 35, [22, 9, 8], ⟨124, true, (21431/40000)⟩⟩, ⟨.polynomial 36, [22, 10, 7], ⟨125, true, (244289/500000)⟩⟩]
def state38 : List Endpoint := [⟨125, true, (244289/500000)⟩, ⟨124, true, (21431/40000)⟩, ⟨234, true, (390517/1000000)⟩, ⟨19, true, (305429/1000000)⟩, ⟨16, true, (179121/500000)⟩, ⟨15, true, (12247/31250)⟩, ⟨34, true, (389563/1000000)⟩, ⟨579, true, (22817/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 37, [11, 22, 73], ⟨126, true, (429993/1000000)⟩⟩, ⟨.polynomial 38, [22, 84, 9], ⟨135, true, (528227/1000000)⟩⟩, ⟨.polynomial 60, [100, 5, 98, 30, 71], ⟨29, true, (9733/100000)⟩⟩, ⟨.polynomial 40, [9, 34, 28, 89, 63], ⟨36, true, (206579/1000000)⟩⟩, ⟨.polynomial 41, [6, 35, 30, 90, 64], ⟨236, true, (206921/1000000)⟩⟩, ⟨.polynomial 4, [6, 91, 94, 92, 70], ⟨146, true, (173289/1000000)⟩⟩, ⟨.polynomial 42, [100, 80, 11, 83, 62], ⟨59, true, (167939/1000000)⟩⟩, ⟨.polynomial 43, [97, 81, 7, 84, 63], ⟨259, true, (4933/25000)⟩⟩]
def state39 : List Endpoint := [⟨259, true, (4933/25000)⟩, ⟨59, true, (167939/1000000)⟩, ⟨146, true, (173289/1000000)⟩, ⟨236, true, (206921/1000000)⟩, ⟨36, true, (206579/1000000)⟩, ⟨29, true, (9733/100000)⟩, ⟨135, true, (528227/1000000)⟩, ⟨126, true, (429993/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨259, true, (4933/25000)⟩, ⟨59, true, (167939/1000000)⟩, ⟨146, true, (173289/1000000)⟩, ⟨236, true, (206921/1000000)⟩, ⟨36, true, (206579/1000000)⟩, ⟨29, true, (9733/100000)⟩, ⟨135, true, (528227/1000000)⟩, ⟨126, true, (429993/1000000)⟩, ⟨125, true, (244289/500000)⟩, ⟨234, true, (390517/1000000)⟩, ⟨19, true, (305429/1000000)⟩, ⟨16, true, (179121/500000)⟩, ⟨34, true, (389563/1000000)⟩, ⟨579, true, (22817/200000)⟩, ⟨479, true, (133973/1000000)⟩, ⟨26, true, (121779/1000000)⟩, ⟨569, true, (121419/1000000)⟩, ⟨567, true, (159587/1000000)⟩, ⟨156, true, (9173/40000)⟩, ⟨136, false, (575247/1000000)⟩, ⟨357, true, (157017/500000)⟩, ⟨267, true, (103379/500000)⟩, ⟨257, true, (4743/20000)⟩, ⟨247, true, (66389/250000)⟩, ⟨13, true, (6023/15625)⟩, ⟨123, true, (76973/200000)⟩, ⟨69, true, (203593/1000000)⟩, ⟨49, true, (260377/1000000)⟩, ⟨139, true, (191447/500000)⟩, ⟨136, true, (372769/1000000)⟩, ⟨57, true, (75641/500000)⟩, ⟨56, true, (39567/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 14, 15, 17, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 51, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 44, [64, 50, 6, 53, 32], ⟨359, true, (7923/40000)⟩⟩, ⟨.polynomial 59, [25, 50, 12, 60, 20], ⟨17, true, (30059/250000)⟩⟩, ⟨.polynomial 45, [27, 51, 9, 61, 21], ⟨127, true, (131737/1000000)⟩⟩, ⟨.polynomial 6, [66, 53, 31, 59, 38], ⟨149, true, (127589/1000000)⟩⟩, ⟨.polynomial 7, [67, 53, 63, 6, 23], ⟨147, true, (70107/500000)⟩⟩, ⟨.polynomial 46, [11, 54, 64, 23, 24], ⟨157, true, (122473/1000000)⟩⟩, ⟨.polynomial 47, [15, 16, 69, 11, 31, 33, 44], ⟨39, true, (327477/1000000)⟩⟩, ⟨.polynomial 14, [36, 75, 56, 0, 66, 33, 50], ⟨367, true, (38789/200000)⟩⟩]
def state40 : List Endpoint := [⟨367, true, (38789/200000)⟩, ⟨39, true, (327477/1000000)⟩, ⟨157, true, (122473/1000000)⟩, ⟨147, true, (70107/500000)⟩, ⟨149, true, (127589/1000000)⟩, ⟨127, true, (131737/1000000)⟩, ⟨17, true, (30059/250000)⟩, ⟨359, true, (7923/40000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 48, [22, 32, 76, 71, 35, 67, 42], ⟨47, true, (101739/500000)⟩⟩, ⟨.polynomial 61, [40, 68, 26, 33, 39, 38, 44], ⟨67, true, (31103/200000)⟩⟩, ⟨.polynomial 49, [23, 34, 78, 16, 11, 69, 44], ⟨57, true, (31513/200000)⟩⟩, ⟨.polynomial 63, [77, 40, 66, 36, 76, 17, 47], ⟨256, true, (33043/200000)⟩⟩, ⟨.polynomial 51, [78, 40, 65, 37, 12, 75, 47], ⟨249, true, (13363/50000)⟩⟩, ⟨.polynomial 64, [1, 41, 29, 38, 13, 42, 48], ⟨269, true, (209407/1000000)⟩⟩, ⟨.polynomial 65, [87, 62, 22, 82, 86, 27, 58], ⟨279, true, (53781/500000)⟩⟩, ⟨.polynomial 52, [27, 63, 78, 83, 39, 29, 60], ⟨379, true, (50603/250000)⟩⟩]
def state41 : List Endpoint := [⟨379, true, (50603/250000)⟩, ⟨279, true, (53781/500000)⟩, ⟨269, true, (209407/1000000)⟩, ⟨249, true, (13363/50000)⟩, ⟨256, true, (33043/200000)⟩, ⟨57, true, (31513/200000)⟩, ⟨67, true, (31103/200000)⟩, ⟨47, true, (101739/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 18, [20, 85, 78], ⟨34, true, (392579/1000000)⟩⟩, ⟨.polynomial 19, [8, 15, 12], ⟨14, true, (57991/125000)⟩⟩, ⟨.polynomial 53, [7, 16, 12], ⟨15, true, (200137/500000)⟩⟩, ⟨.polynomial 54, [17, 9, 68], ⟨16, true, (368751/1000000)⟩⟩, ⟨.polynomial 20, [23, 85, 82], ⟨234, true, (392921/1000000)⟩⟩, ⟨.polynomial 55, [44, 18, 16], ⟨124, true, (537507/1000000)⟩⟩, ⟨.polynomial 21, [44, 19, 16], ⟨125, true, (3071/6250)⟩⟩, ⟨.polynomial 22, [20, 44, 72], ⟨126, true, (86299/200000)⟩⟩]
def state42 : List Endpoint := [⟨126, true, (86299/200000)⟩, ⟨125, true, (3071/6250)⟩, ⟨124, true, (537507/1000000)⟩, ⟨234, true, (392921/1000000)⟩, ⟨16, true, (368751/1000000)⟩, ⟨15, true, (200137/500000)⟩, ⟨14, true, (57991/125000)⟩, ⟨34, true, (392579/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 66, [21, 9, 72], ⟨129, true, (332299/1000000)⟩⟩, ⟨.polynomial 56, [45, 84, 19], ⟨135, true, (529507/1000000)⟩⟩, ⟨.polynomial 23, [85, 18, 75], ⟨136, true, (75989/200000)⟩⟩, ⟨.polynomial 24, [86, 11, 75], ⟨139, true, (97103/250000)⟩⟩, ⟨.polynomial 26, [10, 71], ⟨49, true, (267379/1000000)⟩⟩, ⟨.polynomial 27, [9, 72], ⟨69, true, (8501/40000)⟩⟩, ⟨.polynomial 29, [9], ⟨123, true, (392921/1000000)⟩⟩, ⟨.polynomial 30, [12], ⟨13, true, (200137/500000)⟩⟩]
def state43 : List Endpoint := [⟨13, true, (200137/500000)⟩, ⟨123, true, (392921/1000000)⟩, ⟨69, true, (8501/40000)⟩, ⟨49, true, (267379/1000000)⟩, ⟨139, true, (97103/250000)⟩, ⟨136, true, (75989/200000)⟩, ⟨135, true, (529507/1000000)⟩, ⟨129, true, (332299/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨13, true, (200137/500000)⟩, ⟨123, true, (392921/1000000)⟩, ⟨69, true, (8501/40000)⟩, ⟨49, true, (267379/1000000)⟩, ⟨139, true, (97103/250000)⟩, ⟨136, true, (75989/200000)⟩, ⟨135, true, (529507/1000000)⟩, ⟨129, true, (332299/1000000)⟩, ⟨126, true, (86299/200000)⟩, ⟨125, true, (3071/6250)⟩, ⟨124, true, (537507/1000000)⟩, ⟨234, true, (392921/1000000)⟩, ⟨16, true, (368751/1000000)⟩, ⟨34, true, (392579/1000000)⟩, ⟨379, true, (50603/250000)⟩, ⟨269, true, (209407/1000000)⟩, ⟨249, true, (13363/50000)⟩, ⟨57, true, (31513/200000)⟩, ⟨67, true, (31103/200000)⟩, ⟨367, true, (38789/200000)⟩, ⟨149, true, (127589/1000000)⟩, ⟨17, true, (30059/250000)⟩, ⟨359, true, (7923/40000)⟩, ⟨259, true, (4933/25000)⟩, ⟨59, true, (167939/1000000)⟩, ⟨236, true, (206921/1000000)⟩, ⟨26, true, (121779/1000000)⟩, ⟨569, true, (121419/1000000)⟩, ⟨156, true, (9173/40000)⟩, ⟨56, true, (39567/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 18, 19, 21, 22, 24, 28, 30, 31, 32, 33, 35, 47, 48, 50, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [41, 46, 66, 21, 72, 10, 16], ⟨247, true, (271101/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [42, 47, 67, 22, 72, 10, 24], ⟨257, true, (60449/250000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [43, 48, 68, 23, 28, 10, 17], ⟨267, true, (212547/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [44, 49, 69, 24, 72, 9, 25], ⟨357, true, (158881/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [45, 50, 70, 25, 33, 32, 31], ⟨567, true, (16097/100000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [44, 65, 68, 30, 6, 39], ⟨136, false, (17941/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 4,1, false⟩, [45, 66, 69, 31, 16, 67], ⟨146, true, (173533/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [46, 67, 70, 32, 16, 13, 61], ⟨156, true, (4651/20000)⟩⟩]
def state44 : List Endpoint := [⟨156, true, (4651/20000)⟩, ⟨146, true, (173533/1000000)⟩, ⟨136, false, (17941/31250)⟩, ⟨567, true, (16097/100000)⟩, ⟨357, true, (158881/500000)⟩, ⟨267, true, (212547/1000000)⟩, ⟨257, true, (60449/250000)⟩, ⟨247, true, (271101/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [47, 68, 71, 33, 31, 30, 59], ⟨569, true, (61253/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [48, 69, 72, 34, 16, 13, 29], ⟨169, true, (193187/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [44, 3, 15, 70, 83, 82, 80], ⟨26, true, (122333/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [45, 4, 16, 71, 24, 11], ⟨36, true, (212647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [46, 5, 17, 72, 23, 13], ⟨236, true, (42403/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 60, 32, 70, 13, 25], ⟨17, true, (124573/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 61, 33, 71, 15, 22], ⟨127, true, (66773/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 62, 34, 72, 76, 8], ⟨147, true, (140531/1000000)⟩⟩]
def state45 : List Endpoint := [⟨147, true, (140531/1000000)⟩, ⟨127, true, (66773/500000)⟩, ⟨17, true, (124573/1000000)⟩, ⟨236, true, (42403/200000)⟩, ⟨36, true, (212647/1000000)⟩, ⟨26, true, (122333/1000000)⟩, ⟨169, true, (193187/1000000)⟩, ⟨569, true, (61253/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 63, 35, 73, 74, 36, 65], ⟨479, true, (67407/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 64, 36, 74, 23, 9], ⟨157, true, (24689/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [12, 65, 37, 75, 40, 66, 9], ⟨579, true, (287/2500)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [13, 66, 38, 76, 23, 9], ⟨179, true, (23553/250000)⟩⟩, ⟨.polynomial 32, [8, 87, 80], ⟨34, true, (398647/1000000)⟩⟩, ⟨.polynomial 33, [38, 7, 3], ⟨15, true, (405583/1000000)⟩⟩, ⟨.polynomial 57, [8, 40, 69], ⟨16, true, (11659/31250)⟩⟩, ⟨.polynomial 58, [9, 89, 3], ⟨19, true, (62357/200000)⟩⟩]
def state46 : List Endpoint := [⟨19, true, (62357/200000)⟩, ⟨16, true, (11659/31250)⟩, ⟨15, true, (405583/1000000)⟩, ⟨34, true, (398647/1000000)⟩, ⟨179, true, (23553/250000)⟩, ⟨579, true, (287/2500)⟩, ⟨157, true, (24689/200000)⟩, ⟨479, true, (67407/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 34, [11, 87, 84], ⟨234, true, (79603/200000)⟩⟩, ⟨.polynomial 35, [24, 10, 9], ⟨124, true, (272589/500000)⟩⟩, ⟨.polynomial 36, [24, 11, 8], ⟨125, true, (498787/1000000)⟩⟩, ⟨.polynomial 37, [12, 24, 74], ⟨126, true, (439093/1000000)⟩⟩, ⟨.polynomial 38, [24, 85, 10], ⟨135, true, (534207/1000000)⟩⟩, ⟨.polynomial 67, [86, 43, 9], ⟨139, true, (48703/125000)⟩⟩, ⟨.polynomial 68, [101, 6, 100, 54, 72], ⟨29, true, (49783/500000)⟩⟩, ⟨.polynomial 40, [10, 36, 31, 91, 65], ⟨36, true, (215277/1000000)⟩⟩]
def state47 : List Endpoint := [⟨36, true, (215277/1000000)⟩, ⟨29, true, (49783/500000)⟩, ⟨139, true, (48703/125000)⟩, ⟨135, true, (534207/1000000)⟩, ⟨126, true, (439093/1000000)⟩, ⟨125, true, (498787/1000000)⟩, ⟨124, true, (272589/500000)⟩, ⟨234, true, (79603/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨36, true, (215277/1000000)⟩, ⟨29, true, (49783/500000)⟩, ⟨139, true, (48703/125000)⟩, ⟨135, true, (534207/1000000)⟩, ⟨126, true, (439093/1000000)⟩, ⟨125, true, (498787/1000000)⟩, ⟨124, true, (272589/500000)⟩, ⟨234, true, (79603/200000)⟩, ⟨19, true, (62357/200000)⟩, ⟨16, true, (11659/31250)⟩, ⟨15, true, (405583/1000000)⟩, ⟨34, true, (398647/1000000)⟩, ⟨579, true, (287/2500)⟩, ⟨479, true, (67407/500000)⟩, ⟨26, true, (122333/1000000)⟩, ⟨169, true, (193187/1000000)⟩, ⟨569, true, (61253/500000)⟩, ⟨156, true, (4651/20000)⟩, ⟨136, false, (17941/31250)⟩, ⟨567, true, (16097/100000)⟩, ⟨357, true, (158881/500000)⟩, ⟨267, true, (212547/1000000)⟩, ⟨257, true, (60449/250000)⟩, ⟨247, true, (271101/1000000)⟩, ⟨13, true, (200137/500000)⟩, ⟨123, true, (392921/1000000)⟩, ⟨69, true, (8501/40000)⟩, ⟨49, true, (267379/1000000)⟩, ⟨136, true, (75989/200000)⟩, ⟨57, true, (31513/200000)⟩, ⟨56, true, (39567/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 49, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 41, [7, 28, 25, 60, 35], ⟨236, true, (214223/1000000)⟩⟩, ⟨.polynomial 4, [7, 61, 64, 62, 41], ⟨146, true, (87307/500000)⟩⟩, ⟨.polynomial 42, [69, 50, 12, 53, 33], ⟨59, true, (2689/15625)⟩⟩, ⟨.polynomial 43, [67, 51, 8, 54, 34], ⟨259, true, (200423/1000000)⟩⟩, ⟨.polynomial 44, [66, 52, 7, 55, 35], ⟨359, true, (199893/1000000)⟩⟩, ⟨.polynomial 59, [29, 52, 14, 62, 23], ⟨17, true, (31319/250000)⟩⟩, ⟨.polynomial 45, [31, 53, 10, 63, 24], ⟨127, true, (134777/1000000)⟩⟩, ⟨.polynomial 6, [68, 55, 9, 61, 41], ⟨149, true, (64269/500000)⟩⟩]
def state48 : List Endpoint := [⟨149, true, (64269/500000)⟩, ⟨127, true, (134777/1000000)⟩, ⟨17, true, (31319/250000)⟩, ⟨359, true, (199893/1000000)⟩, ⟨259, true, (200423/1000000)⟩, ⟨59, true, (2689/15625)⟩, ⟨146, true, (87307/500000)⟩, ⟨236, true, (214223/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 7, [69, 55, 65, 6, 26], ⟨147, true, (70353/500000)⟩⟩, ⟨.polynomial 46, [12, 56, 66, 26, 27], ⟨157, true, (62103/500000)⟩⟩, ⟨.polynomial 69, [67, 25, 12, 57, 28], ⟨179, true, (94409/1000000)⟩⟩, ⟨.polynomial 47, [18, 19, 72, 12, 36, 38, 48], ⟨39, true, (340279/1000000)⟩⟩, ⟨.polynomial 14, [40, 78, 59, 0, 69, 38, 54], ⟨367, true, (50037/250000)⟩⟩, ⟨.polynomial 48, [26, 37, 79, 74, 40, 70, 46], ⟨47, true, (207783/1000000)⟩⟩, ⟨.polynomial 61, [44, 71, 33, 38, 43, 42, 48], ⟨67, true, (40701/250000)⟩⟩, ⟨.polynomial 49, [27, 39, 81, 18, 12, 72, 48], ⟨57, true, (161793/1000000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (161793/1000000)⟩, ⟨67, true, (40701/250000)⟩, ⟨47, true, (207783/1000000)⟩, ⟨367, true, (50037/250000)⟩, ⟨39, true, (340279/1000000)⟩, ⟨179, true, (94409/1000000)⟩, ⟨157, true, (62103/500000)⟩, ⟨147, true, (70353/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 63, [80, 44, 69, 41, 79, 19, 51], ⟨256, true, (8401/50000)⟩⟩, ⟨.polynomial 51, [81, 19, 68, 42, 13, 78, 51], ⟨249, true, (54361/200000)⟩⟩, ⟨.polynomial 64, [1, 20, 34, 43, 14, 46, 52], ⟨269, true, (108243/500000)⟩⟩, ⟨.polynomial 70, [91, 17, 43, 82, 88, 79, 57], ⟨46, true, (2941/31250)⟩⟩, ⟨.polynomial 71, [23, 83, 25, 80, 45, 73, 59], ⟨146, true, (176111/1000000)⟩⟩, ⟨.polynomial 65, [91, 10, 26, 87, 90, 33, 64], ⟨279, true, (27361/250000)⟩⟩, ⟨.polynomial 52, [33, 11, 83, 88, 46, 35, 66], ⟨379, true, (207361/1000000)⟩⟩, ⟨.polynomial 18, [23, 3, 83], ⟨34, true, (402389/1000000)⟩⟩]
def state50 : List Endpoint := [⟨34, true, (402389/1000000)⟩, ⟨379, true, (207361/1000000)⟩, ⟨279, true, (27361/250000)⟩, ⟨146, true, (176111/1000000)⟩, ⟨46, true, (2941/31250)⟩, ⟨269, true, (108243/500000)⟩, ⟨249, true, (54361/200000)⟩, ⟨256, true, (8401/50000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 72, [48, 66, 26], ⟨39, true, (356491/1000000)⟩⟩, ⟨.polynomial 19, [11, 19, 16], ⟨14, true, (94753/200000)⟩⟩, ⟨.polynomial 53, [10, 20, 16], ⟨15, true, (16451/40000)⟩⟩, ⟨.polynomial 54, [21, 12, 74], ⟨16, true, (9527/25000)⟩⟩, ⟨.polynomial 20, [27, 91, 88], ⟨234, true, (400223/1000000)⟩⟩, ⟨.polynomial 55, [52, 22, 20], ⟨124, true, (68323/125000)⟩⟩, ⟨.polynomial 21, [52, 23, 20], ⟨125, true, (500779/1000000)⟩⟩, ⟨.polynomial 22, [24, 52, 78], ⟨126, true, (110081/250000)⟩⟩]
def state51 : List Endpoint := [⟨126, true, (110081/250000)⟩, ⟨125, true, (500779/1000000)⟩, ⟨124, true, (68323/125000)⟩, ⟨234, true, (400223/1000000)⟩, ⟨16, true, (9527/25000)⟩, ⟨15, true, (16451/40000)⟩, ⟨14, true, (94753/200000)⟩, ⟨39, true, (356491/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨126, true, (110081/250000)⟩, ⟨125, true, (500779/1000000)⟩, ⟨124, true, (68323/125000)⟩, ⟨234, true, (400223/1000000)⟩, ⟨16, true, (9527/25000)⟩, ⟨15, true, (16451/40000)⟩, ⟨14, true, (94753/200000)⟩, ⟨39, true, (356491/1000000)⟩, ⟨34, true, (402389/1000000)⟩, ⟨379, true, (207361/1000000)⟩, ⟨279, true, (27361/250000)⟩, ⟨146, true, (176111/1000000)⟩, ⟨46, true, (2941/31250)⟩, ⟨269, true, (108243/500000)⟩, ⟨249, true, (54361/200000)⟩, ⟨57, true, (161793/1000000)⟩, ⟨67, true, (40701/250000)⟩, ⟨367, true, (50037/250000)⟩, ⟨179, true, (94409/1000000)⟩, ⟨157, true, (62103/500000)⟩, ⟨149, true, (64269/500000)⟩, ⟨127, true, (134777/1000000)⟩, ⟨17, true, (31319/250000)⟩, ⟨359, true, (199893/1000000)⟩, ⟨259, true, (200423/1000000)⟩, ⟨236, true, (214223/1000000)⟩, ⟨26, true, (122333/1000000)⟩, ⟨569, true, (61253/500000)⟩, ⟨156, true, (4651/20000)⟩, ⟨357, true, (158881/500000)⟩, ⟨56, true, (39567/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 22, 24, 25, 26, 27, 28, 31, 46, 48, 49, 52, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 66, [21, 10, 18], ⟨129, true, (33863/100000)⟩⟩, ⟨.polynomial 56, [30, 57, 20], ⟨135, true, (66871/125000)⟩⟩, ⟨.polynomial 23, [58, 19, 48], ⟨136, true, (96537/250000)⟩⟩, ⟨.polynomial 24, [59, 12, 21], ⟨139, true, (39477/100000)⟩⟩, ⟨.polynomial 26, [10, 45], ⟨49, true, (34131/125000)⟩⟩, ⟨.polynomial 27, [9, 46], ⟨69, true, (21963/100000)⟩⟩, ⟨.polynomial 29, [9], ⟨123, true, (400223/1000000)⟩⟩, ⟨.polynomial 30, [12], ⟨13, true, (16451/40000)⟩⟩]
def state52 : List Endpoint := [⟨13, true, (16451/40000)⟩, ⟨123, true, (400223/1000000)⟩, ⟨69, true, (21963/100000)⟩, ⟨49, true, (34131/125000)⟩, ⟨139, true, (39477/100000)⟩, ⟨136, true, (96537/250000)⟩, ⟨135, true, (66871/125000)⟩, ⟨129, true, (33863/100000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [49, 26, 73, 30, 78, 10, 22], ⟨247, true, (137801/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [50, 27, 74, 31, 78, 10, 33], ⟨257, true, (245141/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [51, 28, 75, 32, 36, 10, 23], ⟨267, true, (108891/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [52, 29, 76, 33, 78, 9, 34], ⟨357, true, (320701/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [53, 30, 77, 34, 42, 40, 39], ⟨567, true, (5079/31250)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [52, 72, 75, 38, 6, 48], ⟨136, false, (573083/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [53, 73, 76, 39, 15, 12, 67], ⟨156, true, (234647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [54, 74, 77, 40, 39, 38, 65], ⟨569, true, (123199/1000000)⟩⟩]
def state53 : List Endpoint := [⟨569, true, (123199/1000000)⟩, ⟨156, true, (234647/1000000)⟩, ⟨136, false, (573083/1000000)⟩, ⟨567, true, (5079/31250)⟩, ⟨357, true, (320701/1000000)⟩, ⟨267, true, (108891/500000)⟩, ⟨257, true, (245141/1000000)⟩, ⟨247, true, (137801/500000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [55, 75, 78, 41, 15, 12, 36], ⟨169, true, (195657/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [52, 28, 14, 76, 88, 87, 85], ⟨26, true, (30703/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [53, 29, 15, 77, 26, 10], ⟨36, true, (110457/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [54, 30, 16, 78, 22, 12], ⟨236, true, (218787/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [6, 66, 37, 76, 12, 24], ⟨17, true, (128583/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [7, 67, 38, 77, 14, 21], ⟨127, true, (34101/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [8, 68, 39, 78, 82, 33], ⟨147, true, (141201/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [9, 69, 40, 79, 80, 43, 71], ⟨479, true, (27119/200000)⟩⟩]
def state54 : List Endpoint := [⟨479, true, (27119/200000)⟩, ⟨147, true, (141201/1000000)⟩, ⟨127, true, (34101/250000)⟩, ⟨17, true, (128583/1000000)⟩, ⟨236, true, (218787/1000000)⟩, ⟨36, true, (110457/500000)⟩, ⟨26, true, (30703/250000)⟩, ⟨169, true, (195657/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [10, 70, 41, 80, 22, 9], ⟨157, true, (124893/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [11, 71, 42, 81, 48, 72, 9], ⟨579, true, (115247/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [12, 72, 43, 82, 22, 9], ⟨179, true, (47907/500000)⟩⟩, ⟨.polynomial 32, [8, 39, 86], ⟨34, true, (204013/500000)⟩⟩, ⟨.polynomial 33, [43, 7, 3], ⟨15, true, (415269/1000000)⟩⟩, ⟨.polynomial 57, [8, 45, 75], ⟨16, true, (384387/1000000)⟩⟩, ⟨.polynomial 34, [10, 92, 89], ⟨234, true, (404787/1000000)⟩⟩, ⟨.polynomial 36, [21, 9, 6], ⟨125, true, (253219/500000)⟩⟩]
def state55 : List Endpoint := [⟨125, true, (253219/500000)⟩, ⟨234, true, (404787/1000000)⟩, ⟨16, true, (384387/1000000)⟩, ⟨15, true, (415269/1000000)⟩, ⟨34, true, (204013/500000)⟩, ⟨179, true, (47907/500000)⟩, ⟨579, true, (115247/1000000)⟩, ⟨157, true, (124893/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨125, true, (253219/500000)⟩, ⟨234, true, (404787/1000000)⟩, ⟨16, true, (384387/1000000)⟩, ⟨15, true, (415269/1000000)⟩, ⟨34, true, (204013/500000)⟩, ⟨179, true, (47907/500000)⟩, ⟨579, true, (115247/1000000)⟩, ⟨157, true, (124893/1000000)⟩, ⟨479, true, (27119/200000)⟩, ⟨147, true, (141201/1000000)⟩, ⟨127, true, (34101/250000)⟩, ⟨26, true, (30703/250000)⟩, ⟨169, true, (195657/1000000)⟩, ⟨569, true, (123199/1000000)⟩, ⟨156, true, (234647/1000000)⟩, ⟨136, false, (573083/1000000)⟩, ⟨567, true, (5079/31250)⟩, ⟨357, true, (320701/1000000)⟩, ⟨267, true, (108891/500000)⟩, ⟨257, true, (245141/1000000)⟩, ⟨247, true, (137801/500000)⟩, ⟨13, true, (16451/40000)⟩, ⟨123, true, (400223/1000000)⟩, ⟨69, true, (21963/100000)⟩, ⟨49, true, (34131/125000)⟩, ⟨136, true, (96537/250000)⟩, ⟨39, true, (356491/1000000)⟩, ⟨379, true, (207361/1000000)⟩, ⟨146, true, (176111/1000000)⟩, ⟨57, true, (161793/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 39, 41, 43, 47, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 37, [10, 18, 46], ⟨126, true, (223593/500000)⟩⟩, ⟨.polynomial 38, [18, 57, 8], ⟨135, true, (269297/500000)⟩⟩, ⟨.polynomial 67, [58, 29, 7], ⟨139, true, (15847/40000)⟩⟩, ⟨.polynomial 40, [7, 28, 24, 62, 38], ⟨36, true, (223397/1000000)⟩⟩, ⟨.polynomial 41, [5, 29, 26, 63, 39], ⟨236, true, (110399/500000)⟩⟩, ⟨.polynomial 42, [71, 52, 8, 55, 36], ⟨59, true, (547/3125)⟩⟩, ⟨.polynomial 43, [69, 53, 6, 56, 37], ⟨259, true, (50687/250000)⟩⟩, ⟨.polynomial 44, [68, 54, 5, 57, 38], ⟨359, true, (100613/500000)⟩⟩]
def state56 : List Endpoint := [⟨359, true, (100613/500000)⟩, ⟨259, true, (50687/250000)⟩, ⟨59, true, (547/3125)⟩, ⟨236, true, (110399/500000)⟩, ⟨36, true, (223397/1000000)⟩, ⟨139, true, (15847/40000)⟩, ⟨135, true, (269297/500000)⟩, ⟨126, true, (223593/500000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 59, [29, 54, 10, 64, 23], ⟨17, true, (807/6250)⟩⟩, ⟨.polynomial 45, [31, 55, 8, 65, 24], ⟨127, true, (137517/1000000)⟩⟩, ⟨.polynomial 6, [70, 57, 7, 63, 44], ⟨149, true, (129461/1000000)⟩⟩, ⟨.polynomial 46, [9, 57, 67, 25, 26], ⟨157, true, (125481/1000000)⟩⟩, ⟨.polynomial 69, [68, 24, 9, 58, 27], ⟨179, true, (48021/500000)⟩⟩, ⟨.polynomial 14, [38, 78, 59, 39, 69, 36, 54], ⟨367, true, (103241/500000)⟩⟩, ⟨.polynomial 48, [22, 35, 79, 74, 38, 70, 47], ⟨47, true, (105581/500000)⟩⟩, ⟨.polynomial 61, [45, 71, 31, 36, 44, 40, 49], ⟨67, true, (168533/1000000)⟩⟩]
def state57 : List Endpoint := [⟨67, true, (168533/1000000)⟩, ⟨47, true, (105581/500000)⟩, ⟨367, true, (103241/500000)⟩, ⟨179, true, (48021/500000)⟩, ⟨157, true, (125481/1000000)⟩, ⟨149, true, (129461/1000000)⟩, ⟨127, true, (137517/1000000)⟩, ⟨17, true, (807/6250)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 49, [22, 37, 81, 14, 10, 72, 49], ⟨57, true, (82439/500000)⟩⟩, ⟨.polynomial 63, [80, 42, 69, 39, 79, 15, 52], ⟨256, true, (170397/1000000)⟩⟩, ⟨.polynomial 51, [81, 15, 68, 40, 11, 78, 52], ⟨249, true, (137811/500000)⟩⟩, ⟨.polynomial 64, [1, 16, 32, 41, 12, 44, 53], ⟨269, true, (55649/250000)⟩⟩, ⟨.polynomial 70, [91, 48, 41, 82, 88, 79, 57], ⟨46, true, (47937/500000)⟩⟩, ⟨.polynomial 71, [19, 83, 21, 80, 43, 73, 59], ⟨146, true, (357/2000)⟩⟩, ⟨.polynomial 65, [91, 9, 22, 87, 90, 28, 64], ⟨279, true, (110983/1000000)⟩⟩, ⟨.polynomial 52, [27, 10, 83, 88, 44, 31, 66], ⟨379, true, (105909/500000)⟩⟩]
def state58 : List Endpoint := [⟨379, true, (105909/500000)⟩, ⟨279, true, (110983/1000000)⟩, ⟨146, true, (357/2000)⟩, ⟨46, true, (47937/500000)⟩, ⟨269, true, (55649/250000)⟩, ⟨249, true, (137811/500000)⟩, ⟨256, true, (170397/1000000)⟩, ⟨57, true, (82439/500000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 18, [20, 3, 83], ⟨34, true, (412271/1000000)⟩⟩, ⟨.polynomial 72, [46, 66, 22], ⟨39, true, (374043/1000000)⟩⟩, ⟨.polynomial 19, [11, 17, 35], ⟨14, true, (481483/1000000)⟩⟩, ⟨.polynomial 53, [10, 18, 15], ⟨15, true, (419479/1000000)⟩⟩, ⟨.polynomial 54, [19, 12, 74], ⟨16, true, (390653/1000000)⟩⟩, ⟨.polynomial 20, [24, 91, 88], ⟨234, true, (203399/500000)⟩⟩, ⟨.polynomial 55, [50, 20, 39], ⟨124, true, (6929/12500)⟩⟩, ⟨.polynomial 21, [50, 21, 19], ⟨125, true, (508139/1000000)⟩⟩]
def state59 : List Endpoint := [⟨125, true, (508139/1000000)⟩, ⟨124, true, (6929/12500)⟩, ⟨234, true, (203399/500000)⟩, ⟨16, true, (390653/1000000)⟩, ⟨15, true, (419479/1000000)⟩, ⟨14, true, (481483/1000000)⟩, ⟨39, true, (374043/1000000)⟩, ⟨34, true, (412271/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨125, true, (508139/1000000)⟩, ⟨124, true, (6929/12500)⟩, ⟨234, true, (203399/500000)⟩, ⟨16, true, (390653/1000000)⟩, ⟨15, true, (419479/1000000)⟩, ⟨14, true, (481483/1000000)⟩, ⟨39, true, (374043/1000000)⟩, ⟨34, true, (412271/1000000)⟩, ⟨379, true, (105909/500000)⟩, ⟨279, true, (110983/1000000)⟩, ⟨146, true, (357/2000)⟩, ⟨46, true, (47937/500000)⟩, ⟨269, true, (55649/250000)⟩, ⟨249, true, (137811/500000)⟩, ⟨57, true, (82439/500000)⟩, ⟨67, true, (168533/1000000)⟩, ⟨367, true, (103241/500000)⟩, ⟨179, true, (48021/500000)⟩, ⟨157, true, (125481/1000000)⟩, ⟨149, true, (129461/1000000)⟩, ⟨127, true, (137517/1000000)⟩, ⟨17, true, (807/6250)⟩, ⟨359, true, (100613/500000)⟩, ⟨259, true, (50687/250000)⟩, ⟨236, true, (110399/500000)⟩, ⟨26, true, (30703/250000)⟩, ⟨569, true, (123199/1000000)⟩, ⟨156, true, (234647/1000000)⟩, ⟨357, true, (320701/1000000)⟩, ⟨267, true, (108891/500000)⟩, ⟨56, true, (39567/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (279/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 43, 45, 46, 49, 50, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 22, [20, 29, 46], ⟨126, true, (448299/1000000)⟩⟩, ⟨.polynomial 66, [21, 10, 18], ⟨129, true, (172271/500000)⟩⟩, ⟨.polynomial 56, [30, 58, 20], ⟨135, true, (269591/500000)⟩⟩, ⟨.polynomial 23, [59, 19, 49], ⟨136, true, (196241/500000)⟩⟩, ⟨.polynomial 24, [60, 12, 21], ⟨139, true, (20043/50000)⟩⟩, ⟨.polynomial 26, [10, 46], ⟨49, true, (34687/125000)⟩⟩, ⟨.polynomial 27, [9, 47], ⟨69, true, (56287/250000)⟩⟩, ⟨.polynomial 29, [9], ⟨123, true, (203399/500000)⟩⟩]
def state60 : List Endpoint := [⟨123, true, (203399/500000)⟩, ⟨69, true, (56287/250000)⟩, ⟨49, true, (34687/125000)⟩, ⟨139, true, (20043/50000)⟩, ⟨136, true, (196241/500000)⟩, ⟨135, true, (269591/500000)⟩, ⟨129, true, (172271/500000)⟩, ⟨126, true, (448299/1000000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 30, [12], ⟨13, true, (419479/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [50, 26, 73, 30, 78, 10, 22], ⟨247, true, (55877/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [51, 27, 74, 31, 78, 10, 33], ⟨257, true, (49553/200000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [52, 28, 75, 32, 36, 10, 23], ⟨267, true, (111191/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [53, 29, 76, 33, 78, 9, 34], ⟨357, true, (323203/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [54, 30, 77, 34, 43, 40, 39], ⟨567, true, (40913/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [53, 73, 76, 38, 6, 49], ⟨136, false, (143039/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [54, 74, 77, 39, 15, 12, 68], ⟨156, true, (118139/500000)⟩⟩]
def state61 : List Endpoint := [⟨156, true, (118139/500000)⟩, ⟨136, false, (143039/250000)⟩, ⟨567, true, (40913/250000)⟩, ⟨357, true, (323203/1000000)⟩, ⟨267, true, (111191/500000)⟩, ⟨257, true, (49553/200000)⟩, ⟨247, true, (55877/200000)⟩, ⟨13, true, (419479/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [55, 75, 78, 40, 39, 38, 66], ⟨569, true, (24743/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [56, 76, 79, 41, 15, 12, 36], ⟨169, true, (198011/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [53, 28, 14, 77, 88, 87, 85], ⟨26, true, (123301/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [54, 29, 15, 78, 26, 10], ⟨36, true, (229117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [55, 30, 16, 79, 22, 12], ⟨236, true, (225321/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [56, 31, 17, 80, 56], ⟨146, false, (391013/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [7, 68, 38, 78, 13, 25], ⟨17, true, (131681/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [8, 69, 39, 79, 15, 22], ⟨127, true, (13899/100000)⟩⟩]
def state62 : List Endpoint := [⟨127, true, (13899/100000)⟩, ⟨17, true, (131681/1000000)⟩, ⟨146, false, (391013/1000000)⟩, ⟨236, true, (225321/1000000)⟩, ⟨36, true, (229117/1000000)⟩, ⟨26, true, (123301/1000000)⟩, ⟨169, true, (198011/1000000)⟩, ⟨569, true, (24743/200000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [9, 70, 40, 80, 84, 34], ⟨147, true, (70909/500000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [10, 71, 41, 81, 82, 44, 73], ⟨479, true, (136391/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [11, 72, 42, 82, 23, 10], ⟨157, true, (25209/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [12, 73, 43, 83, 49, 74, 10], ⟨579, true, (115583/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [13, 74, 44, 84, 23, 10], ⟨179, true, (48671/500000)⟩⟩, ⟨.polynomial 32, [9, 40, 88], ⟨34, true, (417991/1000000)⟩⟩, ⟨.polynomial 33, [44, 7, 3], ⟨15, true, (105651/250000)⟩⟩, ⟨.polynomial 57, [8, 46, 77], ⟨16, true, (196607/500000)⟩⟩]
def state63 : List Endpoint := [⟨16, true, (196607/500000)⟩, ⟨15, true, (105651/250000)⟩, ⟨34, true, (417991/1000000)⟩, ⟨179, true, (48671/500000)⟩, ⟨579, true, (115583/1000000)⟩, ⟨157, true, (25209/200000)⟩, ⟨479, true, (136391/1000000)⟩, ⟨147, true, (70909/500000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨16, true, (196607/500000)⟩, ⟨15, true, (105651/250000)⟩, ⟨34, true, (417991/1000000)⟩, ⟨179, true, (48671/500000)⟩, ⟨579, true, (115583/1000000)⟩, ⟨157, true, (25209/200000)⟩, ⟨479, true, (136391/1000000)⟩, ⟨147, true, (70909/500000)⟩, ⟨127, true, (13899/100000)⟩, ⟨146, false, (391013/1000000)⟩, ⟨236, true, (225321/1000000)⟩, ⟨26, true, (123301/1000000)⟩, ⟨169, true, (198011/1000000)⟩, ⟨569, true, (24743/200000)⟩, ⟨156, true, (118139/500000)⟩, ⟨136, false, (143039/250000)⟩, ⟨567, true, (40913/250000)⟩, ⟨357, true, (323203/1000000)⟩, ⟨267, true, (111191/500000)⟩, ⟨257, true, (49553/200000)⟩, ⟨247, true, (55877/200000)⟩, ⟨13, true, (419479/1000000)⟩, ⟨123, true, (203399/500000)⟩, ⟨69, true, (56287/250000)⟩, ⟨49, true, (34687/125000)⟩, ⟨136, true, (196241/500000)⟩, ⟨39, true, (374043/1000000)⟩, ⟨379, true, (105909/500000)⟩, ⟨146, true, (357/2000)⟩, ⟨57, true, (82439/500000)⟩, ⟨56, true, (39567/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 38, 40, 42, 46, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.polynomial 58, [41, 62, 3], ⟨17, false, (48613/200000)⟩⟩, ⟨.polynomial 34, [11, 61, 58], ⟨234, true, (411321/1000000)⟩⟩, ⟨.polynomial 35, [22, 10, 9], ⟨124, true, (560193/1000000)⟩⟩, ⟨.polynomial 36, [22, 11, 8], ⟨125, true, (641/1250)⟩⟩, ⟨.polynomial 37, [12, 22, 50], ⟨126, true, (113593/250000)⟩⟩, ⟨.polynomial 38, [22, 60, 10], ⟨135, true, (67781/125000)⟩⟩, ⟨.polynomial 67, [61, 33, 9], ⟨139, true, (5027/12500)⟩⟩, ⟨.polynomial 40, [9, 32, 28, 64, 42], ⟨36, true, (231679/1000000)⟩⟩]
def state64 : List Endpoint := [⟨36, true, (231679/1000000)⟩, ⟨139, true, (5027/12500)⟩, ⟨135, true, (67781/125000)⟩, ⟨126, true, (113593/250000)⟩, ⟨125, true, (641/1250)⟩, ⟨124, true, (560193/1000000)⟩, ⟨234, true, (411321/1000000)⟩, ⟨17, false, (48613/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 41, [6, 33, 30, 65, 43], ⟨236, true, (227347/1000000)⟩⟩, ⟨.polynomial 73, [6, 60, 69, 61, 18], ⟨245, true, (162613/1000000)⟩⟩, ⟨.polynomial 42, [73, 57, 11, 59, 41], ⟨59, true, (177269/1000000)⟩⟩, ⟨.polynomial 43, [1, 58, 7, 60, 42], ⟨259, true, (25659/125000)⟩⟩, ⟨.polynomial 44, [71, 59, 6, 61, 43], ⟨359, true, (6323/31250)⟩⟩, ⟨.polynomial 59, [34, 59, 13, 68, 28], ⟨17, true, (132097/1000000)⟩⟩, ⟨.polynomial 45, [36, 60, 9, 69, 29], ⟨127, true, (139977/1000000)⟩⟩, ⟨.polynomial 6, [73, 62, 8, 67, 49], ⟨149, true, (2036/15625)⟩⟩]
def state65 : List Endpoint := [⟨149, true, (2036/15625)⟩, ⟨127, true, (139977/1000000)⟩, ⟨17, true, (132097/1000000)⟩, ⟨359, true, (6323/31250)⟩, ⟨259, true, (25659/125000)⟩, ⟨59, true, (177269/1000000)⟩, ⟨245, true, (162613/1000000)⟩, ⟨236, true, (227347/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 46, [10, 62, 71, 30, 31], ⟨157, true, (7909/62500)⟩⟩, ⟨.polynomial 69, [72, 29, 10, 63, 32], ⟨179, true, (97553/1000000)⟩⟩, ⟨.polynomial 14, [43, 80, 64, 44, 73, 41, 59], ⟨367, true, (26599/125000)⟩⟩, ⟨.polynomial 48, [25, 40, 81, 77, 43, 74, 52], ⟨47, true, (106929/500000)⟩⟩, ⟨.polynomial 61, [50, 75, 36, 41, 49, 45, 54], ⟨67, true, (173143/1000000)⟩⟩, ⟨.polynomial 49, [25, 42, 83, 15, 10, 76, 54], ⟨57, true, (33449/200000)⟩⟩, ⟨.polynomial 63, [12, 47, 73, 44, 82, 16, 57], ⟨256, true, (173513/1000000)⟩⟩, ⟨.polynomial 51, [13, 16, 72, 45, 11, 81, 57], ⟨249, true, (280307/1000000)⟩⟩]
def state66 : List Endpoint := [⟨249, true, (280307/1000000)⟩, ⟨256, true, (173513/1000000)⟩, ⟨57, true, (33449/200000)⟩, ⟨67, true, (173143/1000000)⟩, ⟨47, true, (106929/500000)⟩, ⟨367, true, (26599/125000)⟩, ⟨179, true, (97553/1000000)⟩, ⟨157, true, (7909/62500)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 64, [1, 17, 37, 46, 12, 49, 58], ⟨269, true, (228949/1000000)⟩⟩, ⟨.polynomial 70, [93, 53, 46, 85, 90, 82, 62], ⟨46, true, (48683/500000)⟩⟩, ⟨.polynomial 71, [20, 86, 22, 83, 48, 77, 64], ⟨146, true, (180549/1000000)⟩⟩, ⟨.polynomial 74, [74, 84, 20, 78, 14, 0, 61], ⟨469, true, (94217/1000000)⟩⟩, ⟨.polynomial 65, [94, 10, 24, 90, 93, 32, 70], ⟨279, true, (56147/500000)⟩⟩, ⟨.polynomial 52, [31, 11, 87, 91, 50, 35, 72], ⟨379, true, (26981/125000)⟩⟩, ⟨.polynomial 18, [22, 4, 87], ⟨34, true, (84409/200000)⟩⟩, ⟨.polynomial 75, [52, 30, 86], ⟨37, true, (134707/500000)⟩⟩]
def state67 : List Endpoint := [⟨37, true, (134707/500000)⟩, ⟨34, true, (84409/200000)⟩, ⟨379, true, (26981/125000)⟩, ⟨279, true, (56147/500000)⟩, ⟨469, true, (94217/1000000)⟩, ⟨146, true, (180549/1000000)⟩, ⟨46, true, (48683/500000)⟩, ⟨269, true, (228949/1000000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 72, [53, 73, 25], ⟨39, true, (48529/125000)⟩⟩, ⟨.polynomial 19, [13, 19, 40], ⟨14, true, (487773/1000000)⟩⟩, ⟨.polynomial 53, [12, 20, 17], ⟨15, true, (212943/500000)⟩⟩, ⟨.polynomial 54, [21, 14, 81], ⟨16, true, (2489/6250)⟩⟩, ⟨.polynomial 20, [27, 96, 93], ⟨234, true, (413347/1000000)⟩⟩, ⟨.polynomial 55, [57, 22, 44], ⟨124, true, (28059/50000)⟩⟩, ⟨.polynomial 21, [57, 23, 21], ⟨125, true, (257143/500000)⟩⟩, ⟨.polynomial 22, [24, 57, 85], ⟨126, true, (455359/1000000)⟩⟩]
def state68 : List Endpoint := [⟨126, true, (455359/1000000)⟩, ⟨125, true, (257143/500000)⟩, ⟨124, true, (28059/50000)⟩, ⟨234, true, (413347/1000000)⟩, ⟨16, true, (2489/6250)⟩, ⟨15, true, (212943/500000)⟩, ⟨14, true, (487773/1000000)⟩, ⟨39, true, (48529/125000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def kept69 : List Endpoint := [⟨126, true, (455359/1000000)⟩, ⟨125, true, (257143/500000)⟩, ⟨124, true, (28059/50000)⟩, ⟨234, true, (413347/1000000)⟩, ⟨16, true, (2489/6250)⟩, ⟨15, true, (212943/500000)⟩, ⟨14, true, (487773/1000000)⟩, ⟨39, true, (48529/125000)⟩, ⟨37, true, (134707/500000)⟩, ⟨34, true, (84409/200000)⟩, ⟨379, true, (26981/125000)⟩, ⟨279, true, (56147/500000)⟩, ⟨469, true, (94217/1000000)⟩, ⟨146, true, (180549/1000000)⟩, ⟨46, true, (48683/500000)⟩, ⟨269, true, (228949/1000000)⟩, ⟨249, true, (280307/1000000)⟩, ⟨57, true, (33449/200000)⟩, ⟨67, true, (173143/1000000)⟩, ⟨367, true, (26599/125000)⟩, ⟨179, true, (97553/1000000)⟩, ⟨157, true, (7909/62500)⟩, ⟨149, true, (2036/15625)⟩, ⟨127, true, (139977/1000000)⟩, ⟨17, true, (132097/1000000)⟩, ⟨359, true, (6323/31250)⟩, ⟨259, true, (25659/125000)⟩, ⟨236, true, (227347/1000000)⟩, ⟨26, true, (123301/1000000)⟩, ⟨569, true, (24743/200000)⟩, ⟨156, true, (118139/500000)⟩, ⟨357, true, (323203/1000000)⟩, ⟨56, true, (39567/200000)⟩, ⟨145, false, (153/500)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨24, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked69 : references state68 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 31, 51, 53, 54, 57, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept69 := by decide +kernel

def steps69 : List Step := [⟨.polynomial 66, [23, 11, 20], ⟨129, true, (5466/15625)⟩⟩, ⟨.polynomial 76, [60, 56, 13], ⟨349, true, (280217/1000000)⟩⟩, ⟨.polynomial 56, [33, 59, 23], ⟨135, true, (542747/1000000)⟩⟩, ⟨.polynomial 23, [60, 22, 51], ⟨136, true, (49849/125000)⟩⟩, ⟨.polynomial 24, [61, 14, 24], ⟨139, true, (406401/1000000)⟩⟩, ⟨.polynomial 26, [11, 48], ⟨49, true, (140561/500000)⟩⟩, ⟨.polynomial 27, [10, 49], ⟨69, true, (2869/12500)⟩⟩, ⟨.polynomial 29, [10], ⟨123, true, (413347/1000000)⟩⟩]
def state69 : List Endpoint := [⟨123, true, (413347/1000000)⟩, ⟨69, true, (2869/12500)⟩, ⟨49, true, (140561/500000)⟩, ⟨139, true, (406401/1000000)⟩, ⟨136, true, (49849/125000)⟩, ⟨135, true, (542747/1000000)⟩, ⟨349, true, (280217/1000000)⟩, ⟨129, true, (5466/15625)⟩] ++ kept69
theorem checked69 : replayWithCorners facts clauses kept69 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.polynomial 30, [13], ⟨13, true, (212943/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,4, false⟩, [52, 29, 73, 33, 78, 11, 25], ⟨247, true, (11323/40000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [53, 30, 74, 34, 78, 11, 36], ⟨257, true, (250143/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,6, false⟩, [54, 31, 75, 35, 39, 11, 26], ⟨267, true, (113377/500000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 3,5, false⟩, [55, 32, 76, 36, 78, 9, 37], ⟨357, true, (40671/125000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 5,6, true⟩, [56, 33, 77, 37, 45, 43, 42], ⟨567, true, (164551/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 8,9, true⟩, [57, 34, 78, 38, 56, 48], ⟨789, false, (142333/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [56, 74, 77, 42, 7, 52], ⟨136, false, (571233/1000000)⟩⟩]
def state70 : List Endpoint := [⟨136, false, (571233/1000000)⟩, ⟨789, false, (142333/250000)⟩, ⟨567, true, (164551/1000000)⟩, ⟨357, true, (40671/125000)⟩, ⟨267, true, (113377/500000)⟩, ⟨257, true, (250143/1000000)⟩, ⟨247, true, (11323/40000)⟩, ⟨13, true, (212943/500000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(2,3,4), 6, 5,1, false⟩, [57, 75, 78, 43, 17, 13, 70], ⟨156, true, (237647/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [58, 76, 79, 44, 43, 42, 68], ⟨569, true, (124227/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 1,9, true⟩, [59, 77, 80, 45, 17, 13, 40], ⟨169, true, (100071/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [57, 40, 42, 8, 81, 72, 32], ⟨467, true, (119091/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [57, 33, 16, 79, 29, 11], ⟨36, true, (59303/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [58, 34, 17, 80, 24, 13], ⟨236, true, (57981/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 3,4, true⟩, [59, 35, 18, 81, 59], ⟨346, false, (148577/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [60, 36, 19, 82, 60], ⟨146, false, (384703/1000000)⟩⟩]
def state71 : List Endpoint := [⟨146, false, (384703/1000000)⟩, ⟨346, false, (148577/500000)⟩, ⟨236, true, (57981/250000)⟩, ⟨36, true, (59303/250000)⟩, ⟨467, true, (119091/1000000)⟩, ⟨169, true, (100071/500000)⟩, ⟨569, true, (124227/1000000)⟩, ⟨156, true, (237647/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [8, 72, 43, 81, 15, 28], ⟨17, true, (33543/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [9, 73, 44, 82, 17, 25], ⟨127, true, (14143/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 3,4, true⟩, [10, 74, 45, 83, 63, 3], ⟨347, false, (159869/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,1, false⟩, [11, 75, 46, 84, 87, 40], ⟨147, true, (142381/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,9, false⟩, [12, 76, 47, 85, 26, 50, 40], ⟨479, true, (137941/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,1, false⟩, [13, 77, 48, 86, 26, 12], ⟨157, true, (31763/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [14, 78, 49, 87, 55, 79, 12], ⟨579, true, (28971/250000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 1,9, true⟩, [15, 79, 50, 88, 26, 12], ⟨179, true, (24687/250000)⟩⟩]
def state72 : List Endpoint := [⟨179, true, (24687/250000)⟩, ⟨579, true, (28971/250000)⟩, ⟨157, true, (31763/250000)⟩, ⟨479, true, (137941/1000000)⟩, ⟨147, true, (142381/1000000)⟩, ⟨347, false, (159869/250000)⟩, ⟨127, true, (14143/100000)⟩, ⟨17, true, (33543/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def kept73 : List Endpoint := [⟨179, true, (24687/250000)⟩, ⟨579, true, (28971/250000)⟩, ⟨157, true, (31763/250000)⟩, ⟨479, true, (137941/1000000)⟩, ⟨147, true, (142381/1000000)⟩, ⟨347, false, (159869/250000)⟩, ⟨127, true, (14143/100000)⟩, ⟨17, true, (33543/250000)⟩, ⟨146, false, (384703/1000000)⟩, ⟨236, true, (57981/250000)⟩, ⟨36, true, (59303/250000)⟩, ⟨467, true, (119091/1000000)⟩, ⟨169, true, (100071/500000)⟩, ⟨156, true, (237647/1000000)⟩, ⟨136, false, (571233/1000000)⟩, ⟨789, false, (142333/250000)⟩, ⟨567, true, (164551/1000000)⟩, ⟨357, true, (40671/125000)⟩, ⟨267, true, (113377/500000)⟩, ⟨257, true, (250143/1000000)⟩, ⟨247, true, (11323/40000)⟩, ⟨13, true, (212943/500000)⟩, ⟨123, true, (413347/1000000)⟩, ⟨69, true, (2869/12500)⟩, ⟨49, true, (140561/500000)⟩, ⟨136, true, (49849/125000)⟩, ⟨39, true, (48529/125000)⟩, ⟨37, true, (134707/500000)⟩, ⟨379, true, (26981/125000)⟩, ⟨146, true, (180549/1000000)⟩, ⟨46, true, (48683/500000)⟩, ⟨57, true, (33449/200000)⟩, ⟨67, true, (173143/1000000)⟩, ⟨367, true, (26599/125000)⟩, ⟨56, true, (39567/200000)⟩, ⟨145, false, (153/500)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked73 : references state72 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 39, 40, 42, 45, 46, 49, 50, 51, 64, 65, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 99, 100, 102] = some kept73 := by decide +kernel

def steps73 : List Step := [⟨.polynomial 32, [10, 30, 59], ⟨34, true, (213789/500000)⟩⟩, ⟨.polynomial 33, [32, 8, 3], ⟨15, true, (428469/1000000)⟩⟩, ⟨.polynomial 57, [9, 34, 50], ⟨16, true, (80063/200000)⟩⟩, ⟨.polynomial 34, [12, 65, 62], ⟨234, true, (104481/250000)⟩⟩, ⟨.polynomial 35, [24, 10, 8], ⟨124, true, (283443/500000)⟩⟩, ⟨.polynomial 36, [24, 11, 7], ⟨125, true, (4149/8000)⟩⟩, ⟨.polynomial 37, [12, 24, 54], ⟨126, true, (7206/15625)⟩⟩, ⟨.polynomial 77, [66, 40, 18], ⟨347, true, (424883/1000000)⟩⟩]
def state73 : List Endpoint := [⟨347, true, (424883/1000000)⟩, ⟨126, true, (7206/15625)⟩, ⟨125, true, (4149/8000)⟩, ⟨124, true, (283443/500000)⟩, ⟨234, true, (104481/250000)⟩, ⟨16, true, (80063/200000)⟩, ⟨15, true, (428469/1000000)⟩, ⟨34, true, (213789/500000)⟩] ++ kept73
theorem checked73 : replayWithCorners facts clauses kept73 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 38, [25, 65, 10], ⟨135, true, (27271/50000)⟩⟩, ⟨.polynomial 67, [66, 37, 9], ⟨139, true, (101899/250000)⟩⟩, ⟨.polynomial 78, [21, 60, 57], ⟨478, true, (305091/1000000)⟩⟩, ⟨.polynomial 41, [7, 36, 33, 70, 49], ⟨236, true, (234007/1000000)⟩⟩, ⟨.polynomial 79, [8, 69, 34, 4, 50], ⟨237, true, (122357/500000)⟩⟩, ⟨.polynomial 73, [8, 66, 75, 67, 21], ⟨245, true, (83449/500000)⟩⟩, ⟨.polynomial 42, [79, 63, 12, 65, 49], ⟨59, true, (44763/250000)⟩⟩, ⟨.polynomial 43, [1, 64, 9, 66, 50], ⟨259, true, (41669/200000)⟩⟩]
def state74 : List Endpoint := [⟨259, true, (41669/200000)⟩, ⟨59, true, (44763/250000)⟩, ⟨245, true, (83449/500000)⟩, ⟨237, true, (122357/500000)⟩, ⟨236, true, (234007/1000000)⟩, ⟨478, true, (305091/1000000)⟩, ⟨139, true, (101899/250000)⟩, ⟨135, true, (27271/50000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def steps75 : List Step := [⟨.polynomial 44, [77, 65, 7, 67, 51], ⟨359, true, (203301/1000000)⟩⟩, ⟨.polynomial 59, [38, 65, 14, 74, 31], ⟨17, true, (13451/100000)⟩⟩, ⟨.polynomial 45, [40, 66, 11, 75, 32], ⟨127, true, (71189/500000)⟩⟩, ⟨.polynomial 6, [79, 68, 9, 73, 56], ⟨149, true, (13107/100000)⟩⟩, ⟨.polynomial 46, [11, 68, 77, 33, 34], ⟨157, true, (127487/1000000)⟩⟩, ⟨.polynomial 69, [78, 33, 11, 69, 35], ⟨179, true, (98943/1000000)⟩⟩, ⟨.polynomial 14, [47, 86, 70, 48, 79, 45, 65], ⟨367, true, (218129/1000000)⟩⟩, ⟨.polynomial 48, [26, 44, 87, 83, 47, 80, 59], ⟨47, true, (21657/100000)⟩⟩]
def state75 : List Endpoint := [⟨47, true, (21657/100000)⟩, ⟨367, true, (218129/1000000)⟩, ⟨179, true, (98943/1000000)⟩, ⟨157, true, (127487/1000000)⟩, ⟨149, true, (13107/100000)⟩, ⟨127, true, (71189/500000)⟩, ⟨17, true, (13451/100000)⟩, ⟨359, true, (203301/1000000)⟩] ++ state74
theorem checked75 : replayWithCorners facts clauses state74 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.polynomial 61, [58, 81, 40, 45, 55, 49, 61], ⟨67, true, (2213/12500)⟩⟩, ⟨.polynomial 49, [26, 46, 89, 16, 10, 82, 61], ⟨57, true, (42293/250000)⟩⟩, ⟨.polynomial 70, [94, 55, 47, 88, 92, 85, 66], ⟨46, true, (49279/500000)⟩⟩, ⟨.polynomial 71, [18, 89, 21, 86, 49, 80, 68], ⟨146, true, (182469/1000000)⟩⟩, ⟨.polynomial 80, [27, 75, 4, 84, 55, 78, 33], ⟨68, true, (6643/50000)⟩⟩, ⟨.polynomial 81, [25, 76, 49, 85, 16, 79, 34], ⟨268, true, (2149/15625)⟩⟩, ⟨.polynomial 52, [29, 8, 90, 94, 51, 33, 75], ⟨379, true, (219917/1000000)⟩⟩, ⟨.polynomial 19, [7, 13, 35], ⟨14, true, (493461/1000000)⟩⟩]
def state76 : List Endpoint := [⟨14, true, (493461/1000000)⟩, ⟨379, true, (219917/1000000)⟩, ⟨268, true, (2149/15625)⟩, ⟨68, true, (6643/50000)⟩, ⟨146, true, (182469/1000000)⟩, ⟨46, true, (49279/500000)⟩, ⟨57, true, (42293/250000)⟩, ⟨67, true, (2213/12500)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def kept77 : List Endpoint := [⟨14, true, (493461/1000000)⟩, ⟨379, true, (219917/1000000)⟩, ⟨268, true, (2149/15625)⟩, ⟨68, true, (6643/50000)⟩, ⟨146, true, (182469/1000000)⟩, ⟨46, true, (49279/500000)⟩, ⟨57, true, (42293/250000)⟩, ⟨67, true, (2213/12500)⟩, ⟨367, true, (218129/1000000)⟩, ⟨179, true, (98943/1000000)⟩, ⟨157, true, (127487/1000000)⟩, ⟨149, true, (13107/100000)⟩, ⟨127, true, (71189/500000)⟩, ⟨17, true, (13451/100000)⟩, ⟨359, true, (203301/1000000)⟩, ⟨259, true, (41669/200000)⟩, ⟨245, true, (83449/500000)⟩, ⟨236, true, (234007/1000000)⟩, ⟨478, true, (305091/1000000)⟩, ⟨147, true, (142381/1000000)⟩, ⟨467, true, (119091/1000000)⟩, ⟨789, false, (142333/250000)⟩, ⟨267, true, (113377/500000)⟩, ⟨257, true, (250143/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨19, false, (5983173/13805000)⟩, ⟨15, false, (41580/63001)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (556731883/3465055000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked77 : references state76 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 36, 43, 47, 50, 51, 67, 70, 71, 73, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 87, 89, 90, 91, 92, 94, 95, 96, 98, 99, 100] = some kept77 := by decide +kernel

def steps77 : List Step := [⟨.polynomial 82, [5, 3, 34], ⟨48, true, (162209/500000)⟩⟩, ⟨.polynomial 53, [7, 14, 11], ⟨15, true, (431169/1000000)⟩⟩, ⟨.polynomial 54, [15, 9, 34], ⟨16, true, (8091/20000)⟩⟩, ⟨.polynomial 83, [16, 48, 12], ⟨19, true, (326453/1000000)⟩⟩, ⟨.polynomial 20, [21, 47, 45], ⟨234, true, (420007/1000000)⟩⟩, ⟨.polynomial 84, [48, 7, 39], ⟨248, true, (20221/62500)⟩⟩, ⟨.polynomial 21, [29, 18, 16], ⟨125, true, (65001/125000)⟩⟩, ⟨.polynomial 22, [19, 29, 39], ⟨126, true, (115533/250000)⟩⟩]
def state77 : List Endpoint := [⟨126, true, (115533/250000)⟩, ⟨125, true, (65001/125000)⟩, ⟨248, true, (20221/62500)⟩, ⟨234, true, (420007/1000000)⟩, ⟨19, true, (326453/1000000)⟩, ⟨16, true, (8091/20000)⟩, ⟨15, true, (431169/1000000)⟩, ⟨48, true, (162209/500000)⟩] ++ kept77
theorem checked77 : replayWithCorners facts clauses kept77 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.polynomial 85, [49, 16, 28], ⟨347, true, (21511/50000)⟩⟩, ⟨.polynomial 23, [48, 17, 41], ⟨136, true, (404129/1000000)⟩⟩, ⟨.polynomial 24, [49, 11, 19], ⟨139, true, (20593/50000)⟩⟩, ⟨.polynomial 26, [11, 40], ⟨49, true, (711/2500)⟩⟩, ⟨.polynomial 86, [30, 33], ⟨489, true, (67649/500000)⟩⟩, ⟨.polynomial 29, [8], ⟨123, true, (420007/1000000)⟩⟩, ⟨.polynomial 30, [12], ⟨13, true, (431169/1000000)⟩⟩, ⟨.barycentric ⟨(0,9,1), 7, 2,5, false⟩, [44, 24, 60, 28, 62, 8, 30], ⟨257, true, (63143/250000)⟩⟩]
def state78 : List Endpoint := [⟨257, true, (63143/250000)⟩, ⟨13, true, (431169/1000000)⟩, ⟨123, true, (420007/1000000)⟩, ⟨489, true, (67649/500000)⟩, ⟨49, true, (711/2500)⟩, ⟨139, true, (20593/50000)⟩, ⟨136, true, (404129/1000000)⟩, ⟨347, true, (21511/50000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.barycentric ⟨(0,9,1), 7, 5,1, true⟩, [45, 25, 61, 29, 46, 49], ⟨157, false, (71169/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 3,1, false⟩, [45, 58, 60, 34, 3, 42], ⟨136, false, (114059/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,9, false⟩, [46, 59, 61, 35, 33, 32, 53], ⟨569, true, (31199/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 7, 4,6, true⟩, [45, 29, 31, 3, 62, 56, 23], ⟨467, true, (119923/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,3, false⟩, [45, 24, 10, 61, 15, 6], ⟨236, true, (238219/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [46, 40, 60, 12, 16, 7], ⟨237, true, (250721/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 0,1, true⟩, [4, 54, 30, 61, 7, 19], ⟨17, true, (136283/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [5, 55, 31, 62, 37, 56, 4], ⟨579, true, (29043/250000)⟩⟩]
def state79 : List Endpoint := [⟨579, true, (29043/250000)⟩, ⟨17, true, (136283/1000000)⟩, ⟨237, true, (250721/1000000)⟩, ⟨236, true, (238219/1000000)⟩, ⟨467, true, (119923/1000000)⟩, ⟨569, true, (31199/250000)⟩, ⟨136, false, (114059/200000)⟩, ⟨157, false, (71169/250000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-431169/1000000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-162209/500000),[])]
def factor2 : Polynomial := [(1,[5]), (-1,[0]), ((-493461/1000000),[])]
def factor3 : Polynomial := [(1,[4, 5]), (-1,[0, 4]), ((-431169/1000000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-326453/1000000),[])]
def factor5 : Polynomial := [(1,[2, 3]), (-1,[1, 3]), ((-420007/1000000),[])]
def factor6 : Polynomial := [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3]), ((-20221/62500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-41669/200000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor10 : Polynomial := [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5]), ((-20593/50000),[])]
def factor11 : Polynomial := [(-1,[4, 5]), (1,[3, 4]), (1,[5]), ((-347/500),[])]
def factor12 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-13107/100000),[])]
def factor13 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-238219/1000000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12]), ((-31199/250000),[])]
def factor16 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-8091/20000),[])]
def factor17 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-250721/1000000),[])]
def factor18 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-305091/1000000),[])]
def factor19 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-29043/250000),[])]
def factor20 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-136283/1000000),[])]
def factor21 : Polynomial := [(1,[9]), (-1,[2, 9]), (-1,[3, 8]), (1,[2, 3]), ((-21511/50000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8]), ((71169/250000),[])]
def factor23 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-119923/1000000),[])]
def factor24 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-182469/1000000),[])]
def factor26 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-42293/250000),[])]
def factor27 : Polynomial := [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor28 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-115533/250000),[])]
def factor30 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[5]),(-1,[3])]
def factor32 : Polynomial := [(1,[2]),(-1,[4])]
def factor33 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor34 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor35 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor37 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation38
def rel : Relation := Relation.quad (2,3,8,4) [6] false
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2, 11]), (-1,[11]), (1,[3, 10]), (-1,[1, 3]), ((-449/1000),[])]
namespace CoordinateRelation39
def rel : Relation := Relation.quad (3,8,4,9) [6] false
end CoordinateRelation39
def factor39 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (1,[13]), (-1,[2, 13]), (-1,[3, 12]), ((-449/1000),[])]
namespace CoordinateRelation40
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation40
def factor40 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation41
def terms : SignedPoly := earSupportTerms (3,8,4,9,0) true (145419481/100000000)
end CoordinateRelation41
def factor41 : Polynomial := [((2908323117/3465055000),[2, 11]), ((42610837607291/69301100000000),[0, 2]), ((-42610837607291/69301100000000),[0, 10]), ((145419481/100000000),[10, 13]), ((-145419481/100000000),[2, 13]), ((-145419481/100000000),[11, 12])]
namespace CoordinateRelation42
def terms : SignedPoly := earSupportTerms (3,8,4,5,2) true (103693489/100000000)
end CoordinateRelation42
def factor42 : Polynomial := [((189/251),[2, 11]), ((7127065739/25100000000),[1, 11]), ((-103693489/100000000),[4, 11]), ((103693489/100000000),[10]), ((-103693489/100000000),[2])]
def factor43 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor45 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor46 : Polynomial := [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), ((907/1000),[]), (1,[3, 12])]
def factor47 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-93/1000),[])]
def factor48 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-404129/1000000),[])]
def factor49 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (431169/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((431169/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (162209/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((162209/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (493461/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((493461/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨15, true, (431169/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,1) true hs (by decide) (by decide +kernel)
    change (((431169/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (326453/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((326453/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨234, true, (420007/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,4) true hs (by decide) (by decide +kernel)
    change (((420007/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,4)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨248, true, (20221/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,8) false hs (by decide) (by decide +kernel)
    change (((20221/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (41669/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((41669/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨139, true, (20593/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,9) false hs (by decide) (by decide +kernel)
    change (((20593/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨145, false, (153/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,1)) ≤ (((153/500):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (13107/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((13107/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (238219/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((238219/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨569, true, (31199/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,9) false hs (by decide) (by decide +kernel)
    change (((31199/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (8091/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((8091/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (250721/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((250721/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (305091/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((305091/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (29043/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((29043/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (136283/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((136283/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, true, (21511/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change (((21511/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, false, (71169/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (5,1,7)) ≤ (((71169/250000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (119923/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((119923/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (182469/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((182469/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (42293/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((42293/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (115533/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((115533/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have hr := quad_cost_clause p.domain hs (3,8,4,9) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation40.terms (by simpa [CoordinateRelation40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 3 8 4 9 0 true (3049/10000) (1839/5000) (1333/2500) (145419481/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,9) true (1839/5000) (67649/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨489, true, (67649/500000)⟩) (by decide +kernel)))
      (square_floor hs (4,9,0) true (1333/2500) (711/2500) (by decide) (by decide +kernel) (by norm_num) (hb (⟨49, true, (711/2500)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation41.terms) hs (by decide +kernel) hr
    have hU := hb (⟨39, false, (2908323117/3465055000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,9)) ≤ (((2908323117/3465055000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor41
    norm_num [CoordinateRelation41.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 5 2 true (3049/10000) (3049/10000) (817/2000) (103693489/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,5) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨458, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,2) true (817/2000) (83449/500000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨245, true, (83449/500000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    have hU := hb (⟨235, false, (189/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,3,5)) ≤ (((189/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,8)) :=
      Bracket.read_sound (b := (2,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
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
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨459, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,5,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,5,9)) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (404129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((404129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((16313/125000),(33873/200000)), ((149517/1000000),(302329/1000000)), ((157073/200000),(85041/100000)), ((67801/100000),(743787/1000000)), ((849613/1000000),(430237/500000)), ((178411/250000),(72291/100000)), ((682893/1000000),(424141/500000)), ((456661/1000000),(114063/200000)), ((230049/1000000),(32987/125000)), ((592263/1000000),(65387/100000)), ((473131/500000),1), ((130809/1000000),(79803/250000)), ((524843/1000000),(66963/125000)), ((199277/200000),1)]

def box0 : Box := [((31/251),(191517/500000)), ((31/251),(31657/55000)), ((57261/100000),(220/251)), ((447923/1000000),(220/251)), ((57261/100000),(220/251)), ((308483/500000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(552077/1000000)), ((31/251),(31657/55000)), ((23343/44000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(38457/100000)⟩, ⟨0,2,true,(57261/100000)⟩, ⟨0,5,true,(61543/100000)⟩, ⟨1,3,true,(447923/1000000)⟩, ⟨1,11,false,(552077/1000000)⟩, ⟨2,0,false,(191517/500000)⟩, ⟨2,5,true,(308483/500000)⟩, ⟨3,4,true,(57261/100000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(77331/250000)), ((31/251),(79461/200000)), ((120539/200000),(220/251)), ((557787/1000000),(220/251)), ((57261/100000),(220/251)), ((172669/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((616137/1000000),1), ((31/251),(507369/1000000)), ((433543/1000000),(31657/55000)), ((23343/44000),1)]
def cutGroup1 : List Cut := [⟨4,0,false,(77331/250000)⟩, ⟨4,5,true,(172669/250000)⟩, ⟨4,12,true,(433543/1000000)⟩, ⟨5,1,false,(79461/200000)⟩, ⟨5,2,true,(120539/200000)⟩, ⟨5,3,true,(557787/1000000)⟩, ⟨6,10,true,(616137/1000000)⟩, ⟨6,11,false,(507369/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(77331/250000)), ((31/251),(79461/200000)), ((120539/200000),(220/251)), ((118437/200000),(220/251)), ((367099/500000),(220/251)), ((172669/250000),(158009/200000)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((764783/1000000),1), ((31/251),(507369/1000000)), ((433543/1000000),(31657/55000)), ((11954/15625),1)]
def cutGroup2 : List Cut := [⟨7,4,true,(20059/31250)⟩, ⟨8,10,true,(764783/1000000)⟩, ⟨9,3,true,(573697/1000000)⟩, ⟨10,13,true,(707013/1000000)⟩, ⟨11,3,true,(118437/200000)⟩, ⟨12,13,true,(11954/15625)⟩, ⟨13,4,true,(367099/500000)⟩, ⟨13,5,false,(158009/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(77331/250000)), ((31/251),(79461/200000)), ((120539/200000),(220/251)), ((118437/200000),(220/251)), ((367099/500000),(220/251)), ((172669/250000),(158009/200000)), ((606941/1000000),(220/251)), ((79091/250000),(718263/1000000)), ((204463/1000000),(594827/1000000)), ((41621/125000),(184433/250000)), ((764783/1000000),1), ((31/251),(507369/1000000)), ((433543/1000000),(31657/55000)), ((474891/500000),1)]
def cutGroup3 : List Cut := [⟨13,13,true,(474891/500000)⟩, ⟨14,7,true,(79091/250000)⟩, ⟨15,7,false,(718263/1000000)⟩, ⟨16,6,true,(606941/1000000)⟩, ⟨17,9,true,(41621/125000)⟩, ⟨18,8,false,(594827/1000000)⟩, ⟨19,9,false,(184433/250000)⟩, ⟨20,8,true,(204463/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(25583/100000)), ((31/251),(79461/200000)), ((120539/200000),(220/251)), ((118437/200000),(220/251)), ((367099/500000),(220/251)), ((172669/250000),(158009/200000)), ((606941/1000000),(220/251)), ((79091/250000),(683349/1000000)), ((204463/1000000),(173701/500000)), ((260489/500000),(663917/1000000)), ((764783/1000000),1), ((31/251),(507369/1000000)), ((433543/1000000),(31657/55000)), ((474891/500000),1)]
def cutGroup4 : List Cut := [⟨21,8,false,(244803/500000)⟩, ⟨22,9,true,(9727/25000)⟩, ⟨23,7,false,(704207/1000000)⟩, ⟨24,9,false,(663917/1000000)⟩, ⟨25,7,false,(683349/1000000)⟩, ⟨26,8,false,(173701/500000)⟩, ⟨26,9,true,(260489/500000)⟩, ⟨27,0,false,(25583/100000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(25583/100000)), ((31/251),(79461/200000)), ((367099/500000),(220/251)), ((118437/200000),(158009/200000)), ((367099/500000),(220/251)), ((172669/250000),(158009/200000)), ((154843/250000),(220/251)), ((79091/250000),(161721/250000)), ((204463/1000000),(32987/125000)), ((289299/500000),(663917/1000000)), ((764783/1000000),1), ((31/251),(507369/1000000)), ((48471/100000),(31657/55000)), ((474891/500000),1)]
def cutGroup5 : List Cut := [⟨27,8,false,(32987/125000)⟩, ⟨27,9,true,(289299/500000)⟩, ⟨27,12,true,(48471/100000)⟩, ⟨28,7,false,(161721/250000)⟩, ⟨29,6,true,(607323/1000000)⟩, ⟨30,6,true,(154843/250000)⟩, ⟨31,3,false,(158009/200000)⟩, ⟨32,2,true,(367099/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(25583/100000)), ((147853/1000000),(79461/200000)), ((367099/500000),(430237/500000)), ((118437/200000),(150501/200000)), ((157073/200000),(430237/500000)), ((172669/250000),(150501/200000)), ((154843/250000),(220/251)), ((79091/250000),(161721/250000)), ((204463/1000000),(32987/125000)), ((289299/500000),(663917/1000000)), ((764783/1000000),1), ((31/251),(440161/1000000)), ((48471/100000),(559819/1000000)), ((474891/500000),1)]
def cutGroup6 : List Cut := [⟨33,2,false,(430237/500000)⟩, ⟨33,11,false,(440161/1000000)⟩, ⟨34,4,false,(430237/500000)⟩, ⟨35,3,false,(150501/200000)⟩, ⟨36,4,true,(157073/200000)⟩, ⟨36,5,false,(150501/200000)⟩, ⟨36,12,false,(559819/1000000)⟩, ⟨37,1,true,(147853/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((16313/125000),(25583/100000)), ((149517/1000000),(380427/1000000)), ((157073/200000),(430237/500000)), ((118437/200000),(150501/200000)), ((157073/200000),(430237/500000)), ((172669/250000),(150501/200000)), ((154843/250000),(220/251)), ((79091/250000),(161721/250000)), ((204463/1000000),(32987/125000)), ((289299/500000),(663917/1000000)), ((39953/50000),1), ((31/251),(440161/1000000)), ((48471/100000),(559819/1000000)), ((474891/500000),1)]
def cutGroup7 : List Cut := [⟨38,1,false,(380427/1000000)⟩, ⟨38,10,true,(383713/500000)⟩, ⟨39,10,true,(385893/500000)⟩, ⟨40,2,true,(157073/200000)⟩, ⟨41,10,true,(394729/500000)⟩, ⟨42,10,true,(39953/50000)⟩, ⟨43,0,true,(16313/125000)⟩, ⟨44,1,true,(149517/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((16313/125000),(33873/200000)), ((149517/1000000),(302329/1000000)), ((157073/200000),(430237/500000)), ((118437/200000),(150501/200000)), ((157073/200000),(430237/500000)), ((178411/250000),(150501/200000)), ((154843/250000),(220/251)), ((79091/250000),(161721/250000)), ((204463/1000000),(32987/125000)), ((289299/500000),(663917/1000000)), ((39953/50000),1), ((130809/1000000),(372091/1000000)), ((524843/1000000),(559819/1000000)), ((474891/500000),1)]
def cutGroup8 : List Cut := [⟨0,0,false,(125711/500000)⟩, ⟨1,11,false,(428087/1000000)⟩, ⟨4,0,false,(33873/200000)⟩, ⟨4,5,true,(178411/250000)⟩, ⟨4,12,true,(524843/1000000)⟩, ⟨45,11,true,(130809/1000000)⟩, ⟨5,1,false,(302329/1000000)⟩, ⟨6,11,false,(372091/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((16313/125000),(33873/200000)), ((149517/1000000),(302329/1000000)), ((157073/200000),(85041/100000)), ((67801/100000),(743787/1000000)), ((849613/1000000),(430237/500000)), ((178411/250000),(72291/100000)), ((154843/250000),(220/251)), ((79091/250000),(161721/250000)), ((204463/1000000),(32987/125000)), ((289299/500000),(663917/1000000)), ((473131/500000),1), ((130809/1000000),(79803/250000)), ((524843/1000000),(66963/125000)), ((474891/500000),1)]
def cutGroup9 : List Cut := [⟨8,2,false,(85041/100000)⟩, ⟨8,10,true,(473131/500000)⟩, ⟨8,11,false,(79803/250000)⟩, ⟨9,3,true,(67801/100000)⟩, ⟨46,3,false,(743787/1000000)⟩, ⟨13,4,true,(849613/1000000)⟩, ⟨13,5,false,(72291/100000)⟩, ⟨13,12,false,(66963/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((16313/125000),(33873/200000)), ((149517/1000000),(302329/1000000)), ((157073/200000),(85041/100000)), ((67801/100000),(743787/1000000)), ((849613/1000000),(430237/500000)), ((178411/250000),(72291/100000)), ((682893/1000000),(424141/500000)), ((456661/1000000),(25127/40000)), ((230049/1000000),(32987/125000)), ((289299/500000),(65387/100000)), ((473131/500000),1), ((130809/1000000),(79803/250000)), ((524843/1000000),(66963/125000)), ((199277/200000),1)]
def cutGroup10 : List Cut := [⟨13,13,true,(199277/200000)⟩, ⟨14,7,true,(339879/1000000)⟩, ⟨47,6,false,(424141/500000)⟩, ⟨15,7,false,(25127/40000)⟩, ⟨16,6,true,(682893/1000000)⟩, ⟨48,7,true,(456661/1000000)⟩, ⟨19,9,false,(65387/100000)⟩, ⟨20,8,true,(230049/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨49,9,true,(592263/1000000)⟩, ⟨23,7,false,(114063/200000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) : False := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hs hb
  exact factor24.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor24 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds false (Bracket.eval W (0,7,9)))
    (hBEP : OrientHolds false (Bracket.eval W (2,4,6))) : False := by
  have hs := signs_hold p hc hAFP hAFQ hAEP hAQS hBEP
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
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hkept32 := retain_endpoints hstate31 retainChecked32
  have hstate32 := replayWithCorners_sound hs hx hr hkept32 checked32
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
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hkept52 := retain_endpoints hstate51 retainChecked52
  have hstate52 := replayWithCorners_sound hs hx hr hkept52 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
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
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hkept73 := retain_endpoints hstate72 retainChecked73
  have hstate73 := replayWithCorners_sound hs hx hr hkept73 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hstate75 := replayWithCorners_sound hs hx hr hstate74 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hkept77 := retain_endpoints hstate76 retainChecked77
  have hstate77 := replayWithCorners_sound hs hx hr hkept77 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_false p hs hstate79

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmpmmm
