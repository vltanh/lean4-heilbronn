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

/-! The scalar contradiction of the RE/SH route rpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rpmpmp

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

def facts : List SFact := [Bracket.fact (6,3,9) false, Bracket.fact (6,2,9) false, Bracket.fact (8,9,6) false, Bracket.fact (8,9,7) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,2) false, Bracket.fact (7,4,0) false, Bracket.fact (7,2,8) true, Bracket.fact (6,2,8) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,8) true, Bracket.fact (7,0,3) true, Bracket.fact (1,6,4) true, Bracket.fact (6,0,8) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,5) false, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,8) true) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (1,6,4) true) :: (Bracket.fact (6,0,8) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,5) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 4, .central true, .hull 3, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨3, .hull 5, .central false, .hull 4, false, true⟩, ⟨4, .central false, .hull 3, .hull 4, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 5, .central true, .hull 4, false, true⟩, ⟨5, .hull 6, .central true, .hull 3, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩]) ht0 (by rfl)
  let tb15 := (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,2) false) :: (Bracket.fact (7,4,0) false) :: (Bracket.fact (7,2,8) true) :: (Bracket.fact (6,2,8) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: tb8
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central false, .hull 4, false, true⟩, ⟨3, .hull 6, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 4, .hull 5, false, false⟩, ⟨1, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩]) ht8 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 6) (V 3) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 4 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 3 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hnear hfar
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 9 8 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (8,4,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (4,9,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (8,9,7) true
    change 0 < sarea (W 8) (W 9) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb16 := (Bracket.fact (8,9,7) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 3) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 3) (j := 6) (k := 7) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.2.2.2.2.2.2
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,8,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (8,9,6) false
    exact h
  let tb17 := (Bracket.fact (8,9,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (6,3,9) false) :: (Bracket.fact (6,2,9) false) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyTrace_sound (steps := [(⟨6,0,2,8,9⟩, Bracket.fact (6,2,9) false), (⟨6,0,3,8,9⟩, Bracket.fact (6,3,9) false)]) ht17 (by decide +kernel)
  exact ht19

def seeds : List Endpoint := [⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨138, false, (69/100)⟩, ⟨349, false, (2908323117/3465055000)⟩, ⟨348, false, (5983173/13805000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨189, true, (279/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (279/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨34, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cost_seed p.domain hs (7,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,8,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (4,1,8) 6
def clause : Clause := [[(1,[148]), (-1,[146]), (-1,[168]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨4,3,1,6,8⟩
def clause : Clause := [[(1,[134, 468]), (-1,[346, 148]), (-1,[348, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨1,0,2,3,4⟩
def clause : Clause := [[(-1,[12, 134]), (1,[13, 124]), (-1,[14, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨1,0,3,4,8⟩
def clause : Clause := [[(-1,[13, 148]), (-1,[14, 138]), (1,[18, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,3,4,8⟩
def clause : Clause := [[(-1,[123, 148]), (-1,[124, 138]), (1,[128, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨1,4,6,7,8⟩
def clause : Clause := [[(1,[146, 178]), (-1,[147, 168]), (-1,[148, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨6,4,1,7,8⟩
def clause : Clause := [[(-1,[146, 678]), (1,[467, 168]), (-1,[468, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨8,2,3,4,1⟩
def clause : Clause := [[(-1,[238, 148]), (1,[248, 138]), (-1,[128, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨8,4,1,6,7⟩
def clause : Clause := [[(-1,[148, 678]), (-1,[468, 178]), (1,[478, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 4 1 6 8
def clause : Clause := [[(-1,[146, 38]), (-1,[168, 34]), (-1,[468, 13]), (1,[148, 36])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 4 1 6 8 9
def clause : Clause := [[(1,[168, 349]), (-1,[689, 134]), (-1,[189, 346]), (-1,[169, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 1 8 0 4 5 7
def clause : Clause := [[(-1,[45, 178]), (-1,[457, 18]), (-1,[57, 148]), (1,[47, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 7 8 3 4 1 6
def clause : Clause := [[(-1,[134, 678]), (-1,[146, 378]), (1,[136, 478]), (-1,[346, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (3,4,1,8)
def clause : Clause := [[(1,[134]), (-1,[138]), (1,[348]), (-1,[148])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (-1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
def clause : Clause := [(terms.index facts).getD []]
end C21

namespace C22
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.fan (0,5,9) 7
def clause : Clause := [[(1,[59]), (-1,[57]), (-1,[579]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨3,0,2,4,1⟩
def clause : Clause := [[(-1,[23, 134]), (1,[34, 123]), (-1,[13, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨4,0,3,1,8⟩
def clause : Clause := [[(-1,[34, 148]), (-1,[14, 348]), (1,[48, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 3 2 4 1 8
def clause : Clause := [[(-1,[124, 38]), (-1,[148, 23]), (1,[128, 34]), (-1,[248, 13])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 4 1 8
def clause : Clause := [[(-1,[14, 678]), (1,[148, 67]), (-1,[18, 467]), (-1,[48, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 8 0 3 4 1
def clause : Clause := [[(-1,[34, 168]), (1,[134, 68]), (-1,[14, 368]), (-1,[13, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C32

namespace C33
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨1,0,4,7,8⟩
def clause : Clause := [[(-1,[14, 178]), (1,[17, 148]), (-1,[18, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(-1,[146, 689]), (-1,[468, 169]), (1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(1,[15]), (-1,[17]), (-1,[57]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (-1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.supportPent (4,8,3,2,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (1,9,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def rel : Relation := Relation.fan (4,8,9) 6
def clause : Clause := [[(1,[489]), (-1,[468]), (-1,[689]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨4,1,6,8,9⟩
def clause : Clause := [[(-1,[146, 489]), (1,[148, 469]), (-1,[149, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 9 4 5 1 8
def clause : Clause := [[(-1,[145, 789]), (1,[158, 479]), (-1,[148, 579]), (-1,[458, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (1,7,8,9)
def clause : Clause := [[(-1,[178]), (1,[189]), (-1,[179]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(-1,[138, 689]), (-1,[368, 189]), (1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (1,[357, 14]), (-1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (5,1,6) 7
def clause : Clause := [[(1,[156]), (-1,[157]), (-1,[167]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 0 7 3 4 1 8
def clause : Clause := [[(1,[134, 78]), (-1,[148, 37]), (-1,[138, 47]), (-1,[348, 17])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 7 3 4 1 8
def clause : Clause := [[(-1,[134, 678]), (1,[148, 367]), (-1,[138, 467]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(-1,[78]), (1,[89]), (-1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    signed_clause hs C21.terms (by simpa [C21.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    signed_clause hs C32.terms (by simpa [C32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,4,6) false (by decide +kernel) (by decide +kernel),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [1, 30, 26], ⟨146, false, (566989/1000000)⟩⟩, ⟨.polynomial 0, [2, 34, 31], ⟨168, false, (380989/1000000)⟩⟩, ⟨.polynomial 1, [3, 34, 26], ⟨478, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [49, 44, 48, 46, 6], ⟨234, true, (106073/1000000)⟩⟩, ⟨.polynomial 2, [50, 45, 49, 47, 14], ⟨138, true, (110897/1000000)⟩⟩, ⟨.polynomial 3, [47, 36, 46, 38, 11], ⟨468, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [66, 49, 61, 52, 14], ⟨13, true, (103239/1000000)⟩⟩, ⟨.polynomial 5, [0, 38, 62, 2, 13], ⟨18, true, (117043/1000000)⟩⟩]
def state0 : List Endpoint := [⟨18, true, (117043/1000000)⟩, ⟨13, true, (103239/1000000)⟩, ⟨468, true, (103239/1000000)⟩, ⟨138, true, (110897/1000000)⟩, ⟨234, true, (106073/1000000)⟩, ⟨478, false, (566989/1000000)⟩, ⟨168, false, (380989/1000000)⟩, ⟨146, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 6, [54, 39, 52, 3, 14], ⟨128, true, (25467/200000)⟩⟩, ⟨.polynomial 7, [41, 35, 40, 36, 8], ⟨178, true, (129087/1000000)⟩⟩, ⟨.polynomial 8, [43, 31, 4, 37, 8], ⟨467, true, (18661/200000)⟩⟩, ⟨.polynomial 9, [56, 42, 2, 52, 18], ⟨138, true, (23147/200000)⟩⟩, ⟨.polynomial 10, [43, 33, 6, 2, 9], ⟨168, true, (137337/1000000)⟩⟩, ⟨.polynomial 11, [46, 70, 0, 72, 7, 6, 14], ⟨36, true, (199/2000)⟩⟩, ⟨.polynomial 12, [33, 57, 36, 56, 39, 55, 18], ⟨168, true, (5549/40000)⟩⟩, ⟨.polynomial 13, [71, 5, 51, 7, 67, 46, 15], ⟨47, true, (7161/62500)⟩⟩]
def state1 : List Endpoint := [⟨47, true, (7161/62500)⟩, ⟨168, true, (5549/40000)⟩, ⟨36, true, (199/2000)⟩, ⟨168, true, (137337/1000000)⟩, ⟨138, true, (23147/200000)⟩, ⟨467, true, (18661/200000)⟩, ⟨178, true, (129087/1000000)⟩, ⟨128, true, (25467/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [59, 37, 49, 55, 58, 6, 13], ⟨136, true, (180769/1000000)⟩⟩, ⟨.polynomial 15, [3, 71, 59], ⟨34, true, (571/2000)⟩⟩, ⟨.polynomial 16, [2, 68, 50], ⟨14, true, (9393/31250)⟩⟩, ⟨.polynomial 17, [25, 24, 50], ⟨138, false, (615901/1000000)⟩⟩, ⟨.polynomial 18, [52, 9, 47], ⟨146, true, (55861/200000)⟩⟩, ⟨.polynomial 19, [22, 15, 6], ⟨146, false, (20441/40000)⟩⟩, ⟨.polynomial 20, [11, 16, 43], ⟨478, true, (36193/125000)⟩⟩, ⟨.polynomial 21, [76], ⟨13, true, (279/1000)⟩⟩]
def state2 : List Endpoint := [⟨13, true, (279/1000)⟩, ⟨478, true, (36193/125000)⟩, ⟨146, false, (20441/40000)⟩, ⟨146, true, (55861/200000)⟩, ⟨138, false, (615901/1000000)⟩, ⟨14, true, (9393/31250)⟩, ⟨34, true, (571/2000)⟩, ⟨136, true, (180769/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 0,9, false⟩, [41, 66, 78, 10, 39, 37], ⟨69, false, (74633/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [39, 57, 75, 9, 76, 59, 53], ⟨579, true, (28993/250000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [38, 55, 76, 78, 80, 63, 5], ⟨467, true, (29813/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [2, 47, 74, 75, 83, 64, 61], ⟨457, true, (12679/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,8, true⟩, [34, 7, 11, 70, 69, 59], ⟨468, true, (12909/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [7, 56, 2, 61, 72, 12], ⟨137, true, (39799/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [8, 57, 3, 62, 61, 15], ⟨178, true, (30309/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,3, false⟩, [32, 16, 2, 10, 13, 7, 88], ⟨36, true, (76987/500000)⟩⟩]
def state3 : List Endpoint := [⟨36, true, (76987/500000)⟩, ⟨178, true, (30309/200000)⟩, ⟨137, true, (39799/250000)⟩, ⟨468, true, (12909/125000)⟩, ⟨457, true, (12679/125000)⟩, ⟨467, true, (29813/250000)⟩, ⟨579, true, (28993/250000)⟩, ⟨69, false, (74633/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨36, true, (76987/500000)⟩, ⟨178, true, (30309/200000)⟩, ⟨137, true, (39799/250000)⟩, ⟨468, true, (12909/125000)⟩, ⟨457, true, (12679/125000)⟩, ⟨467, true, (29813/250000)⟩, ⟨579, true, (28993/250000)⟩, ⟨13, true, (279/1000)⟩, ⟨478, true, (36193/125000)⟩, ⟨146, true, (55861/200000)⟩, ⟨138, false, (615901/1000000)⟩, ⟨14, true, (9393/31250)⟩, ⟨168, true, (5549/40000)⟩, ⟨138, true, (23147/200000)⟩, ⟨234, true, (106073/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 17, 20, 28, 32, 33, 34, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 57, 59, 60, 61, 63, 64, 66, 67, 69, 70, 72, 73, 74, 75, 76, 77, 79, 81, 82, 84, 86, 88, 89, 90, 92, 93] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [16, 12, 3, 9, 24, 51, 22], ⟨69, false, (368341/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [17, 2, 9, 40, 17], ⟨478, false, (127111/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 34, 5, 7, 49, 4, 15], ⟨136, true, (230333/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [1, 35, 6, 8, 41, 4], ⟨168, true, (157721/1000000)⟩⟩, ⟨.polynomial 22, [4, 58, 50], ⟨34, true, (169987/500000)⟩⟩, ⟨.polynomial 23, [58, 55, 11], ⟨59, true, (75493/250000)⟩⟩, ⟨.polynomial 24, [45, 11, 41], ⟨146, true, (76313/250000)⟩⟩, ⟨.polynomial 0, [23, 10, 3], ⟨146, false, (122999/250000)⟩⟩]
def state4 : List Endpoint := [⟨146, false, (122999/250000)⟩, ⟨146, true, (76313/250000)⟩, ⟨59, true, (75493/250000)⟩, ⟨34, true, (169987/500000)⟩, ⟨168, true, (157721/1000000)⟩, ⟨136, true, (230333/1000000)⟩, ⟨478, false, (127111/250000)⟩, ⟨69, false, (368341/500000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [67, 55, 15, 22, 36], ⟨123, true, (28039/250000)⟩⟩, ⟨.polynomial 2, [0, 54, 58, 56, 19], ⟨234, true, (1902/15625)⟩⟩, ⟨.polynomial 26, [5, 48, 21, 55, 28], ⟨48, true, (7527/25000)⟩⟩, ⟨.polynomial 27, [1, 49, 59, 56, 29], ⟨248, true, (28283/200000)⟩⟩, ⟨.polynomial 3, [58, 50, 57, 5, 30], ⟨468, true, (4241/40000)⟩⟩, ⟨.polynomial 5, [20, 51, 24, 26, 31], ⟨18, true, (130299/500000)⟩⟩, ⟨.polynomial 6, [5, 52, 62, 27, 32], ⟨128, true, (28969/200000)⟩⟩, ⟨.polynomial 7, [54, 11, 53, 50, 7], ⟨178, true, (160997/1000000)⟩⟩]
def state5 : List Endpoint := [⟨178, true, (160997/1000000)⟩, ⟨128, true, (28969/200000)⟩, ⟨18, true, (130299/500000)⟩, ⟨468, true, (4241/40000)⟩, ⟨248, true, (28283/200000)⟩, ⟨48, true, (7527/25000)⟩, ⟨234, true, (1902/15625)⟩, ⟨123, true, (28039/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 9, [65, 54, 1, 61, 35], ⟨138, true, (59101/500000)⟩⟩, ⟨.polynomial 10, [55, 49, 4, 1, 15], ⟨168, true, (2508/15625)⟩⟩, ⟨.polynomial 28, [66, 74, 56, 77, 6, 25, 46], ⟨128, true, (170931/1000000)⟩⟩, ⟨.polynomial 13, [74, 3, 23, 5, 72, 57, 34], ⟨47, true, (139209/1000000)⟩⟩, ⟨.polynomial 29, [31, 52, 6, 25, 9, 55, 36], ⟨67, true, (5779/50000)⟩⟩, ⟨.polynomial 30, [16, 3, 32, 65, 28, 8, 39], ⟨68, true, (1279/10000)⟩⟩, ⟨.polynomial 16, [2, 74, 61], ⟨14, true, (325209/1000000)⟩⟩, ⟨.polynomial 31, [77, 1, 10], ⟨48, true, (13077/40000)⟩⟩]
def state6 : List Endpoint := [⟨48, true, (13077/40000)⟩, ⟨14, true, (325209/1000000)⟩, ⟨68, true, (1279/10000)⟩, ⟨67, true, (5779/50000)⟩, ⟨47, true, (139209/1000000)⟩, ⟨128, true, (170931/1000000)⟩, ⟨168, true, (2508/15625)⟩, ⟨138, true, (59101/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 19, [40, 11, 6], ⟨146, false, (121613/250000)⟩⟩, ⟨.polynomial 20, [30, 12, 57], ⟨478, true, (318277/1000000)⟩⟩, ⟨.polynomial 32, [16], ⟨123, true, (1902/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [52, 66, 79, 7, 21, 67, 63], ⟨579, true, (118809/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [51, 65, 80, 81, 82, 70, 21], ⟨467, true, (30727/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [28, 60, 79, 8, 84, 71, 69], ⟨457, true, (50771/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [5, 65, 1, 69, 77, 27], ⟨137, true, (88357/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [6, 66, 2, 70, 69, 13], ⟨178, true, (32673/200000)⟩⟩]
def state7 : List Endpoint := [⟨178, true, (32673/200000)⟩, ⟨137, true, (88357/500000)⟩, ⟨457, true, (50771/500000)⟩, ⟨467, true, (30727/250000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨123, true, (1902/15625)⟩, ⟨478, true, (318277/1000000)⟩, ⟨146, false, (121613/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(4,1,8), 6, 0,3, false⟩, [48, 14, 19, 25, 27, 39, 88], ⟨36, true, (42959/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [49, 15, 20, 26, 57, 84, 55], ⟨69, false, (366031/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [50, 2, 8, 73, 11, 20], ⟨17, true, (102741/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,4, true⟩, [51, 3, 9, 74, 55, 23], ⟨247, false, (280307/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [52, 4, 10, 75, 52], ⟨478, false, (31039/62500)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 69, 24, 8, 84, 6, 20], ⟨136, true, (5963/25000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [1, 70, 25, 9, 76, 6], ⟨168, true, (82419/500000)⟩⟩, ⟨.polynomial 22, [6, 93, 85], ⟨34, true, (89459/250000)⟩⟩]
def state8 : List Endpoint := [⟨34, true, (89459/250000)⟩, ⟨168, true, (82419/500000)⟩, ⟨136, true, (5963/25000)⟩, ⟨478, false, (31039/62500)⟩, ⟨247, false, (280307/500000)⟩, ⟨17, true, (102741/1000000)⟩, ⟨69, false, (366031/500000)⟩, ⟨36, true, (42959/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨34, true, (89459/250000)⟩, ⟨168, true, (82419/500000)⟩, ⟨136, true, (5963/25000)⟩, ⟨478, false, (31039/62500)⟩, ⟨247, false, (280307/500000)⟩, ⟨17, true, (102741/1000000)⟩, ⟨69, false, (366031/500000)⟩, ⟨178, true, (32673/200000)⟩, ⟨457, true, (50771/500000)⟩, ⟨467, true, (30727/250000)⟩, ⟨579, true, (118809/1000000)⟩, ⟨123, true, (1902/15625)⟩, ⟨48, true, (13077/40000)⟩, ⟨47, true, (139209/1000000)⟩, ⟨128, true, (170931/1000000)⟩, ⟨138, true, (59101/500000)⟩, ⟨468, true, (4241/40000)⟩, ⟨13, true, (279/1000)⟩, ⟨138, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 16, 20, 21, 23, 27, 47, 50, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 33, [13, 5, 43], ⟨14, true, (6699/20000)⟩⟩, ⟨.polynomial 23, [57, 55, 11], ⟨59, true, (304809/1000000)⟩⟩, ⟨.polynomial 24, [45, 11, 41], ⟨146, true, (77227/250000)⟩⟩, ⟨.polynomial 0, [23, 19, 4], ⟨146, false, (241063/500000)⟩⟩, ⟨.polynomial 0, [24, 1, 20], ⟨168, false, (42257/125000)⟩⟩, ⟨.polynomial 2, [16, 54, 58, 56, 23], ⟨234, true, (123173/1000000)⟩⟩, ⟨.polynomial 27, [0, 48, 58, 55, 28], ⟨248, true, (142559/1000000)⟩⟩, ⟨.polynomial 3, [57, 49, 56, 4, 29], ⟨468, true, (106413/1000000)⟩⟩]
def state9 : List Endpoint := [⟨468, true, (106413/1000000)⟩, ⟨248, true, (142559/1000000)⟩, ⟨234, true, (123173/1000000)⟩, ⟨168, false, (42257/125000)⟩, ⟨146, false, (241063/500000)⟩, ⟨146, true, (77227/250000)⟩, ⟨59, true, (304809/1000000)⟩, ⟨14, true, (6699/20000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 5, [25, 50, 7, 23, 30], ⟨18, true, (1663/6250)⟩⟩, ⟨.polynomial 34, [8, 16, 0, 52, 29], ⟨17, true, (26383/250000)⟩⟩, ⟨.polynomial 7, [53, 11, 52, 49, 6], ⟨178, true, (82833/500000)⟩⟩, ⟨.polynomial 35, [8, 45, 3, 49, 6], ⟨469, true, (43201/250000)⟩⟩, ⟨.polynomial 9, [65, 54, 26, 61, 35], ⟨138, true, (60939/500000)⟩⟩, ⟨.polynomial 10, [55, 49, 5, 2, 16], ⟨168, true, (165459/1000000)⟩⟩, ⟨.polynomial 28, [66, 73, 56, 76, 7, 31, 46], ⟨128, true, (171311/1000000)⟩⟩, ⟨.polynomial 13, [73, 4, 23, 6, 71, 57, 34], ⟨47, true, (88/625)⟩⟩]
def state10 : List Endpoint := [⟨47, true, (88/625)⟩, ⟨128, true, (171311/1000000)⟩, ⟨168, true, (165459/1000000)⟩, ⟨138, true, (60939/500000)⟩, ⟨469, true, (43201/250000)⟩, ⟨178, true, (82833/500000)⟩, ⟨17, true, (26383/250000)⟩, ⟨18, true, (1663/6250)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [15, 52, 7, 25, 28, 55, 36], ⟨67, true, (62589/500000)⟩⟩, ⟨.polynomial 30, [17, 3, 16, 65, 34, 9, 39], ⟨68, true, (68481/500000)⟩⟩, ⟨.polynomial 16, [2, 8, 61], ⟨14, true, (84833/250000)⟩⟩, ⟨.polynomial 31, [76, 1, 11], ⟨48, true, (2691/8000)⟩⟩, ⟨.polynomial 36, [76, 10, 61], ⟨15, true, (72883/250000)⟩⟩, ⟨.polynomial 19, [41, 13, 7], ⟨146, false, (481117/1000000)⟩⟩, ⟨.polynomial 20, [31, 14, 58], ⟨478, true, (322321/1000000)⟩⟩, ⟨.polynomial 37, [15, 11, 57], ⟨489, true, (372217/1000000)⟩⟩]
def state11 : List Endpoint := [⟨489, true, (372217/1000000)⟩, ⟨478, true, (322321/1000000)⟩, ⟨146, false, (481117/1000000)⟩, ⟨15, true, (72883/250000)⟩, ⟨48, true, (2691/8000)⟩, ⟨14, true, (84833/250000)⟩, ⟨68, true, (68481/500000)⟩, ⟨67, true, (62589/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 38, [1, 28], ⟨248, true, (29137/200000)⟩⟩, ⟨.polynomial 39, [63, 3], ⟨149, true, (73893/500000)⟩⟩, ⟨.polynomial 32, [20], ⟨123, true, (123173/1000000)⟩⟩, ⟨.polynomial 21, [6], ⟨13, true, (72883/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [57, 71, 18, 12, 26, 72, 68], ⟨579, true, (2979/25000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [56, 70, 19, 85, 86, 75, 26], ⟨467, true, (123423/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [36, 65, 84, 13, 88, 76, 74], ⟨457, true, (25399/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 70, 1, 74, 82, 33], ⟨137, true, (5633/31250)⟩⟩]
def state12 : List Endpoint := [⟨137, true, (5633/31250)⟩, ⟨457, true, (25399/250000)⟩, ⟨467, true, (123423/1000000)⟩, ⟨579, true, (2979/25000)⟩, ⟨13, true, (72883/250000)⟩, ⟨123, true, (123173/1000000)⟩, ⟨149, true, (73893/500000)⟩, ⟨248, true, (29137/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [10, 71, 2, 75, 74, 18], ⟨178, true, (166133/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,3, false⟩, [53, 19, 25, 30, 33, 5, 92], ⟨36, true, (717/4000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [54, 20, 26, 31, 62, 89, 60], ⟨69, false, (365659/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,9, false⟩, [55, 21, 27, 32, 9, 11], ⟨469, true, (10849/62500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [56, 3, 13, 79, 17, 27], ⟨17, true, (10773/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,4, true⟩, [57, 4, 14, 80, 61, 12], ⟨247, false, (111373/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [58, 5, 15, 81, 58], ⟨478, false, (15433/31250)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 75, 31, 9, 90, 7, 26], ⟨136, true, (48439/200000)⟩⟩]
def state13 : List Endpoint := [⟨136, true, (48439/200000)⟩, ⟨478, false, (15433/31250)⟩, ⟨247, false, (111373/200000)⟩, ⟨17, true, (10773/100000)⟩, ⟨469, true, (10849/62500)⟩, ⟨69, false, (365659/500000)⟩, ⟨36, true, (717/4000)⟩, ⟨178, true, (166133/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨136, true, (48439/200000)⟩, ⟨478, false, (15433/31250)⟩, ⟨247, false, (111373/200000)⟩, ⟨17, true, (10773/100000)⟩, ⟨469, true, (10849/62500)⟩, ⟨69, false, (365659/500000)⟩, ⟨36, true, (717/4000)⟩, ⟨178, true, (166133/1000000)⟩, ⟨457, true, (25399/250000)⟩, ⟨467, true, (123423/1000000)⟩, ⟨579, true, (2979/25000)⟩, ⟨13, true, (72883/250000)⟩, ⟨123, true, (123173/1000000)⟩, ⟨149, true, (73893/500000)⟩, ⟨248, true, (29137/200000)⟩, ⟨48, true, (2691/8000)⟩, ⟨47, true, (88/625)⟩, ⟨128, true, (171311/1000000)⟩, ⟨138, true, (60939/500000)⟩, ⟨468, true, (106413/1000000)⟩, ⟨138, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 20, 24, 25, 27, 32, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [1, 38, 19, 9, 44, 7], ⟨168, true, (166487/1000000)⟩⟩, ⟨.polynomial 22, [7, 60, 53], ⟨34, true, (1461/4000)⟩⟩, ⟨.polynomial 33, [18, 5, 47], ⟨14, true, (34153/100000)⟩⟩, ⟨.polynomial 23, [61, 59, 13], ⟨59, true, (7629/25000)⟩⟩, ⟨.polynomial 24, [49, 13, 45], ⟨146, true, (309423/1000000)⟩⟩, ⟨.polynomial 0, [27, 24, 4], ⟨146, false, (480089/1000000)⟩⟩, ⟨.polynomial 40, [25, 10, 42], ⟨489, true, (372997/1000000)⟩⟩, ⟨.polynomial 2, [19, 58, 62, 60, 27], ⟨234, true, (123391/1000000)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (123391/1000000)⟩, ⟨489, true, (372997/1000000)⟩, ⟨146, false, (480089/1000000)⟩, ⟨146, true, (309423/1000000)⟩, ⟨59, true, (7629/25000)⟩, ⟨14, true, (34153/100000)⟩, ⟨34, true, (1461/4000)⟩, ⟨168, true, (166487/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 3, [60, 52, 59, 3, 32], ⟨468, true, (106467/1000000)⟩⟩, ⟨.polynomial 41, [4, 2, 22, 0, 31], ⟨469, true, (17417/100000)⟩⟩, ⟨.polynomial 5, [21, 54, 7, 28, 34], ⟨18, true, (139161/500000)⟩⟩, ⟨.polynomial 34, [8, 18, 0, 56, 33], ⟨17, true, (109727/1000000)⟩⟩, ⟨.polynomial 7, [57, 11, 56, 53, 6], ⟨178, true, (5209/31250)⟩⟩, ⟨.polynomial 9, [68, 57, 30, 64, 38], ⟨138, true, (30483/250000)⟩⟩, ⟨.polynomial 10, [58, 52, 5, 1, 15], ⟨168, true, (1333/8000)⟩⟩, ⟨.polynomial 28, [69, 76, 59, 79, 29, 26, 49], ⟨128, true, (6981/40000)⟩⟩]
def state15 : List Endpoint := [⟨128, true, (6981/40000)⟩, ⟨168, true, (1333/8000)⟩, ⟨138, true, (30483/250000)⟩, ⟨178, true, (5209/31250)⟩, ⟨17, true, (109727/1000000)⟩, ⟨18, true, (139161/500000)⟩, ⟨469, true, (17417/100000)⟩, ⟨468, true, (106467/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [76, 3, 24, 5, 74, 60, 37], ⟨47, true, (71247/500000)⟩⟩, ⟨.polynomial 29, [14, 55, 6, 26, 32, 58, 39], ⟨67, true, (64673/500000)⟩⟩, ⟨.polynomial 30, [16, 3, 15, 68, 29, 9, 42], ⟨68, true, (28217/200000)⟩⟩, ⟨.polynomial 16, [2, 7, 64], ⟨14, true, (345221/1000000)⟩⟩, ⟨.polynomial 31, [79, 1, 11], ⟨48, true, (42569/125000)⟩⟩, ⟨.polynomial 36, [79, 9, 64], ⟨15, true, (295727/1000000)⟩⟩, ⟨.polynomial 19, [44, 13, 7], ⟨146, false, (479897/1000000)⟩⟩, ⟨.polynomial 20, [32, 14, 61], ⟨478, true, (32289/100000)⟩⟩]
def state16 : List Endpoint := [⟨478, true, (32289/100000)⟩, ⟨146, false, (479897/1000000)⟩, ⟨15, true, (295727/1000000)⟩, ⟨48, true, (42569/125000)⟩, ⟨14, true, (345221/1000000)⟩, ⟨68, true, (28217/200000)⟩, ⟨67, true, (64673/500000)⟩, ⟨47, true, (71247/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 37, [15, 14, 60], ⟨489, true, (373637/1000000)⟩⟩, ⟨.polynomial 38, [1, 27], ⟨248, true, (73563/500000)⟩⟩, ⟨.polynomial 39, [66, 3], ⟨149, true, (148119/1000000)⟩⟩, ⟨.polynomial 32, [19], ⟨123, true, (123391/1000000)⟩⟩, ⟨.polynomial 21, [6], ⟨13, true, (295727/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [60, 74, 17, 12, 25, 75, 71], ⟨579, true, (119203/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [59, 73, 18, 88, 89, 78, 25], ⟨467, true, (15437/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [36, 68, 87, 13, 91, 79, 77], ⟨457, true, (20321/200000)⟩⟩]
def state17 : List Endpoint := [⟨457, true, (20321/200000)⟩, ⟨467, true, (15437/125000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨13, true, (295727/1000000)⟩, ⟨123, true, (123391/1000000)⟩, ⟨149, true, (148119/1000000)⟩, ⟨248, true, (73563/500000)⟩, ⟨489, true, (373637/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 73, 1, 77, 85, 32], ⟨137, true, (90713/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [10, 74, 2, 78, 77, 18], ⟨178, true, (166781/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,3, false⟩, [56, 19, 25, 29, 32, 5, 95], ⟨36, true, (45477/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [57, 20, 26, 30, 65, 92, 63], ⟨69, false, (731191/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,9, false⟩, [58, 21, 27, 31, 9, 11], ⟨469, true, (2181/12500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [59, 3, 13, 82, 17, 26], ⟨17, true, (55419/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,4, true⟩, [60, 4, 14, 83, 64, 12], ⟨247, false, (555933/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [61, 5, 15, 84, 61], ⟨478, false, (61651/125000)⟩⟩]
def state18 : List Endpoint := [⟨478, false, (61651/125000)⟩, ⟨247, false, (555933/1000000)⟩, ⟨17, true, (55419/500000)⟩, ⟨469, true, (2181/12500)⟩, ⟨69, false, (731191/1000000)⟩, ⟨36, true, (45477/250000)⟩, ⟨178, true, (166781/1000000)⟩, ⟨137, true, (90713/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨478, false, (61651/125000)⟩, ⟨247, false, (555933/1000000)⟩, ⟨17, true, (55419/500000)⟩, ⟨469, true, (2181/12500)⟩, ⟨69, false, (731191/1000000)⟩, ⟨36, true, (45477/250000)⟩, ⟨178, true, (166781/1000000)⟩, ⟨137, true, (90713/500000)⟩, ⟨457, true, (20321/200000)⟩, ⟨467, true, (15437/125000)⟩, ⟨579, true, (119203/1000000)⟩, ⟨13, true, (295727/1000000)⟩, ⟨123, true, (123391/1000000)⟩, ⟨149, true, (148119/1000000)⟩, ⟨248, true, (73563/500000)⟩, ⟨48, true, (42569/125000)⟩, ⟨47, true, (71247/500000)⟩, ⟨128, true, (6981/40000)⟩, ⟨138, true, (30483/250000)⟩, ⟨468, true, (106467/1000000)⟩, ⟨138, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨89, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨49, false, (2908323117/3465055000)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 23, 24, 26, 31, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 38, 19, 9, 53, 7, 18], ⟨136, true, (60661/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [1, 39, 20, 10, 45, 7], ⟨168, true, (10429/62500)⟩⟩, ⟨.polynomial 22, [7, 61, 54], ⟨34, true, (91977/250000)⟩⟩, ⟨.polynomial 33, [19, 5, 48], ⟨14, true, (86583/250000)⟩⟩, ⟨.polynomial 23, [62, 60, 14], ⟨59, true, (305203/1000000)⟩⟩, ⟨.polynomial 24, [50, 14, 46], ⟨146, true, (38687/125000)⟩⟩, ⟨.polynomial 0, [28, 25, 4], ⟨146, false, (239829/500000)⟩⟩, ⟨.polynomial 40, [26, 10, 43], ⟨489, true, (373947/1000000)⟩⟩]
def state19 : List Endpoint := [⟨489, true, (373947/1000000)⟩, ⟨146, false, (239829/500000)⟩, ⟨146, true, (38687/125000)⟩, ⟨59, true, (305203/1000000)⟩, ⟨14, true, (86583/250000)⟩, ⟨34, true, (91977/250000)⟩, ⟨168, true, (10429/62500)⟩, ⟨136, true, (60661/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [20, 59, 63, 61, 28], ⟨234, true, (3857/31250)⟩⟩, ⟨.polynomial 3, [61, 53, 60, 3, 33], ⟨468, true, (4259/40000)⟩⟩, ⟨.polynomial 41, [4, 2, 23, 0, 32], ⟨469, true, (34929/200000)⟩⟩, ⟨.polynomial 5, [22, 55, 7, 29, 35], ⟨18, true, (282333/1000000)⟩⟩, ⟨.polynomial 34, [8, 18, 0, 57, 34], ⟨17, true, (5579/50000)⟩⟩, ⟨.polynomial 7, [58, 11, 57, 54, 6], ⟨178, true, (166911/1000000)⟩⟩, ⟨.polynomial 9, [69, 58, 31, 65, 39], ⟨138, true, (24477/200000)⟩⟩, ⟨.polynomial 10, [59, 53, 5, 1, 15], ⟨168, true, (83447/500000)⟩⟩]
def state20 : List Endpoint := [⟨168, true, (83447/500000)⟩, ⟨138, true, (24477/200000)⟩, ⟨178, true, (166911/1000000)⟩, ⟨17, true, (5579/50000)⟩, ⟨18, true, (282333/1000000)⟩, ⟨469, true, (34929/200000)⟩, ⟨468, true, (4259/40000)⟩, ⟨234, true, (3857/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 28, [70, 77, 60, 80, 30, 27, 50], ⟨128, true, (175761/1000000)⟩⟩, ⟨.polynomial 13, [77, 3, 25, 5, 75, 61, 38], ⟨47, true, (71513/500000)⟩⟩, ⟨.polynomial 29, [14, 56, 6, 27, 33, 59, 40], ⟨67, true, (6557/50000)⟩⟩, ⟨.polynomial 30, [16, 3, 15, 69, 30, 9, 43], ⟨68, true, (5709/40000)⟩⟩, ⟨.polynomial 16, [2, 7, 65], ⟨14, true, (173803/500000)⟩⟩, ⟨.polynomial 31, [80, 1, 11], ⟨48, true, (1711/5000)⟩⟩, ⟨.polynomial 36, [80, 9, 65], ⟨15, true, (14879/50000)⟩⟩, ⟨.polynomial 19, [45, 13, 7], ⟨146, false, (23981/50000)⟩⟩]
def state21 : List Endpoint := [⟨146, false, (23981/50000)⟩, ⟨15, true, (14879/50000)⟩, ⟨48, true, (1711/5000)⟩, ⟨14, true, (173803/500000)⟩, ⟨68, true, (5709/40000)⟩, ⟨67, true, (6557/50000)⟩, ⟨47, true, (71513/500000)⟩, ⟨128, true, (175761/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 20, [33, 14, 62], ⟨478, true, (322971/1000000)⟩⟩, ⟨.polynomial 37, [15, 14, 61], ⟨489, true, (9353/25000)⟩⟩, ⟨.polynomial 38, [1, 27], ⟨248, true, (147457/1000000)⟩⟩, ⟨.polynomial 39, [67, 3], ⟨149, true, (74097/500000)⟩⟩, ⟨.polynomial 32, [19], ⟨123, true, (3857/31250)⟩⟩, ⟨.polynomial 21, [6], ⟨13, true, (14879/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [61, 75, 17, 12, 25, 76, 72], ⟨579, true, (14901/125000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [60, 74, 18, 89, 90, 79, 25], ⟨467, true, (61753/500000)⟩⟩]
def state22 : List Endpoint := [⟨467, true, (61753/500000)⟩, ⟨579, true, (14901/125000)⟩, ⟨13, true, (14879/50000)⟩, ⟨123, true, (3857/31250)⟩, ⟨149, true, (74097/500000)⟩, ⟨248, true, (147457/1000000)⟩, ⟨489, true, (9353/25000)⟩, ⟨478, true, (322971/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [36, 69, 88, 13, 92, 80, 78], ⟨457, true, (50803/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 74, 1, 78, 86, 32], ⟨137, true, (90809/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [10, 75, 2, 79, 78, 18], ⟨178, true, (16693/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,3, false⟩, [57, 19, 25, 29, 32, 5, 96], ⟨36, true, (182859/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,9, false⟩, [58, 20, 26, 30, 66, 93, 64], ⟨69, false, (22849/31250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,9, false⟩, [59, 21, 27, 31, 9, 11], ⟨469, true, (174727/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [60, 3, 13, 83, 17, 26], ⟨17, true, (111931/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,4, true⟩, [61, 4, 14, 84, 65, 12], ⟨247, false, (277859/500000)⟩⟩]
def state23 : List Endpoint := [⟨247, false, (277859/500000)⟩, ⟨17, true, (111931/1000000)⟩, ⟨469, true, (174727/1000000)⟩, ⟨69, false, (22849/31250)⟩, ⟨36, true, (182859/1000000)⟩, ⟨178, true, (16693/100000)⟩, ⟨137, true, (90809/500000)⟩, ⟨457, true, (50803/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨247, false, (277859/500000)⟩, ⟨17, true, (111931/1000000)⟩, ⟨469, true, (174727/1000000)⟩, ⟨69, false, (22849/31250)⟩, ⟨36, true, (182859/1000000)⟩, ⟨178, true, (16693/100000)⟩, ⟨137, true, (90809/500000)⟩, ⟨457, true, (50803/500000)⟩, ⟨467, true, (61753/500000)⟩, ⟨579, true, (14901/125000)⟩, ⟨13, true, (14879/50000)⟩, ⟨123, true, (3857/31250)⟩, ⟨149, true, (74097/500000)⟩, ⟨248, true, (147457/1000000)⟩, ⟨478, true, (322971/1000000)⟩, ⟨48, true, (1711/5000)⟩, ⟨47, true, (71513/500000)⟩, ⟨128, true, (175761/1000000)⟩, ⟨138, true, (24477/200000)⟩, ⟨468, true, (4259/40000)⟩, ⟨138, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 18, 22, 23, 25, 30, 60, 61, 62, 63, 64, 65, 66, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [22, 5, 14, 43, 22], ⟨478, false, (493059/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 37, 20, 9, 52, 7, 19], ⟨136, true, (242993/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [1, 38, 21, 10, 44, 7], ⟨168, true, (166949/1000000)⟩⟩, ⟨.polynomial 22, [7, 59, 53], ⟨34, true, (368859/1000000)⟩⟩, ⟨.polynomial 33, [20, 5, 47], ⟨14, true, (347957/1000000)⟩⟩, ⟨.polynomial 23, [60, 59, 14], ⟨59, true, (38151/125000)⟩⟩, ⟨.polynomial 24, [49, 14, 45], ⟨146, true, (154753/500000)⟩⟩, ⟨.polynomial 0, [29, 26, 4], ⟨146, false, (95913/200000)⟩⟩]
def state24 : List Endpoint := [⟨146, false, (95913/200000)⟩, ⟨146, true, (154753/500000)⟩, ⟨59, true, (38151/125000)⟩, ⟨14, true, (347957/1000000)⟩, ⟨34, true, (368859/1000000)⟩, ⟨168, true, (166949/1000000)⟩, ⟨136, true, (242993/1000000)⟩, ⟨478, false, (493059/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 40, [27, 10, 42], ⟨489, true, (187101/500000)⟩⟩, ⟨.polynomial 2, [20, 58, 62, 60, 29], ⟨234, true, (123429/1000000)⟩⟩, ⟨.polynomial 3, [60, 52, 59, 3, 34], ⟨468, true, (26619/250000)⟩⟩, ⟨.polynomial 41, [4, 2, 23, 0, 33], ⟨469, true, (87383/500000)⟩⟩, ⟨.polynomial 5, [22, 54, 7, 30, 36], ⟨18, true, (142103/500000)⟩⟩, ⟨.polynomial 34, [8, 18, 0, 56, 35], ⟨17, true, (1403/12500)⟩⟩, ⟨.polynomial 7, [57, 11, 56, 53, 6], ⟨178, true, (2087/12500)⟩⟩, ⟨.polynomial 9, [68, 57, 32, 64, 40], ⟨138, true, (122559/1000000)⟩⟩]
def state25 : List Endpoint := [⟨138, true, (122559/1000000)⟩, ⟨178, true, (2087/12500)⟩, ⟨17, true, (1403/12500)⟩, ⟨18, true, (142103/500000)⟩, ⟨469, true, (87383/500000)⟩, ⟨468, true, (26619/250000)⟩, ⟨234, true, (123429/1000000)⟩, ⟨489, true, (187101/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 10, [58, 52, 5, 1, 15], ⟨168, true, (41739/250000)⟩⟩, ⟨.polynomial 28, [69, 75, 59, 78, 30, 27, 49], ⟨128, true, (176203/1000000)⟩⟩, ⟨.polynomial 13, [75, 3, 25, 5, 73, 60, 39], ⟨47, true, (71631/500000)⟩⟩, ⟨.polynomial 29, [14, 55, 6, 27, 34, 58, 41], ⟨67, true, (26371/200000)⟩⟩, ⟨.polynomial 16, [1, 6, 63], ⟨14, true, (174251/500000)⟩⟩, ⟨.polynomial 36, [76, 7, 62], ⟨15, true, (932/3125)⟩⟩, ⟨.polynomial 19, [44, 11, 5], ⟨146, false, (479557/1000000)⟩⟩, ⟨.polynomial 20, [31, 12, 59], ⟨478, true, (161491/500000)⟩⟩]
def state26 : List Endpoint := [⟨478, true, (161491/500000)⟩, ⟨146, false, (479557/1000000)⟩, ⟨15, true, (932/3125)⟩, ⟨14, true, (174251/500000)⟩, ⟨67, true, (26371/200000)⟩, ⟨47, true, (71631/500000)⟩, ⟨128, true, (176203/1000000)⟩, ⟨168, true, (41739/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 37, [13, 12, 58], ⟨489, true, (187121/500000)⟩⟩, ⟨.polynomial 38, [1, 25], ⟨248, true, (14753/100000)⟩⟩, ⟨.polynomial 39, [64, 3], ⟨149, true, (148211/1000000)⟩⟩, ⟨.polynomial 32, [17], ⟨123, true, (123429/1000000)⟩⟩, ⟨.polynomial 21, [6], ⟨13, true, (932/3125)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [58, 72, 15, 10, 23, 73, 69], ⟨579, true, (119209/1000000)⟩⟩, ⟨.barycentric ⟨(0,5,1), 7, 4,6, true⟩, [58, 71, 16, 85, 86, 76, 23], ⟨467, true, (30877/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [34, 66, 85, 11, 88, 77, 75], ⟨457, true, (101607/1000000)⟩⟩]
def state27 : List Endpoint := [⟨457, true, (101607/1000000)⟩, ⟨467, true, (30877/250000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨13, true, (932/3125)⟩, ⟨123, true, (123429/1000000)⟩, ⟨149, true, (148211/1000000)⟩, ⟨248, true, (14753/100000)⟩, ⟨489, true, (187121/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨457, true, (101607/1000000)⟩, ⟨467, true, (30877/250000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨13, true, (932/3125)⟩, ⟨123, true, (123429/1000000)⟩, ⟨149, true, (148211/1000000)⟩, ⟨248, true, (14753/100000)⟩, ⟨489, true, (187121/500000)⟩, ⟨478, true, (161491/500000)⟩, ⟨146, false, (479557/1000000)⟩, ⟨14, true, (174251/500000)⟩, ⟨47, true, (71631/500000)⟩, ⟨128, true, (176203/1000000)⟩, ⟨168, true, (41739/250000)⟩, ⟨138, true, (122559/1000000)⟩, ⟨18, true, (142103/500000)⟩, ⟨468, true, (26619/250000)⟩, ⟨146, true, (154753/500000)⟩, ⟨34, true, (368859/1000000)⟩, ⟨136, true, (242993/1000000)⟩, ⟨138, false, (615901/1000000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 19, 21, 25, 28, 30, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,1, true⟩, [9, 38, 1, 42, 48, 19], ⟨137, true, (18171/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [10, 39, 2, 43, 42, 14], ⟨178, true, (41741/250000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,3, false⟩, [24, 15, 18, 19, 20, 5, 57], ⟨36, true, (91593/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,9, false⟩, [25, 16, 19, 20, 8, 10], ⟨469, true, (34957/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [26, 2, 12, 46, 14, 19], ⟨17, true, (14047/125000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,4, true⟩, [27, 3, 13, 47, 31, 11], ⟨247, false, (55567/100000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [28, 4, 14, 48, 28], ⟨478, false, (19721/40000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 42, 23, 8, 55, 6, 21], ⟨136, true, (389/1600)⟩⟩]
def state28 : List Endpoint := [⟨136, true, (389/1600)⟩, ⟨478, false, (19721/40000)⟩, ⟨247, false, (55567/100000)⟩, ⟨17, true, (14047/125000)⟩, ⟨469, true, (34957/200000)⟩, ⟨36, true, (91593/500000)⟩, ⟨178, true, (41741/250000)⟩, ⟨137, true, (18171/100000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [1, 43, 24, 9, 49, 6], ⟨168, true, (20871/125000)⟩⟩, ⟨.polynomial 22, [6, 62, 56], ⟨34, true, (184593/500000)⟩⟩, ⟨.polynomial 33, [21, 5, 52], ⟨14, true, (174319/500000)⟩⟩, ⟨.polynomial 23, [63, 62, 13], ⟨59, true, (305209/1000000)⟩⟩, ⟨.polynomial 24, [54, 13, 50], ⟨146, true, (77377/250000)⟩⟩, ⟨.polynomial 0, [35, 29, 4], ⟨146, false, (95909/200000)⟩⟩, ⟨.polynomial 0, [36, 1, 30], ⟨168, false, (67401/200000)⟩⟩, ⟨.polynomial 42, [16, 31, 50], ⟨478, true, (40373/125000)⟩⟩]
def state29 : List Endpoint := [⟨478, true, (40373/125000)⟩, ⟨168, false, (67401/200000)⟩, ⟨146, false, (95909/200000)⟩, ⟨146, true, (77377/250000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨14, true, (174319/500000)⟩, ⟨34, true, (184593/500000)⟩, ⟨168, true, (20871/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 40, [32, 12, 49], ⟨489, true, (374261/1000000)⟩⟩, ⟨.polynomial 2, [21, 63, 67, 65, 37], ⟨234, true, (12343/100000)⟩⟩, ⟨.polynomial 41, [5, 1, 23, 34, 40], ⟨469, true, (174793/1000000)⟩⟩, ⟨.polynomial 5, [22, 60, 8, 33, 43], ⟨18, true, (284893/1000000)⟩⟩, ⟨.polynomial 34, [9, 18, 0, 62, 42], ⟨17, true, (112491/1000000)⟩⟩, ⟨.polynomial 43, [69, 59, 13, 63, 7], ⟨137, true, (9087/50000)⟩⟩, ⟨.polynomial 7, [64, 13, 63, 60, 8], ⟨178, true, (16697/100000)⟩⟩, ⟨.polynomial 9, [73, 64, 35, 69, 48], ⟨138, true, (122621/1000000)⟩⟩]
def state30 : List Endpoint := [⟨138, true, (122621/1000000)⟩, ⟨178, true, (16697/100000)⟩, ⟨137, true, (9087/50000)⟩, ⟨17, true, (112491/1000000)⟩, ⟨18, true, (284893/1000000)⟩, ⟨469, true, (174793/1000000)⟩, ⟨234, true, (12343/100000)⟩, ⟨489, true, (374261/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 10, [65, 59, 40, 1, 17], ⟨168, true, (166969/1000000)⟩⟩, ⟨.polynomial 28, [74, 80, 66, 83, 31, 28, 56], ⟨128, true, (35269/200000)⟩⟩, ⟨.polynomial 13, [80, 3, 26, 6, 78, 67, 47], ⟨47, true, (35837/250000)⟩⟩, ⟨.polynomial 44, [71, 59, 68, 29, 70, 63, 48], ⟨479, true, (122557/1000000)⟩⟩, ⟨.polynomial 16, [1, 7, 70], ⟨14, true, (348839/1000000)⟩⟩, ⟨.polynomial 36, [81, 8, 69], ⟨15, true, (298491/1000000)⟩⟩, ⟨.polynomial 19, [52, 46, 5], ⟨146, false, (59943/125000)⟩⟩, ⟨.polynomial 37, [47, 12, 64], ⟨489, true, (374269/1000000)⟩⟩]
def state31 : List Endpoint := [⟨489, true, (374269/1000000)⟩, ⟨146, false, (59943/125000)⟩, ⟨15, true, (298491/1000000)⟩, ⟨14, true, (348839/1000000)⟩, ⟨479, true, (122557/1000000)⟩, ⟨47, true, (35837/250000)⟩, ⟨128, true, (35269/200000)⟩, ⟨168, true, (166969/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 38, [16, 26], ⟨248, true, (73773/500000)⟩⟩, ⟨.polynomial 39, [70, 2], ⟨149, true, (29643/200000)⟩⟩, ⟨.polynomial 32, [16], ⟨123, true, (12343/100000)⟩⟩, ⟨.polynomial 21, [5], ⟨13, true, (298491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 2,1, false⟩, [60, 23, 28, 83, 63, 62], ⟨126, false, (353521/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 1,8, false⟩, [6, 75, 38, 79, 78, 12], ⟨178, true, (166971/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,3, false⟩, [60, 13, 54, 25, 28, 2, 93], ⟨36, true, (183299/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 2,3, false⟩, [61, 14, 55, 26, 21, 4, 89], ⟨236, true, (2081/20000)⟩⟩]
def state32 : List Endpoint := [⟨236, true, (2081/20000)⟩, ⟨36, true, (183299/1000000)⟩, ⟨178, true, (166971/1000000)⟩, ⟨126, false, (353521/500000)⟩, ⟨13, true, (298491/1000000)⟩, ⟨123, true, (12343/100000)⟩, ⟨149, true, (29643/200000)⟩, ⟨248, true, (73773/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨236, true, (2081/20000)⟩, ⟨36, true, (183299/1000000)⟩, ⟨178, true, (166971/1000000)⟩, ⟨126, false, (353521/500000)⟩, ⟨13, true, (298491/1000000)⟩, ⟨123, true, (12343/100000)⟩, ⟨149, true, (29643/200000)⟩, ⟨248, true, (73773/500000)⟩, ⟨489, true, (374269/1000000)⟩, ⟨14, true, (348839/1000000)⟩, ⟨479, true, (122557/1000000)⟩, ⟨47, true, (35837/250000)⟩, ⟨128, true, (35269/200000)⟩, ⟨168, true, (166969/1000000)⟩, ⟨138, true, (122621/1000000)⟩, ⟨137, true, (9087/50000)⟩, ⟨18, true, (284893/1000000)⟩, ⟨234, true, (12343/100000)⟩, ⟨478, true, (40373/125000)⟩, ⟨168, false, (67401/200000)⟩, ⟨146, true, (77377/250000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨457, true, (101607/1000000)⟩, ⟨467, true, (30877/250000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨468, true, (26619/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 20, 22, 24, 25, 27, 28, 40, 41, 42, 56, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,1,8), 6, 4,9, false⟩, [27, 13, 25, 20, 6, 8], ⟨469, true, (174797/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [28, 3, 19, 47, 10, 17], ⟨17, true, (112539/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,3, false⟩, [29, 4, 20, 48, 19, 7, 55], ⟨237, true, (141/1250)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 2,4, true⟩, [30, 5, 21, 49, 34, 10], ⟨247, false, (27783/50000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 4,8, false⟩, [31, 6, 22, 50, 31], ⟨478, false, (246509/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [0, 44, 30, 28, 56, 20, 19], ⟨136, true, (24317/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 1,8, false⟩, [1, 45, 31, 29, 51, 8], ⟨168, true, (41743/250000)⟩⟩, ⟨.polynomial 22, [8, 63, 57], ⟨34, true, (369299/1000000)⟩⟩]
def state33 : List Endpoint := [⟨34, true, (369299/1000000)⟩, ⟨168, true, (41743/250000)⟩, ⟨136, true, (24317/100000)⟩, ⟨478, false, (246509/500000)⟩, ⟨247, false, (27783/50000)⟩, ⟨237, true, (141/1250)⟩, ⟨17, true, (112539/1000000)⟩, ⟨469, true, (174797/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 33, [19, 6, 54], ⟨14, true, (348887/1000000)⟩⟩, ⟨.polynomial 0, [36, 34, 2], ⟨146, false, (479541/1000000)⟩⟩, ⟨.polynomial 40, [35, 9, 47], ⟨489, true, (374273/1000000)⟩⟩, ⟨.polynomial 41, [31, 0, 17, 36, 38], ⟨469, true, (174799/1000000)⟩⟩, ⟨.polynomial 5, [16, 57, 3, 26, 41], ⟨18, true, (285151/1000000)⟩⟩, ⟨.polynomial 34, [4, 15, 0, 59, 40], ⟨17, true, (56291/500000)⟩⟩, ⟨.polynomial 43, [65, 56, 8, 60, 4], ⟨137, true, (727/4000)⟩⟩, ⟨.polynomial 7, [61, 8, 60, 57, 5], ⟨178, true, (41743/250000)⟩⟩]
def state34 : List Endpoint := [⟨178, true, (41743/250000)⟩, ⟨137, true, (727/4000)⟩, ⟨17, true, (56291/500000)⟩, ⟨18, true, (285151/1000000)⟩, ⟨469, true, (174799/1000000)⟩, ⟨489, true, (374273/1000000)⟩, ⟨146, false, (479541/1000000)⟩, ⟨14, true, (348887/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 9, [69, 61, 28, 65, 46], ⟨138, true, (122641/1000000)⟩⟩, ⟨.polynomial 28, [69, 75, 62, 78, 24, 21, 52], ⟨128, true, (35279/200000)⟩⟩, ⟨.polynomial 13, [75, 2, 40, 5, 73, 63, 44], ⟨47, true, (143379/1000000)⟩⟩, ⟨.polynomial 16, [0, 5, 65], ⟨14, true, (348961/1000000)⟩⟩, ⟨.polynomial 36, [75, 6, 64], ⟨15, true, (149291/500000)⟩⟩, ⟨.polynomial 45, [67, 48, 5], ⟨478, false, (493017/1000000)⟩⟩, ⟨.polynomial 37, [47, 10, 59], ⟨489, true, (14971/40000)⟩⟩, ⟨.polynomial 46, [7, 63, 59], ⟨189, true, (88243/250000)⟩⟩]
def state35 : List Endpoint := [⟨189, true, (88243/250000)⟩, ⟨489, true, (14971/40000)⟩, ⟨478, false, (493017/1000000)⟩, ⟨15, true, (149291/500000)⟩, ⟨14, true, (348961/1000000)⟩, ⟨47, true, (143379/1000000)⟩, ⟨128, true, (35279/200000)⟩, ⟨138, true, (122641/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 38, [42, 20], ⟨248, true, (147549/1000000)⟩⟩, ⟨.polynomial 39, [66, 15], ⟨149, true, (18527/125000)⟩⟩, ⟨.polynomial 21, [5], ⟨13, true, (149291/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,3, false⟩, [17, 69, 50, 73, 19, 0, 28], ⟨37, true, (124531/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,3, false⟩, [55, 21, 53, 48, 20, 1, 86], ⟨36, true, (91669/500000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 4,9, false⟩, [56, 22, 54, 49, 3, 6], ⟨469, true, (437/2500)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [57, 14, 48, 76, 10, 17], ⟨17, true, (112599/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 3,4, true⟩, [58, 15, 49, 77, 60, 80], ⟨347, false, (112479/200000)⟩⟩]
def state36 : List Endpoint := [⟨347, false, (112479/200000)⟩, ⟨17, true, (112599/1000000)⟩, ⟨469, true, (437/2500)⟩, ⟨36, true, (91669/500000)⟩, ⟨37, true, (124531/500000)⟩, ⟨13, true, (149291/500000)⟩, ⟨149, true, (18527/125000)⟩, ⟨248, true, (147549/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [10, 71, 57, 55, 83, 17, 15], ⟨136, true, (15199/62500)⟩⟩, ⟨.polynomial 22, [4, 89, 83], ⟨34, true, (184669/500000)⟩⟩, ⟨.polynomial 33, [15, 3, 80], ⟨14, true, (174489/500000)⟩⟩, ⟨.polynomial 40, [60, 5, 72], ⟨489, true, (93569/250000)⟩⟩, ⟨.polynomial 5, [9, 81, 1, 19, 65], ⟨18, true, (71311/250000)⟩⟩, ⟨.polynomial 34, [2, 21, 0, 83, 64], ⟨17, true, (56307/500000)⟩⟩, ⟨.polynomial 43, [89, 80, 5, 84, 28], ⟨137, true, (181753/1000000)⟩⟩, ⟨.polynomial 9, [92, 84, 21, 88, 69], ⟨138, true, (15331/125000)⟩⟩]
def state37 : List Endpoint := [⟨138, true, (15331/125000)⟩, ⟨137, true, (181753/1000000)⟩, ⟨17, true, (56307/500000)⟩, ⟨18, true, (71311/250000)⟩, ⟨489, true, (93569/250000)⟩, ⟨14, true, (174489/500000)⟩, ⟨34, true, (184669/500000)⟩, ⟨136, true, (15199/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨138, true, (15331/125000)⟩, ⟨137, true, (181753/1000000)⟩, ⟨17, true, (56307/500000)⟩, ⟨18, true, (71311/250000)⟩, ⟨489, true, (93569/250000)⟩, ⟨14, true, (174489/500000)⟩, ⟨34, true, (184669/500000)⟩, ⟨347, false, (112479/200000)⟩, ⟨36, true, (91669/500000)⟩, ⟨37, true, (124531/500000)⟩, ⟨13, true, (149291/500000)⟩, ⟨149, true, (18527/125000)⟩, ⟨248, true, (147549/1000000)⟩, ⟨189, true, (88243/250000)⟩, ⟨478, false, (493017/1000000)⟩, ⟨178, true, (41743/250000)⟩, ⟨146, false, (479541/1000000)⟩, ⟨168, true, (41743/250000)⟩, ⟨237, true, (141/1250)⟩, ⟨236, true, (2081/20000)⟩, ⟨126, false, (353521/500000)⟩, ⟨479, true, (122557/1000000)⟩, ⟨478, true, (40373/125000)⟩, ⟨168, false, (67401/200000)⟩, ⟨146, true, (77377/250000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨457, true, (101607/1000000)⟩, ⟨467, true, (30877/250000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨468, true, (26619/250000)⟩, ⟨158, false, (2908323117/3465055000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨134, false, (220/251)⟩, ⟨248, false, (41580/63001)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨124, true, (23343/55000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 8, 11, 12, 13, 14, 15, 16, 18, 24, 30, 33, 37, 40, 43, 50, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 47, [0, 40, 50, 13, 23], ⟨389, true, (32813/250000)⟩⟩, ⟨.polynomial 28, [55, 61, 48, 64, 13, 11, 39], ⟨128, true, (44103/250000)⟩⟩, ⟨.polynomial 48, [63, 50, 59, 55, 11, 51, 37], ⟨357, true, (22373/125000)⟩⟩, ⟨.polynomial 49, [53, 14, 43, 56, 2, 27, 34], ⟨369, true, (15797/100000)⟩⟩, ⟨.polynomial 13, [63, 19, 30, 7, 61, 51, 34], ⟨47, true, (14339/100000)⟩⟩, ⟨.polynomial 30, [11, 22, 10, 55, 15, 34, 38], ⟨68, true, (71829/500000)⟩⟩, ⟨.polynomial 16, [1, 8, 54], ⟨14, true, (87251/250000)⟩⟩, ⟨.polynomial 31, [65, 1, 36], ⟨48, true, (171567/500000)⟩⟩]
def state38 : List Endpoint := [⟨48, true, (171567/500000)⟩, ⟨14, true, (87251/250000)⟩, ⟨68, true, (71829/500000)⟩, ⟨47, true, (14339/100000)⟩, ⟨369, true, (15797/100000)⟩, ⟨357, true, (22373/125000)⟩, ⟨128, true, (44103/250000)⟩, ⟨389, true, (32813/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 36, [65, 10, 54], ⟨15, true, (149307/500000)⟩⟩, ⟨.polynomial 21, [0], ⟨13, true, (149307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,7, false⟩, [48, 62, 68, 18, 67, 7, 36], ⟨567, true, (104407/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 0,3, false⟩, [27, 55, 38, 59, 17, 1, 19], ⟨37, true, (249099/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 6, 0,3, false⟩, [43, 29, 41, 36, 18, 2, 72], ⟨36, true, (183351/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [44, 28, 35, 61, 6, 16], ⟨17, true, (5631/50000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 3,1, true⟩, [28, 56, 43, 41, 67, 15, 14], ⟨136, true, (243189/1000000)⟩⟩, ⟨.polynomial 22, [2, 73, 67], ⟨34, true, (369351/1000000)⟩⟩]
def state39 : List Endpoint := [⟨34, true, (369351/1000000)⟩, ⟨136, true, (243189/1000000)⟩, ⟨17, true, (5631/50000)⟩, ⟨36, true, (183351/1000000)⟩, ⟨37, true, (249099/1000000)⟩, ⟨567, true, (104407/1000000)⟩, ⟨13, true, (149307/500000)⟩, ⟨15, true, (149307/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 33, [11, 2, 64], ⟨14, true, (34901/100000)⟩⟩, ⟨.polynomial 50, [63, 6, 61], ⟨156, true, (290407/1000000)⟩⟩, ⟨.polynomial 5, [8, 65, 1, 18, 51], ⟨18, true, (71319/250000)⟩⟩, ⟨.polynomial 34, [2, 34, 0, 67, 50], ⟨17, true, (901/8000)⟩⟩, ⟨.polynomial 43, [73, 64, 5, 68, 36], ⟨137, true, (90877/500000)⟩⟩, ⟨.polynomial 9, [76, 68, 19, 72, 55], ⟨138, true, (2453/20000)⟩⟩, ⟨.polynomial 51, [69, 10, 0, 17, 73, 2, 55], ⟨78, true, (229249/1000000)⟩⟩, ⟨.polynomial 13, [82, 38, 49, 4, 80, 70, 53], ⟨47, true, (71697/500000)⟩⟩]
def state40 : List Endpoint := [⟨47, true, (71697/500000)⟩, ⟨78, true, (229249/1000000)⟩, ⟨138, true, (2453/20000)⟩, ⟨137, true, (90877/500000)⟩, ⟨17, true, (901/8000)⟩, ⟨18, true, (71319/250000)⟩, ⟨156, true, (290407/1000000)⟩, ⟨14, true, (34901/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 29, [7, 66, 5, 51, 16, 68, 55], ⟨67, true, (132277/1000000)⟩⟩, ⟨.polynomial 52, [78, 67, 3, 52, 76, 69, 56], ⟨367, true, (58659/500000)⟩⟩, ⟨.polynomial 30, [10, 43, 9, 76, 16, 55, 59], ⟨68, true, (35917/250000)⟩⟩, ⟨.polynomial 16, [3, 7, 75], ⟨14, true, (349019/1000000)⟩⟩, ⟨.polynomial 31, [86, 1, 57], ⟨48, true, (42893/125000)⟩⟩, ⟨.polynomial 53, [5, 85, 50], ⟨49, true, (358951/1000000)⟩⟩, ⟨.polynomial 36, [87, 10, 76], ⟨15, true, (2389/8000)⟩⟩, ⟨.polynomial 54, [6, 87, 72], ⟨69, true, (318277/1000000)⟩⟩]
def state41 : List Endpoint := [⟨69, true, (318277/1000000)⟩, ⟨15, true, (2389/8000)⟩, ⟨49, true, (358951/1000000)⟩, ⟨48, true, (42893/125000)⟩, ⟨14, true, (349019/1000000)⟩, ⟨68, true, (35917/250000)⟩, ⟨367, true, (58659/500000)⟩, ⟨67, true, (132277/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨69, true, (318277/1000000)⟩, ⟨15, true, (2389/8000)⟩, ⟨49, true, (358951/1000000)⟩, ⟨48, true, (42893/125000)⟩, ⟨14, true, (349019/1000000)⟩, ⟨68, true, (35917/250000)⟩, ⟨367, true, (58659/500000)⟩, ⟨67, true, (132277/1000000)⟩, ⟨78, true, (229249/1000000)⟩, ⟨137, true, (90877/500000)⟩, ⟨17, true, (901/8000)⟩, ⟨18, true, (71319/250000)⟩, ⟨156, true, (290407/1000000)⟩, ⟨369, true, (15797/100000)⟩, ⟨489, true, (93569/250000)⟩, ⟨347, false, (112479/200000)⟩, ⟨149, true, (18527/125000)⟩, ⟨189, true, (88243/250000)⟩, ⟨478, false, (493017/1000000)⟩, ⟨178, true, (41743/250000)⟩, ⟨168, true, (41743/250000)⟩, ⟨237, true, (141/1250)⟩, ⟨236, true, (2081/20000)⟩, ⟨126, false, (353521/500000)⟩, ⟨478, true, (40373/125000)⟩, ⟨146, true, (77377/250000)⟩, ⟨59, true, (305209/1000000)⟩, ⟨467, true, (30877/250000)⟩, ⟨579, true, (119209/1000000)⟩, ⟨468, true, (26619/250000)⟩, ⟨148, false, (189/251)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨789, true, (93/1000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨35, true, (23343/55000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 28, 36, 39, 43, 45, 46, 47, 49, 50, 51, 52, 54, 56, 57, 59, 60, 61, 63, 64, 68, 69, 71, 72, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 87, 88, 89, 91, 92, 93, 94, 95] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 55, [8, 47, 34], ⟨89, true, (415249/1000000)⟩⟩, ⟨.polynomial 21, [2], ⟨13, true, (2389/8000)⟩⟩, ⟨.barycentric ⟨(3,4,7), 6, 0,1, true⟩, [17, 29, 8, 46, 0, 6, 12], ⟨16, true, (40557/200000)⟩⟩, ⟨.barycentric ⟨(4,1,8), 7, 0,1, true⟩, [33, 22, 27, 44, 7, 14], ⟨17, true, (112627/1000000)⟩⟩]
def state42 : List Endpoint := [⟨17, true, (112627/1000000)⟩, ⟨16, true, (40557/200000)⟩, ⟨13, true, (2389/8000)⟩, ⟨89, true, (415249/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-2389/8000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-42893/125000),[])]
def factor2 : Polynomial := [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12]), ((-415249/1000000),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-349019/1000000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12]), ((-305209/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[2, 5]), (1,[2, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12]), ((-93569/250000),[])]
def factor8 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10]), ((-347/500),[])]
def factor9 : Polynomial := [(1,[10, 13]), (-1,[5, 10]), (-1,[11, 12]), (1,[5, 12]), ((-88243/250000),[])]
def factor10 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-18527/125000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-2081/20000),[])]
def factor12 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-40557/200000),[])]
def factor13 : Polynomial := [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6]), ((-290407/1000000),[])]
def factor14 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-141/1250),[])]
def factor15 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-40373/125000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-119209/1000000),[])]
def factor17 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-112627/1000000),[])]
def factor18 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-132277/1000000),[])]
def factor19 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-30877/250000),[])]
def factor20 : Polynomial := [(-1,[8, 11]), (1,[5, 8]), (1,[9, 10]), (-1,[5, 10]), ((-41743/250000),[])]
def factor21 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8]), ((-93/1000),[])]
def factor23 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-35917/250000),[])]
def factor24 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-77377/250000),[])]
def factor25 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-318277/1000000),[])]
def factor26 : Polynomial := [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7]), ((-15797/100000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]
def factor29 : Polynomial := [(1,[2]),(-1,[4])]
def factor30 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor32 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation33
def rel : Relation := Relation.quad (0,5,9,1) [7] false
end CoordinateRelation33
def factor33 : Polynomial := [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation34
def rel : Relation := Relation.quad (3,4,9,1) [6, 7] false
end CoordinateRelation34
def factor34 : Polynomial := [(1,[13]), (-1,[3, 12]), (1,[2, 3]), (1,[5, 12]), (-1,[2, 5]), ((-93/125),[])]
namespace CoordinateRelation35
def rel : Relation := Relation.quad (3,6,9,1) [7] false
end CoordinateRelation35
def factor35 : Polynomial := [(1,[5, 12]), (-1,[2, 5]), (1,[6, 13]), (-1,[7, 12]), (1,[2, 7]), ((-449/1000),[])]
namespace CoordinateRelation36
def rel : Relation := Relation.quad (4,9,1,8) [6, 7] false
end CoordinateRelation36
def factor36 : Polynomial := [(-1,[11]), (-1,[5, 10]), (1,[3, 10]), (1,[13]), (1,[5, 12]), (-1,[3, 12]), ((-93/125),[])]
namespace CoordinateRelation37
def rel : Relation := Relation.quad (1,8,6,9) [7] false
end CoordinateRelation37
def factor37 : Polynomial := [(-1,[6, 11]), (1,[7, 10]), (-1,[5, 10]), (1,[6, 13]), (-1,[7, 12]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation38
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation38
def factor38 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation39
def terms : SignedPoly := earSupportTerms (4,5,0,3,8) true (184172041/100000000)
end CoordinateRelation39
def factor39 : Polynomial := [((372826370201/276100000000),[11]), ((27134527/55220000),[2, 11]), ((-372826370201/276100000000),[3, 10]), ((372826370201/276100000000),[2, 3]), ((-184172041/100000000),[4, 11]), ((184172041/100000000),[10]), ((-184172041/100000000),[2])]
namespace CoordinateRelation40
def terms : SignedPoly := earSupportTerms (3,8,4,1,0) true (74701449/25000000)
end CoordinateRelation40
def factor40 : Polynomial := [((41580/63001),[2, 11]), ((3666765988449/1575025000000),[0, 2]), ((-3666765988449/1575025000000),[0, 10]), ((74701449/25000000),[5, 10]), ((-74701449/25000000),[2, 5])]
namespace CoordinateRelation41
def terms : SignedPoly := earSupportTerms (3,8,4,9,0) true (229734649/100000000)
end CoordinateRelation41
def factor41 : Polynomial := [((2908323117/3465055000),[2, 11]), ((101042176498139/69301100000000),[0, 2]), ((-101042176498139/69301100000000),[0, 10]), ((229734649/100000000),[10, 13]), ((-229734649/100000000),[2, 13]), ((-229734649/100000000),[11, 12])]
namespace CoordinateRelation42
def terms : SignedPoly := earSupportTerms (2,3,8,6,1) true (1620529/1562500)
end CoordinateRelation42
def factor42 : Polynomial := [((-4126207/12500000),[2, 5]), ((4126207/12500000),[1, 5]), ((1620529/1562500),[2, 7]), ((-1620529/1562500),[1, 7])]
def factor43 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor44 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-26619/250000),[])]
def factor45 : Polynomial := [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3]), ((-93/1000),[])]
def factor46 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((493017/1000000),[])]
def factor47 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-90877/500000),[])]
def factor48 : Polynomial := [(1,[8, 11]), (-1,[7, 8]), (-1,[6, 11]), (-1,[9, 10]), (1,[6, 9]), (1,[7, 10]), ((-93/1000),[])]
def factor49 : Polynomial := [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10]), ((-41743/250000),[])]
def factor50 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor51 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor52 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor53 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
namespace CoordinateRelation54
def rel : Relation := Relation.quad (4,5,1,6) [7] false
end CoordinateRelation54
def factor54 : Polynomial := [(1,[4, 5]), (-1,[3, 4]), ((551/1000),[]), (-1,[7]), (-1,[5, 6]), (1,[3, 6])]
def factor55 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor56 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor57 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor58 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor59 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-279/1000),[])]
def factor60 : Polynomial := [(1,[6, 9]), (-1,[5, 6]), (-1,[7, 8]), (1,[5, 8]), ((-93/1000),[])]
def factor61 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41, factor42, factor43, factor44, factor45, factor46, factor47, factor48, factor49, factor50, factor51, factor52, factor53, factor54, factor55, factor56, factor57, factor58, factor59, factor60, factor61]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (2389/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((2389/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (42893/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((42893/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨89, true, (415249/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,8,9) true hs (by decide) (by decide +kernel)
    change (((415249/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,8,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (349019/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((349019/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨59, true, (305209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,9) true hs (by decide) (by decide +kernel)
    change (((305209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,9)) at he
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
  · have he := hb (⟨134, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨489, true, (93569/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,8,9) false hs (by decide) (by decide +kernel)
    change (((93569/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,8,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨148, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,8) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨189, true, (88243/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,8,9) true hs (by decide) (by decide +kernel)
    change (((88243/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,8,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (18527/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((18527/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (2081/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((2081/20000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (40557/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((40557/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨156, true, (290407/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,6) true hs (by decide) (by decide +kernel)
    change (((290407/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (141/1250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((141/1250):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (40373/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((40373/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (119209/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((119209/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (112627/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((112627/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (132277/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((132277/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (30877/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((30877/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨178, true, (41743/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,7,8) false hs (by decide) (by decide +kernel)
    change (((41743/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,7,8)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (35917/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((35917/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (77377/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((77377/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (318277/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((318277/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨689, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,8,9)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨369, true, (15797/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,9) true hs (by decide) (by decide +kernel)
    change (((15797/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,9)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,5,9,1) [7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (3,4,9,1) [6, 7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation34.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation34.rel.index facts true).getD [] = (CoordinateRelation34.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation34.rel.terms) hs (by decide +kernel) hr
    unfold factor34
    norm_num [CoordinateRelation34.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (3,6,9,1) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation35.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation35.rel.index facts true).getD [] = (CoordinateRelation35.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation35.rel.terms) hs (by decide +kernel) hr
    unfold factor35
    norm_num [CoordinateRelation35.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (4,9,1,8) [6, 7] false (by decide +kernel)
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
  · have hr := quad_cost_clause p.domain hs (1,8,6,9) [7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation38.terms (by simpa [CoordinateRelation38.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation38.terms) hs (by decide +kernel) hr
    unfold factor38
    norm_num [CoordinateRelation38.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 4 5 0 3 8 true (501/1250) (3257/5000) (3049/10000) (184172041/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (4,5,0) true (501/1250) (556731883/3465055000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (556731883/3465055000)⟩) (by decide +kernel)))
      (square_floor hs (5,0,3) true (3257/5000) (23343/55000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨35, true, (23343/55000)⟩) (by decide +kernel)))
      (square_floor hs (0,3,8) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨38, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation39.terms) hs (by decide +kernel) hr
    have hU := hb (⟨458, false, (27134527/55220000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,5,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,5,8)) ≤ (((27134527/55220000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (3,4,8)) :=
      Bracket.read_sound (b := (3,4,8)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (3,4,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor39
    norm_num [CoordinateRelation39.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 1 0 true (3049/10000) (833/1000) (5907/10000) (74701449/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,1) true (833/1000) (347/500) (by decide) (by decide +kernel) (by norm_num) (hb (⟨148, true, (347/500)⟩) (by decide +kernel)))
      (square_floor hs (4,1,0) true (5907/10000) (349019/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨14, true, (349019/1000000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation40.terms) hs (by decide +kernel) hr
    have hU := hb (⟨13, false, (41580/63001)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,3,1)) ≤ (((41580/63001):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,3,8)) :=
      Bracket.read_sound (b := (0,3,8)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,3,8)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor40
    norm_num [CoordinateRelation40.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have hr := ear_support_clause hs 3 8 4 9 0 true (3049/10000) (6117/10000) (5991/10000) (229734649/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (3,8,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨348, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,4,9) true (6117/10000) (93569/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨489, true, (93569/250000)⟩) (by decide +kernel)))
      (square_floor hs (4,9,0) true (5991/10000) (358951/1000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨49, true, (358951/1000000)⟩) (by decide +kernel))) (by decide +kernel)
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
  · have hr := ear_support_clause hs 2 3 8 6 1 true (3049/10000) (3049/10000) (2043/5000) (1620529/1562500)
      (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,8) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨238, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (3,8,6) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨368, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (8,6,1) true (2043/5000) (41743/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨168, true, (41743/250000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation42.terms) hs (by decide +kernel) hr
    have hU := hb (⟨126, false, (353521/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (2,1,6)) ≤ (((353521/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (2,3,1)) :=
      Bracket.read_sound (b := (2,3,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (2,3,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor42
    norm_num [CoordinateRelation42.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor43
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (26619/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((26619/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor44
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,6)) at he
    rw [← hsg] at he
    unfold factor45
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, false, (493017/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((493017/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor46
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (90877/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((90877/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor47
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor48
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨168, true, (41743/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,8) false hs (by decide) (by decide +kernel)
    change (((41743/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,8)) at he
    rw [← hsg] at he
    unfold factor49
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor50
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor51
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor52
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor53
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (4,5,1,6) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation54.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation54.rel.index facts true).getD [] = (CoordinateRelation54.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation54.rel.terms) hs (by decide +kernel) hr
    unfold factor54
    norm_num [CoordinateRelation54.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor55
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor56
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor57
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor58
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor59
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor60
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor61
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((3887/31250),(54807/125000)), ((8049/62500),(159301/500000)), ((407971/500000),(174483/200000)), ((407971/500000),(846519/1000000)), ((407971/500000),(174483/200000)), ((407971/500000),(846519/1000000)), ((756983/1000000),(838721/1000000)), ((395787/1000000),(7771/15625)), ((291159/1000000),(266543/500000)), ((295473/500000),(764789/1000000)), ((473619/500000),1), ((3887/31250),(20937/125000)), ((3331/12500),(18357/50000)), ((970169/1000000),1)]

def box0 : Box := [((31/251),(131869/250000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((23343/55000),(220/251)), ((471721/1000000),(220/251)), ((118131/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((23343/44000),1), ((31/251),(533351/1000000)), ((31/251),(528279/1000000)), ((269377/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(535791/1000000)⟩, ⟨0,5,true,(464209/1000000)⟩, ⟨1,11,false,(533351/1000000)⟩, ⟨2,13,true,(269377/500000)⟩, ⟨3,0,false,(131869/250000)⟩, ⟨3,5,true,(118131/250000)⟩, ⟨4,4,true,(471721/1000000)⟩, ⟨4,12,false,(528279/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(131869/250000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((780049/1000000),(220/251)), ((471721/1000000),(220/251)), ((118131/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((611627/1000000),1), ((31/251),(36499/200000)), ((31/251),(528279/1000000)), ((658721/1000000),1)]
def cutGroup1 : List Cut := [⟨4,13,true,(595227/1000000)⟩, ⟨5,10,true,(611627/1000000)⟩, ⟨6,3,true,(446507/1000000)⟩, ⟨7,11,false,(100841/200000)⟩, ⟨8,3,true,(780049/1000000)⟩, ⟨8,11,false,(36499/200000)⟩, ⟨9,13,true,(641117/1000000)⟩, ⟨10,13,true,(658721/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(131869/250000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((780049/1000000),(220/251)), ((471721/1000000),(220/251)), ((118131/250000),(220/251)), ((269307/1000000),(220/251)), ((69091/500000),(836983/1000000)), ((149573/1000000),(71383/125000)), ((38631/200000),(420843/500000)), ((611627/1000000),1), ((31/251),(36499/200000)), ((31/251),(528279/1000000)), ((658721/1000000),1)]
def cutGroup2 : List Cut := [⟨11,7,true,(69091/500000)⟩, ⟨12,6,true,(269307/1000000)⟩, ⟨13,7,false,(836983/1000000)⟩, ⟨14,9,true,(149803/1000000)⟩, ⟨15,8,false,(71383/125000)⟩, ⟨16,9,false,(420843/500000)⟩, ⟨17,8,true,(149573/1000000)⟩, ⟨18,9,true,(38631/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(131869/250000)), ((31/251),(31657/55000)), ((23343/55000),(220/251)), ((780049/1000000),(220/251)), ((471721/1000000),(220/251)), ((118131/250000),(220/251)), ((38093/100000),(220/251)), ((9173/50000),(566987/1000000)), ((149573/1000000),(110777/200000)), ((419649/1000000),(156699/200000)), ((611627/1000000),1), ((31/251),(36499/200000)), ((31/251),(528279/1000000)), ((658721/1000000),1)]
def cutGroup3 : List Cut := [⟨19,7,false,(726209/1000000)⟩, ⟨20,9,true,(419649/1000000)⟩, ⟨21,9,false,(156699/200000)⟩, ⟨22,8,false,(110777/200000)⟩, ⟨23,7,true,(9173/50000)⟩, ⟨24,7,false,(566987/1000000)⟩, ⟨25,6,true,(903/3125)⟩, ⟨26,6,true,(38093/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(131869/250000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((780049/1000000),(220/251)), ((780049/1000000),(220/251)), ((780049/1000000),(220/251)), ((50653/125000),(220/251)), ((9173/50000),(566987/1000000)), ((149573/1000000),(110777/200000)), ((419649/1000000),(156699/200000)), ((611627/1000000),1), ((31/251),(36499/200000)), ((31/251),(453673/1000000)), ((658721/1000000),1)]
def cutGroup4 : List Cut := [⟨27,6,true,(50653/125000)⟩, ⟨28,5,true,(780049/1000000)⟩, ⟨29,2,true,(471721/1000000)⟩, ⟨30,1,false,(91723/250000)⟩, ⟨30,2,true,(158277/250000)⟩, ⟨31,4,true,(546327/1000000)⟩, ⟨31,12,false,(453673/1000000)⟩, ⟨32,4,true,(780049/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(470329/1000000)), ((31/251),(91723/250000)), ((780049/1000000),(220/251)), ((780049/1000000),(220/251)), ((780049/1000000),(220/251)), ((780049/1000000),(220/251)), ((68833/125000),(220/251)), ((9173/50000),(566987/1000000)), ((149573/1000000),(110777/200000)), ((419649/1000000),(156699/200000)), ((704027/1000000),1), ((31/251),(36499/200000)), ((31/251),(453673/1000000)), ((195743/250000),1)]
def cutGroup5 : List Cut := [⟨33,0,false,(470329/1000000)⟩, ⟨34,13,true,(335689/500000)⟩, ⟨35,6,true,(48723/100000)⟩, ⟨36,13,true,(195743/250000)⟩, ⟨37,6,true,(68833/125000)⟩, ⟨38,2,true,(780049/1000000)⟩, ⟨39,10,true,(139539/200000)⟩, ⟨40,10,true,(704027/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(470329/1000000)), ((31/251),(91723/250000)), ((780049/1000000),(220/251)), ((812177/1000000),(220/251)), ((780049/1000000),(220/251)), ((780049/1000000),(172399/200000)), ((68833/125000),(220/251)), ((248271/1000000),(566987/1000000)), ((149573/1000000),(110777/200000)), ((419649/1000000),(156699/200000)), ((458573/500000),1), ((31/251),(36499/200000)), ((12663/62500),(453673/1000000)), ((467387/500000),1)]
def cutGroup6 : List Cut := [⟨41,10,true,(35961/50000)⟩, ⟨42,7,true,(248271/1000000)⟩, ⟨5,10,true,(458573/500000)⟩, ⟨8,3,true,(812177/1000000)⟩, ⟨9,12,true,(12663/62500)⟩, ⟨9,13,true,(167033/200000)⟩, ⟨10,13,true,(467387/500000)⟩, ⟨43,5,false,(172399/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31/251),(470329/1000000)), ((31/251),(91723/250000)), ((780049/1000000),(220/251)), ((812177/1000000),(220/251)), ((780049/1000000),(220/251)), ((780049/1000000),(172399/200000)), ((551953/1000000),(212571/250000)), ((291297/1000000),(566987/1000000)), ((229131/1000000),(110777/200000)), ((459167/1000000),(156699/200000)), ((458573/500000),1), ((31/251),(36499/200000)), ((12663/62500),(453673/1000000)), ((234249/250000),1)]
def cutGroup7 : List Cut := [⟨43,13,true,(234249/250000)⟩, ⟨44,6,false,(214649/250000)⟩, ⟨45,6,false,(212571/250000)⟩, ⟨46,8,true,(165389/1000000)⟩, ⟨47,8,true,(229131/1000000)⟩, ⟨47,9,true,(459167/1000000)⟩, ⟨48,7,true,(291297/1000000)⟩, ⟨49,6,true,(551953/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((31/251),(470329/1000000)), ((31/251),(91723/250000)), ((780049/1000000),(220/251)), ((812177/1000000),(172399/200000)), ((780049/1000000),(220/251)), ((780049/1000000),(172399/200000)), ((321919/500000),(212571/250000)), ((14137/40000),(35301/62500)), ((249071/1000000),(68427/125000)), ((141401/250000),(388513/500000)), ((458573/500000),1), ((31/251),(36499/200000)), ((12663/62500),(453673/1000000)), ((234249/250000),1)]
def cutGroup8 : List Cut := [⟨49,7,true,(14137/40000)⟩, ⟨20,8,true,(249071/1000000)⟩, ⟨20,9,true,(141401/250000)⟩, ⟨21,9,false,(388513/500000)⟩, ⟨22,8,false,(68427/125000)⟩, ⟨24,7,false,(35301/62500)⟩, ⟨26,6,true,(321919/500000)⟩, ⟨28,3,false,(172399/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((31/251),(470329/1000000)), ((126017/1000000),(91723/250000)), ((780049/1000000),(218517/250000)), ((812177/1000000),(107687/125000)), ((812177/1000000),(218517/250000)), ((812177/1000000),(107687/125000)), ((321919/500000),(212571/250000)), ((14137/40000),(35301/62500)), ((249071/1000000),(68427/125000)), ((141401/250000),(388513/500000)), ((458573/500000),1), ((31/251),(36499/200000)), ((12663/62500),(378921/1000000)), ((234249/250000),1)]
def cutGroup9 : List Cut := [⟨28,5,true,(812177/1000000)⟩, ⟨50,2,false,(218517/250000)⟩, ⟨51,4,false,(218517/250000)⟩, ⟨31,3,false,(107687/125000)⟩, ⟨31,12,false,(378921/1000000)⟩, ⟨52,5,false,(107687/125000)⟩, ⟨53,1,true,(126017/1000000)⟩, ⟨32,4,true,(812177/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124323/1000000),(90841/200000)), ((126157/1000000),(72893/200000)), ((812177/1000000),(218517/250000)), ((812177/1000000),(107687/125000)), ((812177/1000000),(218517/250000)), ((812177/1000000),(107687/125000)), ((26627/40000),(212571/250000)), ((14137/40000),(112471/200000)), ((249071/1000000),(68427/125000)), ((141401/250000),(388513/500000)), ((458573/500000),1), ((62173/500000),(36499/200000)), ((12663/62500),(378921/1000000)), ((234249/250000),1)]
def cutGroup10 : List Cut := [⟨33,0,false,(90841/200000)⟩, ⟨54,7,false,(112471/200000)⟩, ⟨37,6,true,(26627/40000)⟩, ⟨38,2,true,(812177/1000000)⟩, ⟨55,0,true,(124323/1000000)⟩, ⟨56,1,true,(126157/1000000)⟩, ⟨57,1,false,(72893/200000)⟩, ⟨57,11,true,(62173/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((124323/1000000),(90841/200000)), ((126157/1000000),(72893/200000)), ((812177/1000000),(873839/1000000)), ((407971/500000),(107687/125000)), ((812177/1000000),(218517/250000)), ((812177/1000000),(170661/200000)), ((26627/40000),(212571/250000)), ((14137/40000),(112471/200000)), ((249071/1000000),(68427/125000)), ((141401/250000),(388513/500000)), ((473619/500000),1), ((62173/500000),(20937/125000)), ((240101/1000000),(378921/1000000)), ((970169/1000000),1)]
def cutGroup11 : List Cut := [⟨5,2,false,(873839/1000000)⟩, ⟨5,10,true,(473619/500000)⟩, ⟨8,3,true,(407971/500000)⟩, ⟨8,11,false,(20937/125000)⟩, ⟨9,12,true,(240101/1000000)⟩, ⟨10,13,true,(60081/62500)⟩, ⟨43,5,false,(170661/200000)⟩, ⟨43,13,true,(970169/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((124323/1000000),(90841/200000)), ((126157/1000000),(72893/200000)), ((812177/1000000),(873839/1000000)), ((407971/500000),(107687/125000)), ((812177/1000000),(218517/250000)), ((812177/1000000),(170661/200000)), ((676319/1000000),(838721/1000000)), ((729/2000),(7771/15625)), ((130003/500000),(68427/125000)), ((291869/500000),(388513/500000)), ((473619/500000),1), ((62173/500000),(20937/125000)), ((3331/12500),(378921/1000000)), ((970169/1000000),1)]
def cutGroup12 : List Cut := [⟨58,7,true,(729/2000)⟩, ⟨59,7,false,(7771/15625)⟩, ⟨59,12,true,(3331/12500)⟩, ⟨45,6,false,(838721/1000000)⟩, ⟨47,8,true,(258937/1000000)⟩, ⟨60,8,true,(130003/500000)⟩, ⟨60,9,true,(291869/500000)⟩, ⟨49,6,true,(676319/1000000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def box13 : Box := [((124323/1000000),(90841/200000)), ((126157/1000000),(72893/200000)), ((812177/1000000),(873839/1000000)), ((407971/500000),(170661/200000)), ((812177/1000000),(218517/250000)), ((812177/1000000),(170661/200000)), ((756983/1000000),(838721/1000000)), ((395787/1000000),(7771/15625)), ((291159/1000000),(266543/500000)), ((295473/500000),(764789/1000000)), ((473619/500000),1), ((62173/500000),(20937/125000)), ((3331/12500),(378921/1000000)), ((970169/1000000),1)]
def cutGroup13 : List Cut := [⟨49,7,true,(379417/1000000)⟩, ⟨20,8,true,(291159/1000000)⟩, ⟨20,9,true,(295473/500000)⟩, ⟨21,9,false,(764789/1000000)⟩, ⟨22,8,false,(266543/500000)⟩, ⟨26,6,true,(756983/1000000)⟩, ⟨26,7,true,(395787/1000000)⟩, ⟨28,3,false,(170661/200000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some box13 := by
  decide +kernel

def box14 : Box := [((3887/31250),(90841/200000)), ((126157/1000000),(159301/500000)), ((812177/1000000),(174483/200000)), ((407971/500000),(846519/1000000)), ((812177/1000000),(174483/200000)), ((407971/500000),(170661/200000)), ((756983/1000000),(838721/1000000)), ((395787/1000000),(7771/15625)), ((291159/1000000),(266543/500000)), ((295473/500000),(764789/1000000)), ((473619/500000),1), ((3887/31250),(20937/125000)), ((3331/12500),(378921/1000000)), ((970169/1000000),1)]
def cutGroup14 : List Cut := [⟨28,5,true,(407971/500000)⟩, ⟨29,4,false,(873839/1000000)⟩, ⟨61,0,true,(3887/31250)⟩, ⟨30,1,false,(159301/500000)⟩, ⟨30,11,true,(3887/31250)⟩, ⟨50,2,false,(174483/200000)⟩, ⟨51,4,false,(174483/200000)⟩, ⟨31,3,false,(846519/1000000)⟩]
theorem cutCheck14 : refineBox coordinateFactors box13 cutGroup14 = some box14 := by
  decide +kernel

def cutGroup15 : List Cut := [⟨31,12,false,(18357/50000)⟩, ⟨52,5,false,(846519/1000000)⟩, ⟨53,1,true,(8049/62500)⟩, ⟨32,4,true,(407971/500000)⟩, ⟨33,0,false,(54807/125000)⟩, ⟨38,2,true,(407971/500000)⟩]
theorem cutCheck15 : refineBox coordinateFactors box14 cutGroup15 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state42, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  have hbox := refineBox_sound hbox hf cutCheck14
  have hbox := refineBox_sound hbox hf cutCheck15
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hkept33 := retain_endpoints hstate32 retainChecked33
  have hstate33 := replayWithCorners_sound hs hx hr hkept33 checked33
  have hstate34 := replayWithCorners_sound hs hx hr hstate33 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hkept38 := retain_endpoints hstate37 retainChecked38
  have hstate38 := replayWithCorners_sound hs hx hr hkept38 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  exact coordinate_bounds p hs hstate42

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,7) true, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,6,8) false, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) true, Bracket.fact (0,4,6) false, Bracket.fact (0,7,9) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) true hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,7,9) true hAQS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-294678662613/1000000000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-63020851521/250000000000))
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
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((32521336209/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,8) false) := by
    apply Bracket.fact_intro (0,6,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 true
            [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10])] ((-2030538921/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-380877561559/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,6,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-11166838263/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (0,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    apply Bracket.fact_intro (2,4,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
            [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((-1880426299/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,4,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-86296142799/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,4,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-1273011151/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,5,6) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,5,7) true) := by
    apply Bracket.fact_intro (2,5,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 false
            [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1])] ((-442817867/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,5,7) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-120947999919/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-6601822263/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-40422026127/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-401163573317/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-41945589699/125000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((32282164241/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (2,7,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((22779/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (3,5,6) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-35357/125000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((-3381971057/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (3,6,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-159299/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (4,1,6) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-1439095791/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb21 := (Bracket.fact (5,6,8) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-1664756343/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (5,7,8) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (6,8,9) false) := by
    apply Bracket.fact_intro (6,8,9) false
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 true
            [(1,[10, 13]), (-1,[7, 10]), (-1,[6, 13]), (-1,[11, 12]), (1,[6, 11]), (1,[7, 12])] ((14459095577/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb23 := (Bracket.fact (6,8,9) false) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((8567727767/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb24 := (Bracket.fact (7,8,9) true) :: tb23
  have ht24 : AllHold (SFact.Holds W) tb24 :=
    List.forall_mem_cons.mpr ⟨hf23,ht23⟩
  have hf24 : SFact.Holds W (Bracket.fact (9,3,7) false) := by
    apply Bracket.fact_intro (9,3,7) false
    change sarea (W 9) (W 3) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 9 3 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (9,3,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (9,3,7) true) :: tb24
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (9,3,7) true hp,ht24⟩
    have hl := p.domain.triangle_checked (t := (3,4,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
          [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((324594011389/500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb25 := (Bracket.fact (9,3,7) false) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨169, false, (154314508259/500000000000)⟩, ⟨589, false, (106874473819/200000000000)⟩, ⟨159, false, (11152718423/100000000000)⟩, ⟨158, false, (78738357257/100000000000)⟩, ⟨156, false, (521953095581/1000000000000)⟩, ⟨489, false, (268899214861/500000000000)⟩, ⟨478, false, (102375779107/200000000000)⟩, ⟨468, false, (35098216259/200000000000)⟩, ⟨149, false, (92029/500000)⟩, ⟨148, false, (144427/200000)⟩, ⟨146, false, (112683/250000)⟩, ⟨139, false, (9202798119/20000000000)⟩, ⟨138, false, (146237807667/500000000000)⟩, ⟨359, false, (121187/200000)⟩, ⟨135, false, (174483/200000)⟩, ⟨349, false, (324594011389/500000000000)⟩, ⟨346, false, (20146126931/125000000000)⟩, ⟨134, false, (846519/1000000)⟩, ⟨269, false, (20482459789/31250000000)⟩, ⟨268, false, (11098629559/31250000000)⟩, ⟨234, false, (629497770489/1000000000000)⟩, ⟨68, false, (2331/6250)⟩, ⟨689, true, (93/1000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (39928626633/100000000000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (153481/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨139, true, (16323580571/50000000000)⟩, ⟨136, true, (247575134397/1000000000000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (407971/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (407971/500000)⟩, ⟨345, true, (25517/200000)⟩, ⟨269, true, (401163573317/1000000000000)⟩, ⟨128, true, (13813987657/25000000000)⟩, ⟨126, true, (120947999919/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (10145014857/25000000000)⟩, ⟨69, true, (380877561559/1000000000000)⟩, ⟨36, true, (294678662613/1000000000000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (154314508259/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((154314508259/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,8,9) false (106874473819/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((106874473819/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,9) false (11152718423/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 9 false
              [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12])] ((11152718423/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (78738357257/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((78738357257/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,6) true (521953095581/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 true
              [(-1,[4, 7]), (-1,[5, 6]), (1,[4, 5]), (1,[6])] ((521953095581/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (268899214861/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((268899214861/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (102375779107/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((102375779107/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (35098216259/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((35098216259/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (92029/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((92029/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (144427/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((144427/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (112683/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((112683/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (9202798119/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((9202798119/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (146237807667/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((146237807667/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (121187/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((121187/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (174483/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((174483/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (324594011389/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((324594011389/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,6) true (20146126931/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((20146126931/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (846519/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((846519/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,9) true (20482459789/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((20482459789/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (11098629559/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((11098629559/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (629497770489/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((629497770489/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,8) false (2331/6250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 8 false
              [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10])] ((2331/6250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (39928626633/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-39928626633/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,8) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (153481/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-153481/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (16323580571/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-16323580571/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,6) false (247575134397/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 6 true
              [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5])] ((-247575134397/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (407971/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-407971/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (407971/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-407971/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (25517/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-25517/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,6,9) true (401163573317/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
              [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-401163573317/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,8) false (13813987657/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 8 true
              [(-1,[1, 11]), (-1,[5, 10]), (1,[1, 5])] ((-13813987657/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,1,6) false (120947999919/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
              [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-120947999919/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,1) true (10145014857/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 false
              [(-1,[2, 5]), (1,[1, 5])] ((-10145014857/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,6,9) true (380877561559/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
              [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-380877561559/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (294678662613/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-294678662613/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (5,8,9) 6
def clause : Clause := [[(1,[589]), (-1,[568]), (-1,[689]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,1,6,8⟩
def clause : Clause := [[(-1,[123, 368]), (1,[236, 138]), (-1,[238, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (-1,[134, 356]), (1,[346, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,6,8⟩
def clause : Clause := [[(-1,[345, 368]), (1,[346, 358]), (-1,[348, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,5,1,6,9⟩
def clause : Clause := [[(-1,[135, 369]), (-1,[356, 139]), (1,[359, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,3,4,6,7⟩
def clause : Clause := [[(-1,[134, 167]), (-1,[136, 147]), (1,[137, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,3,4,6,8⟩
def clause : Clause := [[(-1,[134, 168]), (1,[136, 148]), (-1,[138, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,4,5,6,9⟩
def clause : Clause := [[(-1,[145, 169]), (-1,[146, 159]), (1,[149, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,4,6,7,8⟩
def clause : Clause := [[(1,[146, 178]), (-1,[147, 168]), (-1,[148, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,4,6,8,9⟩
def clause : Clause := [[(1,[146, 189]), (-1,[148, 169]), (1,[149, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨6,0,3,8,9⟩
def clause : Clause := [[(-1,[36, 689]), (1,[68, 369]), (-1,[69, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨6,2,3,8,9⟩
def clause : Clause := [[(-1,[236, 689]), (1,[268, 369]), (-1,[269, 368])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨6,2,1,8,9⟩
def clause : Clause := [[(-1,[126, 689]), (-1,[268, 169]), (1,[269, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(-1,[346, 168]), (1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (1,[136, 469]), (-1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [[(-1,[346, 689]), (-1,[368, 469]), (1,[369, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(-1,[356, 169]), (1,[136, 569]), (-1,[369, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨6,3,5,8,9⟩
def clause : Clause := [[(-1,[356, 689]), (-1,[368, 569]), (1,[369, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨6,4,1,7,9⟩
def clause : Clause := [[(-1,[146, 679]), (1,[467, 169]), (-1,[469, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(-1,[146, 689]), (-1,[468, 169]), (1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨6,5,1,8,9⟩
def clause : Clause := [[(-1,[156, 689]), (-1,[568, 169]), (1,[569, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨8,2,3,1,6⟩
def clause : Clause := [[(-1,[238, 168]), (-1,[128, 368]), (1,[268, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨8,3,1,6,9⟩
def clause : Clause := [[(-1,[138, 689]), (-1,[368, 189]), (1,[389, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨9,3,1,6,7⟩
def clause : Clause := [[(1,[139, 679]), (-1,[369, 179]), (-1,[379, 169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨9,3,1,6,8⟩
def clause : Clause := [[(-1,[139, 689]), (1,[369, 189]), (-1,[389, 169])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 4 1 6 8
def clause : Clause := [[(-1,[146, 358]), (-1,[168, 345]), (1,[468, 135]), (-1,[148, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 5 1 6 8 9
def clause : Clause := [[(1,[168, 359]), (-1,[689, 135]), (-1,[189, 356]), (-1,[169, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 4 6 7 8
def clause : Clause := [[(-1,[467, 138]), (-1,[678, 134]), (1,[478, 136]), (-1,[468, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 4 6 8 9
def clause : Clause := [[(-1,[468, 139]), (-1,[689, 134]), (1,[489, 136]), (-1,[469, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 5 6 8 9
def clause : Clause := [[(-1,[568, 139]), (-1,[689, 135]), (1,[589, 136]), (-1,[569, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 3 6 4 5 1 8
def clause : Clause := [[(-1,[145, 368]), (1,[158, 346]), (-1,[148, 356]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 3 6 4 1 7 8
def clause : Clause := [[(-1,[147, 368]), (-1,[178, 346]), (1,[478, 136]), (-1,[148, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 3 9 4 5 1 8
def clause : Clause := [[(-1,[145, 389]), (1,[158, 349]), (-1,[148, 359]), (-1,[458, 139])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 3 9 4 1 6 7
def clause : Clause := [[(-1,[146, 379]), (-1,[167, 349]), (1,[467, 139]), (-1,[147, 369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 5 1 6 7 9
def clause : Clause := [[(-1,[167, 459]), (-1,[679, 145]), (-1,[179, 456]), (1,[169, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 4 1 3 6 8 9
def clause : Clause := [[(-1,[368, 149]), (-1,[689, 134]), (-1,[389, 146]), (1,[369, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 4 7 3 5 1 6
def clause : Clause := [[(-1,[135, 467]), (1,[156, 347]), (-1,[136, 457]), (-1,[356, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 4 7 3 5 1 9
def clause : Clause := [[(1,[135, 479]), (-1,[159, 347]), (-1,[139, 457]), (-1,[359, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 7 3 5 6 9
def clause : Clause := [[(-1,[356, 479]), (1,[569, 347]), (-1,[369, 457]), (-1,[359, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 7 3 1 6 8
def clause : Clause := [[(1,[136, 478]), (-1,[168, 347]), (-1,[368, 147]), (-1,[138, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 4 7 5 1 8 9
def clause : Clause := [[(1,[158, 479]), (-1,[189, 457]), (-1,[589, 147]), (-1,[159, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 4 9 1 6 7 8
def clause : Clause := [[(-1,[167, 489]), (1,[678, 149]), (1,[178, 469]), (-1,[168, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 5 8 3 4 1 9
def clause : Clause := [[(-1,[134, 589]), (-1,[149, 358]), (-1,[139, 458]), (1,[349, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 5 9 3 4 1 7
def clause : Clause := [[(1,[134, 579]), (-1,[147, 359]), (-1,[137, 459]), (-1,[347, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 5 9 3 1 6 7
def clause : Clause := [[(-1,[136, 579]), (-1,[167, 359]), (1,[367, 159]), (1,[137, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 5 9 4 1 7 8
def clause : Clause := [[(-1,[147, 589]), (-1,[178, 459]), (-1,[478, 159]), (1,[148, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.six 5 9 1 6 7 8
def clause : Clause := [[(-1,[167, 589]), (1,[678, 159]), (1,[178, 569]), (-1,[168, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.six 1 7 3 4 5 9
def clause : Clause := [[(-1,[345, 179]), (-1,[459, 137]), (-1,[359, 147]), (1,[349, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.six 1 7 3 4 6 8
def clause : Clause := [[(-1,[346, 178]), (1,[468, 137]), (-1,[368, 147]), (-1,[348, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 1 7 3 4 6 9
def clause : Clause := [[(-1,[346, 179]), (1,[469, 137]), (-1,[369, 147]), (-1,[349, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 1 7 3 5 6 8
def clause : Clause := [[(-1,[356, 178]), (1,[568, 137]), (-1,[368, 157]), (-1,[358, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 1 7 3 5 6 9
def clause : Clause := [[(-1,[356, 179]), (1,[569, 137]), (-1,[369, 157]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 1 7 3 6 8 9
def clause : Clause := [[(-1,[368, 179]), (-1,[689, 137]), (-1,[389, 167]), (1,[369, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 1 7 4 5 6 9
def clause : Clause := [[(-1,[456, 179]), (-1,[569, 147]), (1,[469, 157]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 1 7 4 6 8 9
def clause : Clause := [[(-1,[468, 179]), (-1,[689, 147]), (-1,[489, 167]), (1,[469, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 1 7 5 6 8 9
def clause : Clause := [[(-1,[568, 179]), (-1,[689, 157]), (-1,[589, 167]), (1,[569, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 1 8 3 6 7 9
def clause : Clause := [[(1,[367, 189]), (-1,[679, 138]), (-1,[379, 168]), (-1,[369, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 8 9 3 4 5 6
def clause : Clause := [[(-1,[345, 689]), (-1,[456, 389]), (-1,[356, 489]), (1,[346, 589])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 8 9 3 4 1 6
def clause : Clause := [[(-1,[134, 689]), (-1,[146, 389]), (1,[136, 489]), (-1,[346, 189])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [14, 41, 30], ⟨136, false, (380129/1000000)⟩⟩, ⟨.polynomial 1, [12, 38, 25], ⟨137, false, (13707/50000)⟩⟩, ⟨.polynomial 2, [12, 34, 29], ⟨467, false, (66183/250000)⟩⟩, ⟨.polynomial 3, [4, 31, 25], ⟨569, false, (348373/1000000)⟩⟩, ⟨.polynomial 4, [4, 31, 28], ⟨679, false, (12263/100000)⟩⟩, ⟨.polynomial 5, [55, 48, 54, 49, 25], ⟨138, true, (11281/62500)⟩⟩, ⟨.polynomial 6, [56, 44, 55, 46, 18], ⟨236, true, (207757/1000000)⟩⟩, ⟨.polynomial 7, [52, 47, 51, 48, 21], ⟨346, true, (61593/500000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (61593/500000)⟩, ⟨236, true, (207757/1000000)⟩, ⟨138, true, (11281/62500)⟩, ⟨679, false, (12263/100000)⟩, ⟨569, false, (348373/1000000)⟩, ⟨467, false, (66183/250000)⟩, ⟨137, false, (13707/50000)⟩, ⟨136, false, (380129/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [53, 46, 51, 49, 24], ⟨358, true, (25457/200000)⟩⟩, ⟨.polynomial 9, [22, 8, 50, 48, 51], ⟨369, false, (245081/1000000)⟩⟩, ⟨.polynomial 10, [54, 37, 50, 42, 20], ⟨137, true, (54859/250000)⟩⟩, ⟨.polynomial 10, [55, 38, 51, 43, 9], ⟨146, true, (36079/100000)⟩⟩, ⟨.polynomial 11, [11, 21, 6, 0, 56], ⟨168, false, (32077/125000)⟩⟩, ⟨.polynomial 12, [49, 38, 1, 42, 21], ⟨156, true, (103737/250000)⟩⟩, ⟨.polynomial 13, [46, 40, 45, 41, 24], ⟨178, true, (81191/500000)⟩⟩, ⟨.polynomial 14, [46, 40, 23, 2, 25], ⟨189, true, (324791/1000000)⟩⟩]
def state1 : List Endpoint := [⟨189, true, (324791/1000000)⟩, ⟨178, true, (81191/500000)⟩, ⟨156, true, (103737/250000)⟩, ⟨168, false, (32077/125000)⟩, ⟨146, true, (36079/100000)⟩, ⟨137, true, (54859/250000)⟩, ⟨369, false, (245081/1000000)⟩, ⟨358, true, (25457/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [68, 38, 67, 54, 37], ⟨369, true, (84227/500000)⟩⟩, ⟨.polynomial 16, [10, 39, 63, 55, 7], ⟨268, true, (28883/125000)⟩⟩, ⟨.polynomial 17, [66, 40, 0, 43, 36], ⟨168, true, (167001/1000000)⟩⟩, ⟨.polynomial 18, [11, 0, 57, 7, 18], ⟨468, true, (142387/1000000)⟩⟩, ⟨.polynomial 19, [12, 45, 3, 8, 19], ⟨469, true, (250297/1000000)⟩⟩, ⟨.polynomial 20, [13, 43, 59, 0, 28], ⟨369, true, (49481/250000)⟩⟩, ⟨.polynomial 21, [63, 47, 0, 8, 18], ⟨136, true, (77557/250000)⟩⟩, ⟨.polynomial 21, [64, 48, 1, 9, 22], ⟨569, true, (284311/1000000)⟩⟩]
def state2 : List Endpoint := [⟨569, true, (284311/1000000)⟩, ⟨136, true, (77557/250000)⟩, ⟨369, true, (49481/250000)⟩, ⟨469, true, (250297/1000000)⟩, ⟨468, true, (142387/1000000)⟩, ⟨168, true, (167001/1000000)⟩, ⟨268, true, (28883/125000)⟩, ⟨369, true, (84227/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [65, 46, 62, 0, 14], ⟨568, true, (17897/125000)⟩⟩, ⟨.polynomial 23, [2, 47, 63, 50, 12], ⟨369, true, (213541/1000000)⟩⟩, ⟨.polynomial 24, [14, 49, 5, 53, 26], ⟨467, true, (9207/50000)⟩⟩, ⟨.polynomial 25, [15, 49, 7, 52, 14], ⟨469, true, (7139/25000)⟩⟩, ⟨.polynomial 26, [14, 50, 3, 53, 15], ⟨569, true, (61209/200000)⟩⟩, ⟨.polynomial 26, [15, 51, 4, 54, 25], ⟨168, true, (225437/1000000)⟩⟩, ⟨.polynomial 27, [79, 0, 77, 68, 49], ⟨138, true, (203723/1000000)⟩⟩, ⟨.polynomial 28, [0, 53, 69, 15, 18], ⟨389, true, (95769/500000)⟩⟩]
def state3 : List Endpoint := [⟨389, true, (95769/500000)⟩, ⟨138, true, (203723/1000000)⟩, ⟨168, true, (225437/1000000)⟩, ⟨569, true, (61209/200000)⟩, ⟨469, true, (7139/25000)⟩, ⟨467, true, (9207/50000)⟩, ⟨369, true, (213541/1000000)⟩, ⟨568, true, (17897/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨389, true, (95769/500000)⟩, ⟨138, true, (203723/1000000)⟩, ⟨168, true, (225437/1000000)⟩, ⟨569, true, (61209/200000)⟩, ⟨469, true, (7139/25000)⟩, ⟨467, true, (9207/50000)⟩, ⟨369, true, (213541/1000000)⟩, ⟨568, true, (17897/125000)⟩, ⟨178, true, (81191/500000)⟩, ⟨168, false, (32077/125000)⟩, ⟨146, true, (36079/100000)⟩, ⟨137, true, (54859/250000)⟩, ⟨369, false, (245081/1000000)⟩, ⟨358, true, (25457/200000)⟩, ⟨679, false, (12263/100000)⟩, ⟨569, false, (348373/1000000)⟩, ⟨467, false, (66183/250000)⟩, ⟨137, false, (13707/50000)⟩, ⟨136, false, (380129/1000000)⟩, ⟨169, false, (154314508259/500000000000)⟩, ⟨159, false, (11152718423/100000000000)⟩, ⟨158, false, (78738357257/100000000000)⟩, ⟨156, false, (521953095581/1000000000000)⟩, ⟨489, false, (268899214861/500000000000)⟩, ⟨478, false, (102375779107/200000000000)⟩, ⟨468, false, (35098216259/200000000000)⟩, ⟨149, false, (92029/500000)⟩, ⟨148, false, (144427/200000)⟩, ⟨139, false, (9202798119/20000000000)⟩, ⟨359, false, (121187/200000)⟩, ⟨135, false, (174483/200000)⟩, ⟨349, false, (324594011389/500000000000)⟩, ⟨134, false, (846519/1000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨148, true, (347/500)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (153481/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (407971/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (407971/500000)⟩, ⟨345, true, (25517/200000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 17, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 46, 47, 49, 54, 56, 57, 59, 61, 63, 64, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [6, 34, 44, 35, 14], ⟨139, true, (93383/250000)⟩⟩, ⟨.polynomial 29, [7, 35, 45, 36, 29], ⟨679, true, (24887/250000)⟩⟩, ⟨.polynomial 30, [1, 35, 2, 37, 14], ⟨189, true, (359789/1000000)⟩⟩, ⟨.polynomial 31, [43, 38, 7, 40, 18], ⟨149, true, (18839/125000)⟩⟩, ⟨.polynomial 32, [14, 17, 6, 54, 42, 50, 34], ⟨468, true, (39897/250000)⟩⟩, ⟨.polynomial 33, [38, 52, 2, 51, 40, 18, 34], ⟨168, true, (239061/1000000)⟩⟩, ⟨.polynomial 33, [39, 53, 3, 52, 41, 19, 15], ⟨359, true, (564483/1000000)⟩⟩, ⟨.polynomial 34, [31, 25, 12, 8, 2, 18, 56], ⟨678, false, (149579/1000000)⟩⟩]
def state4 : List Endpoint := [⟨678, false, (149579/1000000)⟩, ⟨359, true, (564483/1000000)⟩, ⟨168, true, (239061/1000000)⟩, ⟨468, true, (39897/250000)⟩, ⟨149, true, (18839/125000)⟩, ⟨189, true, (359789/1000000)⟩, ⟨679, true, (24887/250000)⟩, ⟨139, true, (93383/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 35, [31, 26, 41, 57, 12, 9, 3], ⟨139, false, (22049/50000)⟩⟩, ⟨.polynomial 35, [4, 8, 42, 58, 13, 10, 27], ⟨489, true, (254741/500000)⟩⟩, ⟨.polynomial 35, [5, 9, 43, 59, 14, 11, 33], ⟨136, true, (180057/500000)⟩⟩, ⟨.polynomial 35, [34, 29, 6, 10, 44, 60, 12], ⟨469, false, (84599/250000)⟩⟩, ⟨.polynomial 36, [19, 11, 45, 59, 15, 13, 30], ⟨589, true, (504333/1000000)⟩⟩, ⟨.polynomial 37, [56, 58, 51, 59, 54, 2, 34], ⟨346, true, (17829/125000)⟩⟩, ⟨.polynomial 38, [38, 32, 53, 59, 22, 0, 52], ⟨367, false, (11727/50000)⟩⟩, ⟨.polynomial 39, [58, 15, 53, 8, 56, 14, 36], ⟨349, true, (578989/1000000)⟩⟩]
def state5 : List Endpoint := [⟨349, true, (578989/1000000)⟩, ⟨367, false, (11727/50000)⟩, ⟨346, true, (17829/125000)⟩, ⟨589, true, (504333/1000000)⟩, ⟨469, false, (84599/250000)⟩, ⟨136, true, (180057/500000)⟩, ⟨489, true, (254741/500000)⟩, ⟨139, false, (22049/50000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 40, [26, 60, 52, 0, 55, 22, 7], ⟨467, true, (60807/250000)⟩⟩, ⟨.polynomial 40, [27, 61, 53, 1, 56, 23, 33], ⟨139, true, (405159/1000000)⟩⟩, ⟨.polynomial 41, [54, 58, 16, 61, 52, 60, 37], ⟨457, true, (105553/1000000)⟩⟩, ⟨.polynomial 42, [64, 15, 52, 68, 19, 29, 46], ⟨369, true, (44037/200000)⟩⟩, ⟨.polynomial 43, [67, 3, 9, 1, 66, 59, 42], ⟨347, true, (23481/50000)⟩⟩, ⟨.polynomial 44, [58, 0, 3, 2, 14, 60, 51], ⟨479, true, (19907/125000)⟩⟩, ⟨.polynomial 45, [68, 0, 2, 3, 15, 5, 37], ⟨347, true, (25167/50000)⟩⟩, ⟨.polynomial 46, [17, 0, 68, 62, 24, 6, 41], ⟨478, true, (469653/1000000)⟩⟩]
def state6 : List Endpoint := [⟨478, true, (469653/1000000)⟩, ⟨347, true, (25167/50000)⟩, ⟨479, true, (19907/125000)⟩, ⟨347, true, (23481/50000)⟩, ⟨369, true, (44037/200000)⟩, ⟨457, true, (105553/1000000)⟩, ⟨139, true, (405159/1000000)⟩, ⟨467, true, (60807/250000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 47, [21, 5, 11, 63, 61, 0, 45], ⟨479, true, (163271/1000000)⟩⟩, ⟨.polynomial 48, [61, 15, 19, 0, 17, 51, 13], ⟨178, true, (43501/250000)⟩⟩, ⟨.polynomial 49, [75, 13, 22, 39, 8, 67, 47], ⟨349, true, (594843/1000000)⟩⟩, ⟨.polynomial 50, [66, 20, 38, 67, 4, 64, 59], ⟨579, true, (7071/50000)⟩⟩, ⟨.polynomial 51, [17, 0, 64, 21, 13, 48, 43], ⟨137, true, (6931/31250)⟩⟩, ⟨.polynomial 52, [68, 16, 3, 69, 5, 66, 56], ⟨579, true, (147843/1000000)⟩⟩, ⟨.polynomial 53, [66, 17, 24, 0, 22, 50, 45], ⟨178, true, (188201/1000000)⟩⟩, ⟨.polynomial 54, [81, 65, 71, 2, 24, 70, 62], ⟨157, true, (26183/200000)⟩⟩]
def state7 : List Endpoint := [⟨157, true, (26183/200000)⟩, ⟨178, true, (188201/1000000)⟩, ⟨579, true, (147843/1000000)⟩, ⟨137, true, (6931/31250)⟩, ⟨579, true, (7071/50000)⟩, ⟨349, true, (594843/1000000)⟩, ⟨178, true, (43501/250000)⟩, ⟨479, true, (163271/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨157, true, (26183/200000)⟩, ⟨178, true, (188201/1000000)⟩, ⟨349, true, (594843/1000000)⟩, ⟨369, true, (44037/200000)⟩, ⟨367, false, (11727/50000)⟩, ⟨346, true, (17829/125000)⟩, ⟨589, true, (504333/1000000)⟩, ⟨469, false, (84599/250000)⟩, ⟨489, true, (254741/500000)⟩, ⟨359, true, (564483/1000000)⟩, ⟨168, true, (239061/1000000)⟩, ⟨679, true, (24887/250000)⟩, ⟨389, true, (95769/500000)⟩, ⟨138, true, (203723/1000000)⟩, ⟨146, true, (36079/100000)⟩, ⟨358, true, (25457/200000)⟩, ⟨569, false, (348373/1000000)⟩, ⟨137, false, (13707/50000)⟩, ⟨136, false, (380129/1000000)⟩, ⟨468, false, (35098216259/200000000000)⟩, ⟨689, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (407971/500000)⟩, ⟨345, true, (25517/200000)⟩]
theorem retainChecked8 : references state7 [0, 1, 5, 12, 17, 18, 19, 20, 22, 25, 26, 30, 32, 33, 42, 45, 47, 49, 50, 57, 65, 66, 68, 71, 72, 74, 76, 77, 78, 80, 81, 82] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 55, [19, 17, 27, 23, 29, 22, 5], ⟨178, false, (216019/1000000)⟩⟩, ⟨.polynomial 55, [6, 2, 28, 24, 30, 23, 18], ⟨468, true, (80509/500000)⟩⟩, ⟨.polynomial 56, [7, 23, 5, 25, 4, 24, 9], ⟨137, true, (263189/1000000)⟩⟩, ⟨.polynomial 57, [31, 4, 30, 3, 18, 25, 20], ⟨568, true, (75719/500000)⟩⟩, ⟨.polynomial 58, [32, 25, 7, 4, 13, 26, 21], ⟨569, true, (65639/200000)⟩⟩, ⟨.polynomial 59, [32, 26, 25, 2, 17, 27, 4], ⟨369, true, (117903/500000)⟩⟩, ⟨.polynomial 60, [31, 27, 1, 29, 30, 28, 13], ⟨157, true, (70657/500000)⟩⟩, ⟨.polynomial 61, [14, 6, 5, 28, 27, 30, 29], ⟨489, false, (133001/250000)⟩⟩]
def state8 : List Endpoint := [⟨489, false, (133001/250000)⟩, ⟨157, true, (70657/500000)⟩, ⟨369, true, (117903/500000)⟩, ⟨569, true, (65639/200000)⟩, ⟨568, true, (75719/500000)⟩, ⟨137, true, (263189/1000000)⟩, ⟨468, true, (80509/500000)⟩, ⟨178, false, (216019/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 62, [24, 7, 4, 29, 28, 1, 30], ⟨589, false, (129111/250000)⟩⟩, ⟨.polynomial 62, [5, 30, 29, 2, 15, 31, 25], ⟨178, true, (106393/500000)⟩⟩, ⟨.polynomial 63, [21, 23, 36, 20, 4, 0, 14], ⟨189, true, (79039/200000)⟩⟩, ⟨.polynomial 64, [42, 31, 36, 23, 39, 19, 2], ⟨346, true, (149213/1000000)⟩⟩, ⟨.polynomial 65, [30, 4, 26, 24, 0, 1, 32], ⟨134, false, (797387/1000000)⟩⟩]
def state9 : List Endpoint := [⟨134, false, (797387/1000000)⟩, ⟨346, true, (149213/1000000)⟩, ⟨189, true, (79039/200000)⟩, ⟨178, true, (106393/500000)⟩, ⟨589, false, (129111/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hAEP hAQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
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
  exact false_of_endpoints (index := areaIndex (3,4,1))
    (l := 43) (u := 0) (low := (407971/500000)) (high := (797387/1000000))
    hstate9 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds true (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAQS : OrientHolds true (Bracket.eval W (0,7,9))) : False := by
  have hbox := Stage0.phaseOne_box p hc hEHQ hAFP hAFQ hAEP hAQS
  exact Stage1.excluded p hc hbox hEHQ hAFP hAFQ hAEP hAQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_SH.Rpmpmp
