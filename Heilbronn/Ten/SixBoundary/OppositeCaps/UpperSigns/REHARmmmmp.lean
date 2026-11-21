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

/-! The scalar contradiction of the RE/HA route rmmmmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmmp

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

namespace Stage0

def facts : List SFact := [Bracket.fact (2,5,6) false, Bracket.fact (2,4,6) false, Bracket.fact (9,2,6) true, Bracket.fact (8,9,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,4) false, Bracket.fact (7,9,0) true, Bracket.fact (6,9,0) true, Bracket.fact (7,4,2) false, Bracket.fact (7,8,5) true, Bracket.fact (7,2,1) false, Bracket.fact (3,7,5) false, Bracket.fact (6,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (6,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩
  let tb8 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,7,5) false) :: (Bracket.fact (6,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (6,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb0
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central false, .hull 5, false, true⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central false, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 5, .central true, .hull 4, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨5, .hull 6, .central true, .hull 4, false, true⟩]) ht0 (by rfl)
  let tb13 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,4) false) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,4,2) false) :: tb8
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨1, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central false, .hull 5, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central false, .hull 2, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht8 (by rfl)
  have hf13 : SFact.Holds W (Bracket.fact (8,9,7) true) := by
    apply Bracket.fact_intro (8,9,7) true
    exact p.entry_cap_outside (k := 3) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb14 := (Bracket.fact (8,9,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (9,2,6) true) := by
    apply Bracket.fact_intro (9,2,6) true
    exact p.exit_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (9,2,6) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (4,0,7)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (0,2,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb16 := (Bracket.fact (2,4,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht16 (by decide), Bracket.read_sound (b := (0,2,7)) (sg := true) ht16 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (0,2,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,5,6) false
    exact h
  let tb17 := (Bracket.fact (2,5,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  exact ht17

def seeds : List Endpoint := [⟨458, false, (27134527/55220000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨468, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨16, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨14, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨38, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨27, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  have hbox := p.coarseBox_holds (p.upper_in_radial_octagon 0 p.upperP) (p.upper_in_radial_octagon 1 p.upperQ)
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (27134527/55220000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((27134527/55220000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) coarseBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,4,1) 6
def clause : Clause := [[(1,[134]), (-1,[346]), (-1,[146]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,2,3,4,1⟩
def clause : Clause := [[(-1,[23, 14]), (1,[24, 13]), (-1,[12, 34])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [[(-1,[23, 48]), (-1,[24, 38]), (1,[28, 34])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,2,4,1,8⟩
def clause : Clause := [[(1,[24, 18]), (-1,[12, 48]), (-1,[28, 14])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [[(1,[46, 78]), (-1,[47, 68]), (-1,[48, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (-1,[13, 346]), (1,[36, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,3,1,6⟩
def clause : Clause := [[(1,[34, 146]), (-1,[14, 346]), (-1,[46, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,3,6,8⟩
def clause : Clause := [[(1,[34, 468]), (-1,[46, 348]), (-1,[48, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,4,7,8⟩
def clause : Clause := [[(-1,[46, 678]), (-1,[67, 468]), (1,[68, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (1,[68, 478]), (-1,[78, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 8 2 4 5 7
def clause : Clause := [[(-1,[245, 78]), (-1,[457, 28]), (-1,[257, 48]), (1,[247, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 1 7 0 3 4 6
def clause : Clause := [[(-1,[34, 167]), (-1,[346, 17]), (-1,[46, 137]), (1,[36, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [[(-1,[34, 678]), (-1,[348, 67]), (1,[48, 367]), (-1,[38, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (3,4,1,6)
def clause : Clause := [[(1,[134]), (-1,[136]), (-1,[346]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(-1,[346]), (-1,[367]), (1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(1,[136]), (-1,[367]), (-1,[137]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (1,[478]), (-1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (1,0,2,3,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (0,1,5,4,6) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C30

namespace C31
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (0,4,6) 7
def clause : Clause := [[(1,[46]), (-1,[47]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.fan (2,3,4) 6
def clause : Clause := [[(1,[234]), (-1,[236]), (-1,[346]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.fan (2,1,6) 7
def clause : Clause := [[(1,[126]), (-1,[127]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,2,4,1,6⟩
def clause : Clause := [[(-1,[234, 136]), (-1,[123, 346]), (1,[236, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨4,0,2,3,8⟩
def clause : Clause := [[(-1,[24, 348]), (1,[34, 248]), (-1,[48, 234])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨1,2,3,6,7⟩
def clause : Clause := [[(-1,[123, 167]), (-1,[126, 137]), (1,[127, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(-1,[47, 167]), (1,[17, 467]), (-1,[67, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 7 3 4 1 6
def clause : Clause := [[(-1,[134, 67]), (1,[146, 37]), (-1,[136, 47]), (-1,[346, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 3 1 2 4 5 7
def clause : Clause := [[(-1,[245, 137]), (-1,[457, 123]), (-1,[257, 134]), (1,[247, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 6 7 0 2 4 8
def clause : Clause := [[(-1,[24, 678]), (-1,[248, 67]), (1,[48, 267]), (-1,[28, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 8 0 2 3 4
def clause : Clause := [[(-1,[23, 468]), (-1,[234, 68]), (1,[34, 268]), (-1,[24, 368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,1,6,7)
def clause : Clause := [[(1,[16]), (-1,[67]), (-1,[17]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(1,[126]), (-1,[267]), (-1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (8,7,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨0,4,5,6,7⟩
def clause : Clause := [[(-1,[45, 67]), (1,[46, 57]), (-1,[47, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.plucker ⟨1,0,2,3,6⟩
def clause : Clause := [[(-1,[12, 136]), (1,[13, 126]), (-1,[16, 123])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨7,0,3,1,6⟩
def clause : Clause := [[(-1,[37, 167]), (1,[17, 367]), (-1,[67, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (-1,[134, 257]), (1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.supportPent (7,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨1,2,3,4,7⟩
def clause : Clause := [[(-1,[123, 147]), (-1,[124, 137]), (1,[127, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨6,0,3,4,1⟩
def clause : Clause := [[(1,[36, 146]), (-1,[46, 136]), (-1,[16, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,7,8) 6
def clause : Clause := [[(1,[478]), (-1,[467]), (-1,[678]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (-1,[467, 123]), (1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause]
theorem clauses_hold (p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,0,2,3,6) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,5,4,6) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by simpa [C29.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C30.terms (by
      have h := p.upper_area.1
      norm_num [C30.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 51, 31], ⟨36, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [10, 43, 20], ⟨46, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [11, 53, 21], ⟨68, false, (380989/1000000)⟩⟩, ⟨.polynomial 2, [12, 53, 44], ⟨478, false, (566989/1000000)⟩⟩, ⟨.polynomial 3, [6, 35, 31], ⟨146, false, (100899/200000)⟩⟩, ⟨.polynomial 4, [64, 57, 62, 60, 20], ⟨13, true, (106073/1000000)⟩⟩, ⟨.polynomial 5, [65, 55, 64, 60, 19], ⟨28, true, (107811/1000000)⟩⟩, ⟨.polynomial 6, [64, 56, 0, 59, 22], ⟨18, true, (10807/100000)⟩⟩]
def state0 : List Endpoint := [⟨18, true, (10807/100000)⟩, ⟨28, true, (107811/1000000)⟩, ⟨13, true, (106073/1000000)⟩, ⟨146, false, (100899/200000)⟩, ⟨478, false, (566989/1000000)⟩, ⟨68, false, (380989/1000000)⟩, ⟨46, false, (566989/1000000)⟩, ⟨36, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [61, 0, 57, 56, 16], ⟨14, true, (46723/500000)⟩⟩, ⟨.polynomial 8, [59, 51, 58, 52, 7], ⟨78, true, (129087/1000000)⟩⟩, ⟨.polynomial 9, [65, 37, 4, 41, 12], ⟨36, true, (58041/250000)⟩⟩, ⟨.polynomial 10, [2, 42, 62, 43, 24], ⟨146, true, (48209/200000)⟩⟩, ⟨.polynomial 11, [63, 42, 61, 43, 25], ⟨468, true, (107811/1000000)⟩⟩, ⟨.polynomial 12, [64, 29, 56, 0, 10], ⟨467, true, (94421/1000000)⟩⟩, ⟨.polynomial 13, [51, 41, 49, 45, 9], ⟨236, true, (102863/1000000)⟩⟩, ⟨.polynomial 14, [8, 45, 64, 55, 19], ⟨38, true, (14123/125000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (14123/125000)⟩, ⟨236, true, (102863/1000000)⟩, ⟨467, true, (94421/1000000)⟩, ⟨468, true, (107811/1000000)⟩, ⟨146, true, (48209/200000)⟩, ⟨36, true, (58041/250000)⟩, ⟨78, true, (129087/1000000)⟩, ⟨14, true, (46723/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [65, 32, 6, 3, 12], ⟨68, true, (69189/500000)⟩⟩, ⟨.polynomial 16, [56, 7, 39, 10, 53, 66, 25], ⟨247, true, (54369/500000)⟩⟩, ⟨.polynomial 17, [73, 35, 49, 62, 69, 44, 17], ⟨147, true, (212137/1000000)⟩⟩, ⟨.polynomial 18, [74, 35, 49, 62, 3, 5, 28], ⟨367, true, (13921/125000)⟩⟩, ⟨.polynomial 19, [76, 70, 2], ⟨24, true, (147369/500000)⟩⟩, ⟨.polynomial 20, [71, 64, 7], ⟨46, true, (280421/1000000)⟩⟩, ⟨.polynomial 21, [31, 5, 9], ⟨46, false, (1267/2500)⟩⟩, ⟨.polynomial 22, [8, 60, 54], ⟨234, true, (288863/1000000)⟩⟩]
def state2 : List Endpoint := [⟨234, true, (288863/1000000)⟩, ⟨46, false, (1267/2500)⟩, ⟨46, true, (280421/1000000)⟩, ⟨24, true, (147369/500000)⟩, ⟨367, true, (13921/125000)⟩, ⟨147, true, (212137/1000000)⟩, ⟨247, true, (54369/500000)⟩, ⟨68, true, (69189/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [26, 55, 12], ⟨136, false, (10849/20000)⟩⟩, ⟨.polynomial 24, [56, 5, 11], ⟨347, true, (298789/1000000)⟩⟩, ⟨.polynomial 25, [52, 6, 43], ⟨136, true, (37171/125000)⟩⟩, ⟨.polynomial 26, [13, 14, 43], ⟨478, true, (4613/15625)⟩⟩, ⟨.polynomial 27, [73, 3], ⟨13, true, (131059/1000000)⟩⟩, ⟨.polynomial 28, [74, 6], ⟨14, true, (140781/1000000)⟩⟩, ⟨.polynomial 29, [6], ⟨123, true, (288863/1000000)⟩⟩, ⟨.polynomial 30, [63], ⟨145, false, (153/500)⟩⟩]
def state3 : List Endpoint := [⟨145, false, (153/500)⟩, ⟨123, true, (288863/1000000)⟩, ⟨14, true, (140781/1000000)⟩, ⟨13, true, (131059/1000000)⟩, ⟨478, true, (4613/15625)⟩, ⟨136, true, (37171/125000)⟩, ⟨347, true, (298789/1000000)⟩, ⟨136, false, (10849/20000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,6, true⟩, [46, 68, 79, 88, 10, 69, 55], ⟨467, true, (118261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,3, true⟩, [46, 64, 11, 22, 46], ⟨36, false, (465909/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [47, 65, 12, 23, 45, 44], ⟨16, false, (127697/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [48, 66, 13, 24, 6, 37], ⟨136, false, (472017/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [49, 67, 14, 25, 6, 68], ⟨146, true, (49493/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,8, true⟩, [50, 68, 15, 26, 86, 67], ⟨468, true, (1687/15625)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [15, 5, 81, 88, 87, 21], ⟨78, true, (19093/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 2,3, false⟩, [48, 11, 0, 89, 98, 15, 79], ⟨237, true, (13273/100000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (13273/100000)⟩, ⟨78, true, (19093/125000)⟩, ⟨468, true, (1687/15625)⟩, ⟨146, true, (49493/200000)⟩, ⟨136, false, (472017/1000000)⟩, ⟨16, false, (127697/200000)⟩, ⟨36, false, (465909/1000000)⟩, ⟨467, true, (118261/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨237, true, (13273/100000)⟩, ⟨78, true, (19093/125000)⟩, ⟨468, true, (1687/15625)⟩, ⟨146, true, (49493/200000)⟩, ⟨136, false, (472017/1000000)⟩, ⟨16, false, (127697/200000)⟩, ⟨36, false, (465909/1000000)⟩, ⟨467, true, (118261/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨123, true, (288863/1000000)⟩, ⟨14, true, (140781/1000000)⟩, ⟨13, true, (131059/1000000)⟩, ⟨478, true, (4613/15625)⟩, ⟨136, true, (37171/125000)⟩, ⟨347, true, (298789/1000000)⟩, ⟨234, true, (288863/1000000)⟩, ⟨24, true, (147369/500000)⟩, ⟨147, true, (212137/1000000)⟩, ⟨247, true, (54369/500000)⟩, ⟨38, true, (14123/125000)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (23343/55000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 21, 22, 24, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 56, 57, 58, 60, 61, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 83, 84, 86, 87, 88, 89, 90, 93, 95, 97, 99] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [28, 12, 1, 61, 28], ⟨478, false, (101449/200000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [6, 36, 56, 57, 63, 41, 40], ⟨457, true, (1073/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [24, 5, 15, 48, 65, 13], ⟨36, true, (249359/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [25, 6, 16, 49, 35, 13], ⟨46, false, (450577/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [26, 7, 17, 50, 26], ⟨146, false, (486127/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [27, 22, 47, 19, 70, 21, 69], ⟨27, true, (22881/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [28, 23, 48, 20, 15, 58], ⟨127, true, (22989/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [6, 41, 9, 14, 67, 8], ⟨68, true, (19969/125000)⟩⟩]
def state5 : List Endpoint := [⟨68, true, (19969/125000)⟩, ⟨127, true, (22989/200000)⟩, ⟨27, true, (22881/200000)⟩, ⟨146, false, (486127/1000000)⟩, ⟨46, false, (450577/1000000)⟩, ⟨36, true, (249359/1000000)⟩, ⟨457, true, (1073/10000)⟩, ⟨478, false, (101449/200000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [7, 42, 10, 15, 23, 8, 62], ⟨236, true, (68683/500000)⟩⟩, ⟨.polynomial 31, [3, 70, 27], ⟨24, true, (316143/1000000)⟩⟩, ⟨.polynomial 32, [71, 65, 17], ⟨46, true, (304261/1000000)⟩⟩, ⟨.polynomial 32, [7, 72, 66], ⟨467, false, (264577/1000000)⟩⟩, ⟨.polynomial 33, [3, 63, 58], ⟨234, true, (161683/500000)⟩⟩, ⟨.polynomial 34, [6, 62, 48], ⟨126, true, (60189/200000)⟩⟩, ⟨.polynomial 5, [79, 74, 4, 33, 46], ⟨28, true, (119453/1000000)⟩⟩, ⟨.polynomial 8, [76, 7, 75, 70, 11], ⟨78, true, (22027/125000)⟩⟩]
def state6 : List Endpoint := [⟨78, true, (22027/125000)⟩, ⟨28, true, (119453/1000000)⟩, ⟨126, true, (60189/200000)⟩, ⟨234, true, (161683/500000)⟩, ⟨467, false, (264577/1000000)⟩, ⟨46, true, (304261/1000000)⟩, ⟨24, true, (316143/1000000)⟩, ⟨236, true, (68683/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [3, 29, 25, 62, 38], ⟨236, true, (70179/500000)⟩⟩, ⟨.polynomial 36, [7, 62, 77, 4, 49], ⟨248, true, (75601/250000)⟩⟩, ⟨.polynomial 11, [7, 63, 78, 64, 50], ⟨468, true, (11061/100000)⟩⟩, ⟨.polynomial 37, [67, 55, 63, 57, 27], ⟨359, true, (6661/40000)⟩⟩, ⟨.polynomial 38, [29, 55, 6, 62, 24], ⟨127, true, (116207/1000000)⟩⟩, ⟨.polynomial 39, [82, 56, 76, 38, 9], ⟨17, true, (107257/1000000)⟩⟩, ⟨.polynomial 14, [7, 67, 82, 76, 46], ⟨38, true, (1791/15625)⟩⟩, ⟨.polynomial 15, [83, 57, 7, 4, 22], ⟨68, true, (82833/500000)⟩⟩]
def state7 : List Endpoint := [⟨68, true, (82833/500000)⟩, ⟨38, true, (1791/15625)⟩, ⟨17, true, (107257/1000000)⟩, ⟨127, true, (116207/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨468, true, (11061/100000)⟩, ⟨248, true, (75601/250000)⟩, ⟨236, true, (70179/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 40, [71, 79, 37, 85, 70, 2, 19], ⟨37, true, (8407/40000)⟩⟩, ⟨.polynomial 41, [78, 67, 23, 34, 75, 72, 46], ⟨247, true, (63023/500000)⟩⟩, ⟨.polynomial 17, [89, 61, 72, 4, 15, 68, 32], ⟨147, true, (3448/15625)⟩⟩, ⟨.polynomial 42, [17, 61, 9, 82, 12, 34, 55], ⟨267, true, (23789/250000)⟩⟩, ⟨.polynomial 18, [91, 62, 73, 83, 5, 35, 56], ⟨367, true, (115203/1000000)⟩⟩, ⟨.polynomial 43, [94, 10, 16, 5, 19, 70, 61], ⟨268, true, (111111/1000000)⟩⟩, ⟨.polynomial 19, [24, 91, 4], ⟨24, true, (333451/1000000)⟩⟩, ⟨.polynomial 44, [63, 20, 77], ⟨36, false, (442069/1000000)⟩⟩]
def state8 : List Endpoint := [⟨36, false, (442069/1000000)⟩, ⟨24, true, (333451/1000000)⟩, ⟨268, true, (111111/1000000)⟩, ⟨367, true, (115203/1000000)⟩, ⟨267, true, (23789/250000)⟩, ⟨147, true, (3448/15625)⟩, ⟨247, true, (63023/500000)⟩, ⟨37, true, (8407/40000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨36, false, (442069/1000000)⟩, ⟨24, true, (333451/1000000)⟩, ⟨268, true, (111111/1000000)⟩, ⟨367, true, (115203/1000000)⟩, ⟨267, true, (23789/250000)⟩, ⟨147, true, (3448/15625)⟩, ⟨247, true, (63023/500000)⟩, ⟨37, true, (8407/40000)⟩, ⟨68, true, (82833/500000)⟩, ⟨38, true, (1791/15625)⟩, ⟨17, true, (107257/1000000)⟩, ⟨127, true, (116207/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨468, true, (11061/100000)⟩, ⟨236, true, (70179/500000)⟩, ⟨46, true, (304261/1000000)⟩, ⟨27, true, (22881/200000)⟩, ⟨46, false, (450577/1000000)⟩, ⟨36, true, (249359/1000000)⟩, ⟨136, false, (472017/1000000)⟩, ⟨467, true, (118261/1000000)⟩, ⟨145, false, (153/500)⟩, ⟨458, false, (27134527/55220000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (23343/55000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨15, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 21, 26, 28, 29, 36, 39, 40, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 45, [10, 55, 37], ⟨16, true, (293257/1000000)⟩⟩, ⟨.polynomial 22, [15, 53, 49], ⟨234, true, (163179/500000)⟩⟩, ⟨.polynomial 46, [13, 6, 39], ⟨126, true, (304363/1000000)⟩⟩, ⟨.polynomial 24, [51, 6, 23], ⟨347, true, (5101/15625)⟩⟩, ⟨.polynomial 25, [48, 7, 41], ⟨136, true, (301203/1000000)⟩⟩, ⟨.polynomial 26, [25, 18, 41], ⟨478, true, (321871/1000000)⟩⟩, ⟨.polynomial 27, [5, 25], ⟨13, true, (78973/500000)⟩⟩, ⟨.polynomial 28, [6, 24], ⟨14, true, (41023/250000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (41023/250000)⟩, ⟨13, true, (78973/500000)⟩, ⟨478, true, (321871/1000000)⟩, ⟨136, true, (301203/1000000)⟩, ⟨347, true, (5101/15625)⟩, ⟨126, true, (304363/1000000)⟩, ⟨234, true, (163179/500000)⟩, ⟨16, true, (293257/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 47, [2, 30], ⟨578, true, (83631/500000)⟩⟩, ⟨.polynomial 29, [7], ⟨123, true, (163179/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,6, true⟩, [45, 61, 67, 26, 25, 62, 51], ⟨467, true, (60737/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [45, 59, 26, 29, 43, 42], ⟨16, false, (635843/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [46, 60, 27, 30, 75, 40, 39], ⟨126, false, (172647/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [47, 61, 28, 31, 6, 37], ⟨136, false, (222071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [48, 62, 29, 32, 6, 63], ⟨146, true, (843/3125)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,1, false⟩, [49, 11, 75, 22, 73, 61, 57], ⟨157, true, (1717/12500)⟩⟩]
def state10 : List Endpoint := [⟨157, true, (1717/12500)⟩, ⟨146, true, (843/3125)⟩, ⟨136, false, (222071/500000)⟩, ⟨126, false, (172647/250000)⟩, ⟨16, false, (635843/1000000)⟩, ⟨467, true, (60737/500000)⟩, ⟨123, true, (163179/500000)⟩, ⟨578, true, (83631/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [33, 5, 71, 76, 75, 24], ⟨78, true, (44359/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,6, true⟩, [34, 6, 72, 77, 17, 65], ⟨367, false, (120193/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [48, 12, 1, 78, 48], ⟨478, false, (482553/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [7, 56, 74, 29, 80, 61, 60], ⟨457, true, (107359/1000000)⟩⟩, ⟨.barycentric ⟨(2,8,4), 6, 5,7, false⟩, [46, 33, 22, 72, 71, 0, 11], ⟨567, true, (105881/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [45, 6, 16, 69, 83, 14], ⟨36, true, (15953/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [46, 7, 17, 70, 56, 14], ⟨46, false, (444431/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [47, 8, 18, 71, 47], ⟨146, false, (120573/250000)⟩⟩]
def state11 : List Endpoint := [⟨146, false, (120573/250000)⟩, ⟨46, false, (444431/1000000)⟩, ⟨36, true, (15953/62500)⟩, ⟨567, true, (105881/1000000)⟩, ⟨457, true, (107359/1000000)⟩, ⟨478, false, (482553/1000000)⟩, ⟨367, false, (120193/500000)⟩, ⟨78, true, (44359/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [48, 29, 68, 20, 88, 25, 87], ⟨27, true, (7407/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [49, 30, 69, 21, 23, 15], ⟨237, true, (31237/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [50, 31, 70, 22, 51, 47], ⟨457, false, (4141/10000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 2,1, true⟩, [13, 64, 30, 71, 17, 24], ⟨127, true, (33017/250000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [9, 64, 41, 17, 87, 11], ⟨68, true, (87211/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [10, 65, 42, 18, 27, 3, 83], ⟨236, true, (152457/1000000)⟩⟩, ⟨.polynomial 31, [5, 90, 36], ⟨24, true, (168779/500000)⟩⟩, ⟨.polynomial 32, [91, 86, 20], ⟨46, true, (153737/500000)⟩⟩]
def state12 : List Endpoint := [⟨46, true, (153737/500000)⟩, ⟨24, true, (168779/500000)⟩, ⟨236, true, (152457/1000000)⟩, ⟨68, true, (87211/500000)⟩, ⟨127, true, (33017/250000)⟩, ⟨457, false, (4141/10000)⟩, ⟨237, true, (31237/200000)⟩, ⟨27, true, (7407/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 48, [89, 87, 11], ⟨56, true, (291881/1000000)⟩⟩, ⟨.polynomial 33, [3, 85, 81], ⟨234, true, (338457/1000000)⟩⟩, ⟨.polynomial 34, [6, 38, 71], ⟨126, true, (10007/31250)⟩⟩, ⟨.polynomial 5, [99, 94, 4, 44, 69], ⟨28, true, (30749/250000)⟩⟩, ⟨.polynomial 49, [97, 91, 96, 3, 13], ⟨57, true, (94699/1000000)⟩⟩, ⟨.polynomial 8, [97, 8, 96, 92, 14], ⟨78, true, (90861/500000)⟩⟩, ⟨.polynomial 11, [6, 85, 97, 86, 72], ⟨468, true, (55483/500000)⟩⟩, ⟨.polynomial 50, [102, 34, 38, 29, 26], ⟨13, true, (179149/1000000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (179149/1000000)⟩, ⟨468, true, (55483/500000)⟩, ⟨78, true, (90861/500000)⟩, ⟨57, true, (94699/1000000)⟩, ⟨28, true, (30749/250000)⟩, ⟨126, true, (10007/31250)⟩, ⟨234, true, (338457/1000000)⟩, ⟨56, true, (291881/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨13, true, (179149/1000000)⟩, ⟨468, true, (55483/500000)⟩, ⟨78, true, (90861/500000)⟩, ⟨57, true, (94699/1000000)⟩, ⟨28, true, (30749/250000)⟩, ⟨126, true, (10007/31250)⟩, ⟨234, true, (338457/1000000)⟩, ⟨46, true, (153737/500000)⟩, ⟨236, true, (152457/1000000)⟩, ⟨457, false, (4141/10000)⟩, ⟨27, true, (7407/62500)⟩, ⟨146, false, (120573/250000)⟩, ⟨46, false, (444431/1000000)⟩, ⟨36, true, (15953/62500)⟩, ⟨567, true, (105881/1000000)⟩, ⟨457, true, (107359/1000000)⟩, ⟨478, false, (482553/1000000)⟩, ⟨367, false, (120193/500000)⟩, ⟨157, true, (1717/12500)⟩, ⟨136, false, (222071/500000)⟩, ⟨467, true, (60737/500000)⟩, ⟨123, true, (163179/500000)⟩, ⟨136, true, (301203/1000000)⟩, ⟨36, false, (442069/1000000)⟩, ⟨37, true, (8407/40000)⟩, ⟨359, true, (6661/40000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 10, 13, 15, 16, 17, 18, 19, 20, 21, 22, 24, 26, 29, 30, 35, 40, 47, 52, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101, 102, 103, 104] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [21, 41, 5, 48, 19], ⟨127, true, (135389/1000000)⟩⟩, ⟨.polynomial 51, [25, 42, 59, 49, 18], ⟨17, true, (117291/1000000)⟩⟩, ⟨.polynomial 14, [6, 52, 62, 59, 32], ⟨38, true, (115123/1000000)⟩⟩, ⟨.polynomial 15, [63, 43, 5, 4, 19], ⟨68, true, (175539/1000000)⟩⟩, ⟨.polynomial 40, [56, 62, 26, 65, 55, 2, 15], ⟨37, true, (214521/1000000)⟩⟩, ⟨.polynomial 41, [61, 53, 20, 26, 59, 57, 32], ⟨247, true, (65329/500000)⟩⟩, ⟨.polynomial 52, [12, 24, 58, 60, 27, 21, 37], ⟨357, true, (41663/250000)⟩⟩, ⟨.polynomial 17, [70, 48, 58, 5, 14, 55, 30], ⟨147, true, (235359/1000000)⟩⟩]
def state14 : List Endpoint := [⟨147, true, (235359/1000000)⟩, ⟨357, true, (41663/250000)⟩, ⟨247, true, (65329/500000)⟩, ⟨37, true, (214521/1000000)⟩, ⟨68, true, (175539/1000000)⟩, ⟨38, true, (115123/1000000)⟩, ⟨17, true, (117291/1000000)⟩, ⟨127, true, (135389/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 18, [71, 48, 58, 66, 5, 28, 42], ⟨367, true, (28943/250000)⟩⟩, ⟨.polynomial 19, [19, 70, 3], ⟨24, true, (34217/100000)⟩⟩, ⟨.polynomial 44, [48, 17, 61], ⟨36, false, (54857/125000)⟩⟩, ⟨.polynomial 53, [14, 69, 25], ⟨56, true, (14679/50000)⟩⟩, ⟨.polynomial 45, [10, 70, 53], ⟨16, true, (303291/1000000)⟩⟩, ⟨.polynomial 54, [7, 12, 5], ⟨124, true, (250703/500000)⟩⟩, ⟨.polynomial 24, [65, 5, 34], ⟨347, true, (165123/500000)⟩⟩, ⟨.polynomial 25, [63, 6, 56], ⟨136, true, (75443/250000)⟩⟩]
def state15 : List Endpoint := [⟨136, true, (75443/250000)⟩, ⟨347, true, (165123/500000)⟩, ⟨124, true, (250703/500000)⟩, ⟨16, true, (303291/1000000)⟩, ⟨56, true, (14679/50000)⟩, ⟨36, false, (54857/125000)⟩, ⟨24, true, (34217/100000)⟩, ⟨367, true, (28943/250000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [36, 17, 56], ⟨478, true, (1017/3125)⟩⟩, ⟨.polynomial 28, [4, 29], ⟨14, true, (171529/1000000)⟩⟩, ⟨.polynomial 55, [10, 27], ⟨157, true, (17511/125000)⟩⟩, ⟨.polynomial 29, [25], ⟨123, true, (338457/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,6, true⟩, [59, 74, 23, 30, 27, 75, 65], ⟨467, true, (121907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, false⟩, [59, 72, 28, 34, 57, 56], ⟨16, false, (635487/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [60, 73, 29, 35, 86, 54, 53], ⟨126, false, (689759/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [61, 74, 30, 36, 23, 51], ⟨136, false, (219219/500000)⟩⟩]
def state16 : List Endpoint := [⟨136, false, (219219/500000)⟩, ⟨126, false, (689759/1000000)⟩, ⟨16, false, (635487/1000000)⟩, ⟨467, true, (121907/1000000)⟩, ⟨123, true, (338457/1000000)⟩, ⟨157, true, (17511/125000)⟩, ⟨14, true, (171529/1000000)⟩, ⟨478, true, (1017/3125)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 4,1, false⟩, [62, 75, 31, 37, 6, 76], ⟨146, true, (6831/25000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,5, true⟩, [37, 4, 83, 86, 87, 13], ⟨57, true, (47527/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [38, 5, 84, 87, 86, 22], ⟨78, true, (45489/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,6, true⟩, [39, 6, 85, 88, 16, 78], ⟨367, false, (235729/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [62, 11, 1, 89, 62], ⟨478, false, (478033/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,1), 7, 4,5, false⟩, [7, 70, 87, 27, 91, 75, 74], ⟨457, true, (107367/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [63, 81, 85, 38, 84, 23, 0], ⟨567, true, (106697/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [59, 6, 15, 82, 94, 31], ⟨36, true, (64487/250000)⟩⟩]
def state17 : List Endpoint := [⟨36, true, (64487/250000)⟩, ⟨567, true, (106697/1000000)⟩, ⟨457, true, (107367/1000000)⟩, ⟨478, false, (478033/1000000)⟩, ⟨367, false, (235729/1000000)⟩, ⟨78, true, (45489/250000)⟩, ⟨57, true, (47527/500000)⟩, ⟨146, true, (6831/25000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨36, true, (64487/250000)⟩, ⟨567, true, (106697/1000000)⟩, ⟨478, false, (478033/1000000)⟩, ⟨367, false, (235729/1000000)⟩, ⟨78, true, (45489/250000)⟩, ⟨57, true, (47527/500000)⟩, ⟨146, true, (6831/25000)⟩, ⟨136, false, (219219/500000)⟩, ⟨126, false, (689759/1000000)⟩, ⟨467, true, (121907/1000000)⟩, ⟨123, true, (338457/1000000)⟩, ⟨157, true, (17511/125000)⟩, ⟨14, true, (171529/1000000)⟩, ⟨136, true, (75443/250000)⟩, ⟨347, true, (165123/500000)⟩, ⟨124, true, (250703/500000)⟩, ⟨16, true, (303291/1000000)⟩, ⟨36, false, (54857/125000)⟩, ⟨24, true, (34217/100000)⟩, ⟨367, true, (28943/250000)⟩, ⟨147, true, (235359/1000000)⟩, ⟨247, true, (65329/500000)⟩, ⟨37, true, (214521/1000000)⟩, ⟨38, true, (115123/1000000)⟩, ⟨468, true, (55483/500000)⟩, ⟨234, true, (338457/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27, 29, 33, 38, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [29, 6, 13, 50, 37, 12], ⟨46, false, (443097/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [30, 7, 14, 51, 30], ⟨146, false, (481723/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [31, 22, 49, 16, 66, 20, 65], ⟨27, true, (59719/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [32, 23, 50, 17, 28, 13], ⟨237, true, (32687/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [33, 24, 51, 18, 14, 19], ⟨127, true, (28817/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [34, 25, 52, 19, 35, 32], ⟨457, false, (412937/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [13, 46, 25, 53, 58, 51, 50], ⟨457, true, (53763/500000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [9, 46, 31, 16, 66, 11], ⟨68, true, (177253/1000000)⟩⟩]
def state18 : List Endpoint := [⟨68, true, (177253/1000000)⟩, ⟨457, true, (53763/500000)⟩, ⟨457, false, (412937/1000000)⟩, ⟨127, true, (28817/200000)⟩, ⟨237, true, (32687/200000)⟩, ⟨27, true, (59719/500000)⟩, ⟨146, false, (481723/1000000)⟩, ⟨46, false, (443097/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [10, 47, 32, 17, 33, 4, 64], ⟨236, true, (157103/1000000)⟩⟩, ⟨.polynomial 31, [6, 69, 30], ⟨24, true, (42887/125000)⟩⟩, ⟨.polynomial 32, [70, 67, 19], ⟨46, true, (307907/1000000)⟩⟩, ⟨.polynomial 48, [16, 68, 12], ⟨56, true, (294751/1000000)⟩⟩, ⟨.polynomial 33, [3, 66, 62], ⟨234, true, (343103/1000000)⟩⟩, ⟨.polynomial 56, [34, 8, 33], ⟨124, true, (255051/500000)⟩⟩, ⟨.polynomial 5, [78, 73, 4, 37, 51], ⟨28, true, (30989/250000)⟩⟩, ⟨.polynomial 49, [76, 72, 75, 3, 14], ⟨57, true, (47793/500000)⟩⟩]
def state19 : List Endpoint := [⟨57, true, (47793/500000)⟩, ⟨28, true, (30989/250000)⟩, ⟨124, true, (255051/500000)⟩, ⟨234, true, (343103/1000000)⟩, ⟨56, true, (294751/1000000)⟩, ⟨46, true, (307907/1000000)⟩, ⟨24, true, (42887/125000)⟩, ⟨236, true, (157103/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 8, [76, 8, 75, 73, 15], ⟨78, true, (11429/62500)⟩⟩, ⟨.polynomial 11, [6, 66, 76, 67, 54], ⟨468, true, (55507/500000)⟩⟩, ⟨.polynomial 50, [81, 31, 34, 28, 26], ⟨13, true, (189509/1000000)⟩⟩, ⟨.polynomial 57, [29, 39, 5, 66, 48], ⟨127, true, (145007/1000000)⟩⟩, ⟨.polynomial 58, [9, 33, 36, 70, 37], ⟨146, true, (137999/500000)⟩⟩, ⟨.polynomial 51, [43, 61, 78, 68, 24], ⟨17, true, (121323/1000000)⟩⟩, ⟨.polynomial 14, [7, 71, 81, 78, 53], ⟨38, true, (115259/1000000)⟩⟩, ⟨.polynomial 15, [82, 62, 6, 5, 25], ⟨68, true, (88741/500000)⟩⟩]
def state20 : List Endpoint := [⟨68, true, (88741/500000)⟩, ⟨38, true, (115259/1000000)⟩, ⟨17, true, (121323/1000000)⟩, ⟨146, true, (137999/500000)⟩, ⟨127, true, (145007/1000000)⟩, ⟨13, true, (189509/1000000)⟩, ⟨468, true, (55507/500000)⟩, ⟨78, true, (11429/62500)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 40, [75, 81, 37, 84, 74, 2, 22], ⟨37, true, (215663/1000000)⟩⟩, ⟨.polynomial 41, [80, 72, 18, 35, 78, 76, 53], ⟨247, true, (26441/200000)⟩⟩, ⟨.polynomial 52, [13, 37, 77, 79, 36, 19, 58], ⟨357, true, (84997/500000)⟩⟩, ⟨.polynomial 17, [89, 67, 77, 5, 16, 74, 44], ⟨147, true, (59507/250000)⟩⟩, ⟨.polynomial 18, [90, 67, 77, 85, 5, 37, 63], ⟨367, true, (5793/50000)⟩⟩, ⟨.polynomial 19, [26, 89, 3], ⟨24, true, (344643/1000000)⟩⟩, ⟨.polynomial 44, [67, 19, 80], ⟨36, false, (438423/1000000)⟩⟩, ⟨.polynomial 53, [15, 88, 32], ⟨56, true, (295283/1000000)⟩⟩]
def state21 : List Endpoint := [⟨56, true, (295283/1000000)⟩, ⟨36, false, (438423/1000000)⟩, ⟨24, true, (344643/1000000)⟩, ⟨367, true, (5793/50000)⟩, ⟨147, true, (59507/250000)⟩, ⟨357, true, (84997/500000)⟩, ⟨247, true, (26441/200000)⟩, ⟨37, true, (215663/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨56, true, (295283/1000000)⟩, ⟨36, false, (438423/1000000)⟩, ⟨24, true, (344643/1000000)⟩, ⟨367, true, (5793/50000)⟩, ⟨147, true, (59507/250000)⟩, ⟨357, true, (84997/500000)⟩, ⟨247, true, (26441/200000)⟩, ⟨37, true, (215663/1000000)⟩, ⟨68, true, (88741/500000)⟩, ⟨38, true, (115259/1000000)⟩, ⟨17, true, (121323/1000000)⟩, ⟨146, true, (137999/500000)⟩, ⟨127, true, (145007/1000000)⟩, ⟨13, true, (189509/1000000)⟩, ⟨468, true, (55507/500000)⟩, ⟨57, true, (47793/500000)⟩, ⟨234, true, (343103/1000000)⟩, ⟨46, true, (307907/1000000)⟩, ⟨236, true, (157103/1000000)⟩, ⟨457, true, (53763/500000)⟩, ⟨457, false, (412937/1000000)⟩, ⟨27, true, (59719/500000)⟩, ⟨46, false, (443097/1000000)⟩, ⟨36, true, (64487/250000)⟩, ⟨467, true, (121907/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 19, 21, 23, 25, 26, 29, 31, 32, 41, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 45, [10, 56, 39], ⟨16, true, (307323/1000000)⟩⟩, ⟨.polynomial 54, [7, 13, 5], ⟨124, true, (12881/25000)⟩⟩, ⟨.polynomial 24, [51, 5, 26], ⟨347, true, (330767/1000000)⟩⟩, ⟨.polynomial 25, [49, 6, 42], ⟨136, true, (15093/50000)⟩⟩, ⟨.polynomial 26, [28, 18, 42], ⟨478, true, (325921/1000000)⟩⟩, ⟨.polynomial 28, [4, 27], ⟨14, true, (17421/100000)⟩⟩, ⟨.polynomial 55, [10, 26], ⟨157, true, (141947/1000000)⟩⟩, ⟨.polynomial 29, [23], ⟨123, true, (343103/1000000)⟩⟩]
def state22 : List Endpoint := [⟨123, true, (343103/1000000)⟩, ⟨157, true, (141947/1000000)⟩, ⟨14, true, (17421/100000)⟩, ⟨478, true, (325921/1000000)⟩, ⟨136, true, (15093/50000)⟩, ⟨347, true, (330767/1000000)⟩, ⟨124, true, (12881/25000)⟩, ⟨16, true, (307323/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(0,2,5), 7, 4,6, true⟩, [45, 60, 23, 29, 25, 61, 51], ⟨467, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [45, 58, 26, 32, 71, 41, 40], ⟨126, false, (43103/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [46, 59, 27, 33, 23, 38], ⟨136, false, (218419/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,5, true⟩, [33, 2, 67, 70, 71, 11], ⟨57, true, (47849/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [34, 3, 68, 71, 70, 20], ⟨78, true, (2858/15625)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,6, true⟩, [35, 4, 69, 72, 14, 62], ⟨367, false, (117433/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [48, 9, 1, 73, 48], ⟨478, false, (477077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [48, 64, 68, 33, 67, 20, 34], ⟨567, true, (107307/1000000)⟩⟩]
def state23 : List Endpoint := [⟨567, true, (107307/1000000)⟩, ⟨478, false, (477077/1000000)⟩, ⟨367, false, (117433/500000)⟩, ⟨78, true, (2858/15625)⟩, ⟨57, true, (47849/500000)⟩, ⟨136, false, (218419/500000)⟩, ⟨126, false, (43103/62500)⟩, ⟨467, true, (24393/200000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [44, 27, 12, 65, 77, 29], ⟨36, true, (259117/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [45, 28, 13, 66, 53, 11], ⟨46, false, (55341/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [46, 29, 14, 67, 46], ⟨146, false, (96327/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [47, 23, 65, 16, 82, 21, 81], ⟨27, true, (1197/10000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [48, 24, 66, 17, 36, 12], ⟨237, true, (165883/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [49, 25, 67, 18, 13, 19], ⟨127, true, (29569/200000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [11, 61, 25, 68, 73, 66, 65], ⟨457, true, (21517/200000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [8, 61, 37, 14, 81, 10], ⟨68, true, (177849/1000000)⟩⟩]
def state24 : List Endpoint := [⟨68, true, (177849/1000000)⟩, ⟨457, true, (21517/200000)⟩, ⟨127, true, (29569/200000)⟩, ⟨237, true, (165883/1000000)⟩, ⟨27, true, (1197/10000)⟩, ⟨146, false, (96327/200000)⟩, ⟨46, false, (55341/125000)⟩, ⟨36, true, (259117/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [9, 62, 38, 15, 40, 3, 79], ⟨236, true, (158713/1000000)⟩⟩, ⟨.polynomial 31, [5, 84, 31], ⟨24, true, (68981/200000)⟩⟩, ⟨.polynomial 32, [85, 82, 17], ⟨46, true, (61593/200000)⟩⟩, ⟨.polynomial 48, [15, 83, 11], ⟨56, true, (59201/200000)⟩⟩, ⟨.polynomial 33, [3, 81, 77], ⟨234, true, (344713/1000000)⟩⟩, ⟨.polynomial 56, [35, 7, 33], ⟨124, true, (259039/500000)⟩⟩, ⟨.polynomial 5, [93, 88, 4, 39, 66], ⟨28, true, (6213/50000)⟩⟩, ⟨.polynomial 49, [91, 87, 90, 3, 13], ⟨57, true, (95929/1000000)⟩⟩]
def state25 : List Endpoint := [⟨57, true, (95929/1000000)⟩, ⟨28, true, (6213/50000)⟩, ⟨124, true, (259039/500000)⟩, ⟨234, true, (344713/1000000)⟩, ⟨56, true, (59201/200000)⟩, ⟨46, true, (61593/200000)⟩, ⟨24, true, (68981/200000)⟩, ⟨236, true, (158713/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨57, true, (95929/1000000)⟩, ⟨28, true, (6213/50000)⟩, ⟨124, true, (259039/500000)⟩, ⟨234, true, (344713/1000000)⟩, ⟨46, true, (61593/200000)⟩, ⟨236, true, (158713/1000000)⟩, ⟨68, true, (177849/1000000)⟩, ⟨457, true, (21517/200000)⟩, ⟨27, true, (1197/10000)⟩, ⟨146, false, (96327/200000)⟩, ⟨46, false, (55341/125000)⟩, ⟨36, true, (259117/1000000)⟩, ⟨567, true, (107307/1000000)⟩, ⟨478, false, (477077/1000000)⟩, ⟨367, false, (117433/500000)⟩, ⟨126, false, (43103/62500)⟩, ⟨467, true, (24393/200000)⟩, ⟨123, true, (343103/1000000)⟩, ⟨157, true, (141947/1000000)⟩, ⟨136, true, (15093/50000)⟩, ⟨16, true, (307323/1000000)⟩, ⟨36, false, (438423/1000000)⟩, ⟨147, true, (59507/250000)⟩, ⟨37, true, (215663/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨234, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 5, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25, 28, 31, 33, 36, 39, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 8, [58, 6, 57, 55, 10], ⟨78, true, (183141/1000000)⟩⟩, ⟨.polynomial 11, [5, 48, 58, 49, 36], ⟨468, true, (5551/50000)⟩⟩, ⟨.polynomial 50, [63, 21, 22, 19, 17], ⟨13, true, (121/625)⟩⟩, ⟨.polynomial 57, [20, 25, 5, 48, 30], ⟨127, true, (74073/500000)⟩⟩, ⟨.polynomial 58, [8, 23, 24, 52, 25], ⟨146, true, (69307/250000)⟩⟩, ⟨.polynomial 51, [28, 43, 60, 50, 19], ⟨17, true, (122221/1000000)⟩⟩, ⟨.polynomial 14, [7, 53, 63, 60, 35], ⟨38, true, (57651/500000)⟩⟩, ⟨.polynomial 15, [64, 44, 6, 5, 20], ⟨68, true, (11119/62500)⟩⟩]
def state26 : List Endpoint := [⟨68, true, (11119/62500)⟩, ⟨38, true, (57651/500000)⟩, ⟨17, true, (122221/1000000)⟩, ⟨146, true, (69307/250000)⟩, ⟨127, true, (74073/500000)⟩, ⟨13, true, (121/625)⟩, ⟨468, true, (5551/50000)⟩, ⟨78, true, (183141/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [57, 63, 27, 66, 56, 2, 17], ⟨37, true, (53973/250000)⟩⟩, ⟨.polynomial 41, [62, 54, 16, 26, 60, 58, 35], ⟨247, true, (66399/500000)⟩⟩, ⟨.polynomial 52, [13, 28, 59, 61, 27, 17, 40], ⟨357, true, (21447/125000)⟩⟩, ⟨.polynomial 17, [71, 49, 59, 5, 15, 56, 32], ⟨147, true, (119233/500000)⟩⟩, ⟨.polynomial 18, [72, 49, 59, 67, 5, 28, 45], ⟨367, true, (28969/250000)⟩⟩, ⟨.polynomial 19, [21, 71, 3], ⟨24, true, (172749/500000)⟩⟩, ⟨.polynomial 44, [49, 18, 62], ⟨36, false, (87673/200000)⟩⟩, ⟨.polynomial 53, [15, 70, 27], ⟨56, true, (74059/250000)⟩⟩]
def state27 : List Endpoint := [⟨56, true, (74059/250000)⟩, ⟨36, false, (87673/200000)⟩, ⟨24, true, (172749/500000)⟩, ⟨367, true, (28969/250000)⟩, ⟨147, true, (119233/500000)⟩, ⟨357, true, (21447/125000)⟩, ⟨247, true, (66399/500000)⟩, ⟨37, true, (53973/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 45, [10, 71, 54], ⟨16, true, (308221/1000000)⟩⟩, ⟨.polynomial 54, [7, 13, 5], ⟨124, true, (51941/100000)⟩⟩, ⟨.polynomial 24, [66, 5, 34], ⟨347, true, (330841/1000000)⟩⟩, ⟨.polynomial 25, [64, 6, 57], ⟨136, true, (75469/250000)⟩⟩, ⟨.polynomial 26, [36, 18, 57], ⟨478, true, (65197/200000)⟩⟩, ⟨.polynomial 28, [4, 31], ⟨14, true, (17483/100000)⟩⟩, ⟨.polynomial 29, [25], ⟨123, true, (344713/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,6, true⟩, [59, 74, 23, 31, 27, 75, 65], ⟨467, true, (121973/1000000)⟩⟩]
def state28 : List Endpoint := [⟨467, true, (121973/1000000)⟩, ⟨123, true, (344713/1000000)⟩, ⟨14, true, (17483/100000)⟩, ⟨478, true, (65197/200000)⟩, ⟨136, true, (75469/250000)⟩, ⟨347, true, (330841/1000000)⟩, ⟨124, true, (51941/100000)⟩, ⟨16, true, (308221/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [59, 72, 28, 35, 85, 55, 54], ⟨126, false, (689633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [60, 73, 29, 36, 22, 52], ⟨136, false, (109081/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,5, true⟩, [36, 2, 81, 84, 85, 10], ⟨57, true, (47989/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [37, 3, 82, 85, 84, 19], ⟨78, true, (183153/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,6, true⟩, [38, 4, 83, 86, 13, 76], ⟨367, false, (234663/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [62, 8, 1, 87, 62], ⟨478, false, (119209/250000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [62, 78, 82, 35, 81, 19, 37], ⟨567, true, (107579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [58, 26, 11, 79, 91, 28], ⟨36, true, (64891/250000)⟩⟩]
def state29 : List Endpoint := [⟨36, true, (64891/250000)⟩, ⟨567, true, (107579/1000000)⟩, ⟨478, false, (119209/250000)⟩, ⟨367, false, (234663/1000000)⟩, ⟨78, true, (183153/1000000)⟩, ⟨57, true, (47989/500000)⟩, ⟨136, false, (109081/250000)⟩, ⟨126, false, (689633/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨36, true, (64891/250000)⟩, ⟨567, true, (107579/1000000)⟩, ⟨478, false, (119209/250000)⟩, ⟨367, false, (234663/1000000)⟩, ⟨78, true, (183153/1000000)⟩, ⟨57, true, (47989/500000)⟩, ⟨136, false, (109081/250000)⟩, ⟨126, false, (689633/1000000)⟩, ⟨467, true, (121973/1000000)⟩, ⟨123, true, (344713/1000000)⟩, ⟨14, true, (17483/100000)⟩, ⟨136, true, (75469/250000)⟩, ⟨347, true, (330841/1000000)⟩, ⟨124, true, (51941/100000)⟩, ⟨16, true, (308221/1000000)⟩, ⟨36, false, (87673/200000)⟩, ⟨24, true, (172749/500000)⟩, ⟨367, true, (28969/250000)⟩, ⟨147, true, (119233/500000)⟩, ⟨247, true, (66399/500000)⟩, ⟨37, true, (53973/250000)⟩, ⟨38, true, (57651/500000)⟩, ⟨146, true, (69307/250000)⟩, ⟨468, true, (5551/50000)⟩, ⟨234, true, (344713/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (556731883/3465055000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 25, 27, 30, 35, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [28, 22, 11, 48, 35, 10], ⟨46, false, (442647/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [29, 23, 12, 49, 29], ⟨146, false, (481619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [30, 20, 47, 14, 64, 18, 63], ⟨27, true, (119791/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [31, 21, 48, 15, 27, 12], ⟨237, true, (16669/100000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [32, 22, 49, 16, 13, 17], ⟨127, true, (148897/1000000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [11, 43, 22, 50, 55, 48, 47], ⟨457, true, (107603/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [8, 43, 29, 14, 63, 10], ⟨68, true, (177997/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [9, 44, 30, 15, 31, 3, 61], ⟨236, true, (159249/1000000)⟩⟩]
def state30 : List Endpoint := [⟨236, true, (159249/1000000)⟩, ⟨68, true, (177997/1000000)⟩, ⟨457, true, (107603/1000000)⟩, ⟨127, true, (148897/1000000)⟩, ⟨237, true, (16669/100000)⟩, ⟨27, true, (119791/1000000)⟩, ⟨146, false, (481619/1000000)⟩, ⟨46, false, (442647/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 31, [5, 66, 27], ⟨24, true, (345589/1000000)⟩⟩, ⟨.polynomial 32, [67, 64, 17], ⟨46, true, (307973/1000000)⟩⟩, ⟨.polynomial 48, [15, 65, 11], ⟨56, true, (296557/1000000)⟩⟩, ⟨.polynomial 33, [3, 63, 59], ⟨234, true, (345249/1000000)⟩⟩, ⟨.polynomial 56, [31, 7, 30], ⟨124, true, (520161/1000000)⟩⟩, ⟨.polynomial 5, [75, 70, 4, 34, 48], ⟨28, true, (31093/250000)⟩⟩, ⟨.polynomial 49, [73, 69, 72, 3, 13], ⟨57, true, (96063/1000000)⟩⟩, ⟨.polynomial 8, [73, 8, 72, 70, 14], ⟨78, true, (91603/500000)⟩⟩]
def state31 : List Endpoint := [⟨78, true, (91603/500000)⟩, ⟨57, true, (96063/1000000)⟩, ⟨28, true, (31093/250000)⟩, ⟨124, true, (520161/1000000)⟩, ⟨234, true, (345249/1000000)⟩, ⟨56, true, (296557/1000000)⟩, ⟨46, true, (307973/1000000)⟩, ⟨24, true, (345589/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 11, [6, 63, 73, 64, 51], ⟨468, true, (111021/1000000)⟩⟩, ⟨.polynomial 50, [78, 28, 31, 26, 24], ⟨13, true, (194773/1000000)⟩⟩, ⟨.polynomial 57, [27, 36, 5, 63, 46], ⟨127, true, (9311/62500)⟩⟩, ⟨.polynomial 58, [9, 30, 33, 67, 34], ⟨146, true, (8671/31250)⟩⟩, ⟨.polynomial 51, [40, 58, 75, 65, 23], ⟨17, true, (122417/1000000)⟩⟩, ⟨.polynomial 14, [7, 68, 78, 75, 51], ⟨38, true, (115317/1000000)⟩⟩, ⟨.polynomial 15, [79, 59, 6, 5, 24], ⟨68, true, (17801/100000)⟩⟩, ⟨.polynomial 40, [72, 78, 34, 81, 71, 2, 21], ⟨37, true, (10797/50000)⟩⟩]
def state32 : List Endpoint := [⟨37, true, (10797/50000)⟩, ⟨68, true, (17801/100000)⟩, ⟨38, true, (115317/1000000)⟩, ⟨17, true, (122417/1000000)⟩, ⟨146, true, (8671/31250)⟩, ⟨127, true, (9311/62500)⟩, ⟨13, true, (194773/1000000)⟩, ⟨468, true, (111021/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨37, true, (10797/50000)⟩, ⟨68, true, (17801/100000)⟩, ⟨38, true, (115317/1000000)⟩, ⟨17, true, (122417/1000000)⟩, ⟨146, true, (8671/31250)⟩, ⟨127, true, (9311/62500)⟩, ⟨13, true, (194773/1000000)⟩, ⟨468, true, (111021/1000000)⟩, ⟨57, true, (96063/1000000)⟩, ⟨234, true, (345249/1000000)⟩, ⟨46, true, (307973/1000000)⟩, ⟨457, true, (107603/1000000)⟩, ⟨27, true, (119791/1000000)⟩, ⟨46, false, (442647/1000000)⟩, ⟨36, true, (64891/250000)⟩, ⟨467, true, (121973/1000000)⟩, ⟨123, true, (344713/1000000)⟩, ⟨36, false, (87673/200000)⟩, ⟨359, true, (6661/40000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 14, 18, 21, 23, 24, 32, 33, 39, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 41, [46, 38, 11, 16, 44, 42, 20], ⟨247, true, (133003/1000000)⟩⟩, ⟨.polynomial 17, [53, 32, 42, 4, 11, 39, 18], ⟨147, true, (238541/1000000)⟩⟩, ⟨.polynomial 18, [54, 32, 42, 50, 4, 17, 28], ⟨367, true, (2897/25000)⟩⟩, ⟨.polynomial 19, [15, 54, 2], ⟨24, true, (172897/500000)⟩⟩, ⟨.polynomial 44, [32, 14, 45], ⟨36, false, (438357/1000000)⟩⟩, ⟨.polynomial 45, [8, 53, 36], ⟨16, true, (308417/1000000)⟩⟩, ⟨.polynomial 54, [5, 11, 4], ⟨124, true, (13013/25000)⟩⟩, ⟨.polynomial 24, [48, 4, 22], ⟨347, true, (330853/1000000)⟩⟩]
def state33 : List Endpoint := [⟨347, true, (330853/1000000)⟩, ⟨124, true, (13013/25000)⟩, ⟨16, true, (308417/1000000)⟩, ⟨36, false, (438357/1000000)⟩, ⟨24, true, (172897/500000)⟩, ⟨367, true, (2897/25000)⟩, ⟨147, true, (238541/1000000)⟩, ⟨247, true, (133003/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 25, [46, 5, 39], ⟨136, true, (7547/25000)⟩⟩, ⟨.polynomial 26, [24, 16, 39], ⟨478, true, (162997/500000)⟩⟩, ⟨.polynomial 28, [4, 23], ⟨14, true, (87483/500000)⟩⟩, ⟨.polynomial 29, [20], ⟨123, true, (345249/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 4,6, true⟩, [41, 56, 20, 24, 22, 57, 47], ⟨467, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [41, 54, 23, 27, 66, 38, 37], ⟨126, false, (689631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [42, 55, 24, 28, 20, 35], ⟨136, false, (218093/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [43, 56, 25, 29, 64, 33, 49], ⟨569, true, (59989/500000)⟩⟩]
def state34 : List Endpoint := [⟨569, true, (59989/500000)⟩, ⟨136, false, (218093/500000)⟩, ⟨126, false, (689631/1000000)⟩, ⟨467, true, (60987/500000)⟩, ⟨123, true, (345249/1000000)⟩, ⟨14, true, (87483/500000)⟩, ⟨478, true, (162997/500000)⟩, ⟨136, true, (7547/25000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [29, 3, 64, 67, 66, 17], ⟨78, true, (183209/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,6, true⟩, [30, 4, 65, 68, 12, 58], ⟨367, false, (234621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [44, 8, 1, 69, 44], ⟨478, false, (23839/50000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [40, 23, 10, 60, 71, 25], ⟨36, true, (64923/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [41, 24, 11, 61, 48, 9], ⟨46, false, (442629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [42, 25, 12, 62, 42], ⟨146, false, (96323/200000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [43, 20, 60, 14, 76, 18, 75], ⟨27, true, (59911/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [44, 21, 61, 15, 32, 11], ⟨237, true, (83477/500000)⟩⟩]
def state35 : List Endpoint := [⟨237, true, (83477/500000)⟩, ⟨27, true, (59911/500000)⟩, ⟨146, false, (96323/200000)⟩, ⟨46, false, (442629/1000000)⟩, ⟨36, true, (64923/250000)⟩, ⟨478, false, (23839/50000)⟩, ⟨367, false, (234621/1000000)⟩, ⟨78, true, (183209/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [45, 22, 62, 16, 12, 17], ⟨127, true, (14919/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [10, 56, 22, 63, 68, 61, 60], ⟨457, true, (13451/125000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [7, 56, 33, 13, 76, 9], ⟨68, true, (178031/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [8, 57, 34, 14, 36, 3, 74], ⟨236, true, (159423/1000000)⟩⟩, ⟨.polynomial 31, [5, 79, 27], ⟨24, true, (13833/40000)⟩⟩, ⟨.polynomial 32, [80, 77, 16], ⟨46, true, (153987/500000)⟩⟩, ⟨.polynomial 33, [2, 75, 71], ⟨234, true, (345423/1000000)⟩⟩, ⟨.polynomial 56, [30, 6, 29], ⟨124, true, (260367/500000)⟩⟩]
def state36 : List Endpoint := [⟨124, true, (260367/500000)⟩, ⟨234, true, (345423/1000000)⟩, ⟨46, true, (153987/500000)⟩, ⟨24, true, (13833/40000)⟩, ⟨236, true, (159423/1000000)⟩, ⟨68, true, (178031/1000000)⟩, ⟨457, true, (13451/125000)⟩, ⟨127, true, (14919/100000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 59, [19, 39, 62], ⟨478, true, (65199/200000)⟩⟩, ⟨.polynomial 5, [87, 83, 4, 35, 61], ⟨28, true, (12441/100000)⟩⟩, ⟨.polynomial 8, [85, 7, 84, 82, 13], ⟨78, true, (9161/50000)⟩⟩, ⟨.polynomial 50, [88, 26, 29, 23, 21], ⟨13, true, (24389/125000)⟩⟩, ⟨.polynomial 57, [24, 34, 4, 74, 57], ⟨127, true, (149213/1000000)⟩⟩, ⟨.polynomial 58, [7, 28, 31, 78, 32], ⟨146, true, (138761/500000)⟩⟩, ⟨.polynomial 51, [38, 69, 86, 76, 20], ⟨17, true, (61229/500000)⟩⟩, ⟨.polynomial 14, [5, 79, 89, 86, 62], ⟨38, true, (115323/1000000)⟩⟩]
def state37 : List Endpoint := [⟨38, true, (115323/1000000)⟩, ⟨17, true, (61229/500000)⟩, ⟨146, true, (138761/500000)⟩, ⟨127, true, (149213/1000000)⟩, ⟨13, true, (24389/125000)⟩, ⟨78, true, (9161/50000)⟩, ⟨28, true, (12441/100000)⟩, ⟨478, true, (65199/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨38, true, (115323/1000000)⟩, ⟨17, true, (61229/500000)⟩, ⟨146, true, (138761/500000)⟩, ⟨127, true, (149213/1000000)⟩, ⟨13, true, (24389/125000)⟩, ⟨78, true, (9161/50000)⟩, ⟨478, true, (65199/200000)⟩, ⟨234, true, (345423/1000000)⟩, ⟨46, true, (153987/500000)⟩, ⟨457, true, (13451/125000)⟩, ⟨27, true, (59911/500000)⟩, ⟨146, false, (96323/200000)⟩, ⟨46, false, (442629/1000000)⟩, ⟨36, true, (64923/250000)⟩, ⟨478, false, (23839/50000)⟩, ⟨569, true, (59989/500000)⟩, ⟨467, true, (60987/500000)⟩, ⟨123, true, (345249/1000000)⟩, ⟨136, true, (7547/25000)⟩, ⟨36, false, (438357/1000000)⟩, ⟨468, true, (111021/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨145, false, (153/500)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨345, false, (31657/55000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 7, 9, 10, 14, 17, 18, 19, 20, 21, 24, 27, 28, 31, 35, 47, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 15, [49, 31, 5, 20, 14], ⟨68, true, (89017/500000)⟩⟩, ⟨.polynomial 40, [43, 49, 19, 51, 42, 2, 12], ⟨37, true, (215951/1000000)⟩⟩, ⟨.polynomial 41, [48, 40, 11, 19, 46, 44, 25], ⟨247, true, (13307/100000)⟩⟩, ⟨.polynomial 17, [54, 35, 44, 4, 11, 41, 22], ⟨147, true, (119277/500000)⟩⟩, ⟨.polynomial 18, [55, 35, 44, 52, 4, 20, 32], ⟨367, true, (115881/1000000)⟩⟩, ⟨.polynomial 19, [15, 55, 2], ⟨24, true, (86473/250000)⟩⟩, ⟨.polynomial 44, [36, 14, 47], ⟨36, false, (109589/250000)⟩⟩, ⟨.polynomial 45, [8, 55, 39], ⟨16, true, (154229/500000)⟩⟩]
def state38 : List Endpoint := [⟨16, true, (154229/500000)⟩, ⟨36, false, (109589/250000)⟩, ⟨24, true, (86473/250000)⟩, ⟨367, true, (115881/1000000)⟩, ⟨147, true, (119277/500000)⟩, ⟨247, true, (13307/100000)⟩, ⟨37, true, (215951/1000000)⟩, ⟨68, true, (89017/500000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 54, [5, 11, 4], ⟨124, true, (520837/1000000)⟩⟩, ⟨.polynomial 24, [50, 4, 25], ⟨347, true, (66171/200000)⟩⟩, ⟨.polynomial 25, [48, 5, 42], ⟨136, true, (301881/1000000)⟩⟩, ⟨.polynomial 28, [3, 23], ⟨14, true, (34999/200000)⟩⟩, ⟨.polynomial 29, [19], ⟨123, true, (345423/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 2,1, false⟩, [43, 54, 21, 26, 65, 40, 39], ⟨126, false, (68963/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [44, 55, 22, 27, 18, 38], ⟨136, false, (436147/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 0,8, false⟩, [27, 31, 63, 65, 64, 14], ⟨78, true, (183221/1000000)⟩⟩]
def state39 : List Endpoint := [⟨78, true, (183221/1000000)⟩, ⟨136, false, (436147/1000000)⟩, ⟨126, false, (68963/100000)⟩, ⟨123, true, (345423/1000000)⟩, ⟨14, true, (34999/200000)⟩, ⟨136, true, (301881/1000000)⟩, ⟨347, true, (66171/200000)⟩, ⟨124, true, (520837/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 3,6, true⟩, [28, 32, 64, 66, 9, 57], ⟨367, false, (58653/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 4,8, false⟩, [45, 23, 1, 67, 45], ⟨478, false, (14899/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,4, false⟩, [42, 20, 7, 59, 48, 6], ⟨46, false, (3541/8000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 4,1, true⟩, [43, 21, 8, 60, 43], ⟨146, false, (240807/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [44, 16, 58, 10, 73, 14, 72], ⟨27, true, (14979/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [45, 17, 59, 11, 28, 8], ⟨237, true, (167039/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [46, 18, 60, 12, 9, 13], ⟨127, true, (37319/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 4,5, true⟩, [47, 19, 61, 13, 48, 45], ⟨457, false, (1651/4000)⟩⟩]
def state40 : List Endpoint := [⟨457, false, (1651/4000)⟩, ⟨127, true, (37319/250000)⟩, ⟨237, true, (167039/1000000)⟩, ⟨27, true, (14979/125000)⟩, ⟨146, false, (240807/500000)⟩, ⟨46, false, (3541/8000)⟩, ⟨478, false, (14899/31250)⟩, ⟨367, false, (58653/250000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 4,1, true⟩, [48, 20, 62, 14, 48], ⟨147, false, (2829/6250)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 4,5, false⟩, [10, 57, 20, 63, 68, 61, 60], ⟨457, true, (10761/100000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [8, 57, 46, 42, 75, 10], ⟨68, true, (178039/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [9, 58, 47, 43, 34, 5, 74], ⟨236, true, (159479/1000000)⟩⟩, ⟨.polynomial 33, [0, 73, 69], ⟨234, true, (345479/1000000)⟩⟩, ⟨.polynomial 56, [26, 6, 25], ⟨124, true, (5209/10000)⟩⟩, ⟨.polynomial 8, [80, 3, 79, 78, 11], ⟨78, true, (22903/125000)⟩⟩, ⟨.polynomial 50, [83, 20, 23, 18, 17], ⟨13, true, (195211/1000000)⟩⟩]
def state41 : List Endpoint := [⟨13, true, (195211/1000000)⟩, ⟨78, true, (22903/125000)⟩, ⟨124, true, (5209/10000)⟩, ⟨234, true, (345479/1000000)⟩, ⟨236, true, (159479/1000000)⟩, ⟨68, true, (178039/1000000)⟩, ⟨457, true, (10761/100000)⟩, ⟨147, false, (2829/6250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨13, true, (195211/1000000)⟩, ⟨78, true, (22903/125000)⟩, ⟨124, true, (5209/10000)⟩, ⟨234, true, (345479/1000000)⟩, ⟨457, true, (10761/100000)⟩, ⟨147, false, (2829/6250)⟩, ⟨457, false, (1651/4000)⟩, ⟨27, true, (14979/125000)⟩, ⟨146, false, (240807/500000)⟩, ⟨46, false, (3541/8000)⟩, ⟨367, false, (58653/250000)⟩, ⟨126, false, (68963/100000)⟩, ⟨123, true, (345423/1000000)⟩, ⟨136, true, (301881/1000000)⟩, ⟨347, true, (66171/200000)⟩, ⟨16, true, (154229/500000)⟩, ⟨36, false, (109589/250000)⟩, ⟨367, true, (115881/1000000)⟩, ⟨147, true, (119277/500000)⟩, ⟨37, true, (215951/1000000)⟩, ⟨478, true, (65199/200000)⟩, ⟨46, true, (153987/500000)⟩, ⟨569, true, (59989/500000)⟩, ⟨467, true, (60987/500000)⟩, ⟨468, true, (111021/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 6, 7, 8, 11, 12, 13, 15, 18, 19, 21, 22, 24, 25, 27, 28, 30, 38, 40, 47, 48, 52, 53, 55, 56, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 57, [12, 18, 2, 36, 27], ⟨127, true, (149283/1000000)⟩⟩, ⟨.polynomial 58, [22, 14, 16, 40, 17], ⟨146, true, (69383/250000)⟩⟩, ⟨.polynomial 51, [21, 34, 48, 38, 12], ⟨17, true, (122467/1000000)⟩⟩, ⟨.polynomial 40, [43, 49, 16, 51, 42, 0, 11], ⟨37, true, (215953/1000000)⟩⟩, ⟨.polynomial 41, [48, 40, 8, 16, 46, 44, 30], ⟨247, true, (133093/1000000)⟩⟩, ⟨.polynomial 17, [54, 37, 44, 2, 26, 41, 21], ⟨147, true, (238557/1000000)⟩⟩, ⟨.polynomial 19, [13, 54, 1], ⟨24, true, (13837/40000)⟩⟩, ⟨.polynomial 60, [55, 35, 8], ⟨478, false, (95353/200000)⟩⟩]
def state42 : List Endpoint := [⟨478, false, (95353/200000)⟩, ⟨24, true, (13837/40000)⟩, ⟨147, true, (238557/1000000)⟩, ⟨247, true, (133093/1000000)⟩, ⟨37, true, (215953/1000000)⟩, ⟨17, true, (122467/1000000)⟩, ⟨146, true, (69383/250000)⟩, ⟨127, true, (149283/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 45, [5, 54, 40], ⟨16, true, (308467/1000000)⟩⟩, ⟨.polynomial 54, [4, 8, 3], ⟨124, true, (520933/1000000)⟩⟩, ⟨.polynomial 26, [33, 2, 41], ⟨468, false, (261791/1000000)⟩⟩, ⟨.polynomial 55, [5, 17], ⟨157, true, (71153/500000)⟩⟩, ⟨.polynomial 29, [15], ⟨123, true, (345479/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,6, true⟩, [22, 36, 59, 61, 29, 52], ⟨367, false, (23461/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,5, true⟩, [42, 34, 15, 62, 43, 55, 51], ⟨357, false, (20537/40000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,3, false⟩, [42, 13, 28, 54, 64, 15], ⟨36, true, (259739/1000000)⟩⟩]
def state43 : List Endpoint := [⟨36, true, (259739/1000000)⟩, ⟨357, false, (20537/40000)⟩, ⟨367, false, (23461/100000)⟩, ⟨123, true, (345479/1000000)⟩, ⟨157, true, (71153/500000)⟩, ⟨468, false, (261791/1000000)⟩, ⟨124, true, (520933/1000000)⟩, ⟨16, true, (308467/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [43, 10, 52, 30, 67, 9, 66], ⟨27, true, (29959/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [44, 11, 53, 31, 20, 4], ⟨237, true, (83533/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [45, 12, 54, 32, 5, 8], ⟨127, true, (149303/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 0,8, false⟩, [11, 50, 43, 42, 66, 20], ⟨68, true, (4451/25000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [12, 51, 44, 43, 23, 2, 65], ⟨236, true, (19937/125000)⟩⟩, ⟨.polynomial 33, [0, 64, 60], ⟨234, true, (43187/125000)⟩⟩, ⟨.polynomial 56, [17, 3, 16], ⟨124, true, (520953/1000000)⟩⟩, ⟨.polynomial 50, [73, 36, 14, 10, 34], ⟨13, true, (4881/25000)⟩⟩]
def state44 : List Endpoint := [⟨13, true, (4881/25000)⟩, ⟨124, true, (520953/1000000)⟩, ⟨234, true, (43187/125000)⟩, ⟨236, true, (19937/125000)⟩, ⟨68, true, (4451/25000)⟩, ⟨127, true, (149303/1000000)⟩, ⟨237, true, (83533/500000)⟩, ⟨27, true, (29959/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 57, [11, 18, 1, 60, 51], ⟨127, true, (29861/200000)⟩⟩, ⟨.polynomial 58, [46, 38, 16, 64, 41], ⟨146, true, (138767/500000)⟩⟩, ⟨.polynomial 51, [22, 58, 72, 62, 12], ⟨17, true, (122469/1000000)⟩⟩, ⟨.polynomial 40, [67, 73, 40, 75, 66, 0, 35], ⟨37, true, (107977/500000)⟩⟩, ⟨.polynomial 41, [72, 64, 32, 15, 70, 68, 54], ⟨247, true, (133099/1000000)⟩⟩, ⟨.polynomial 19, [12, 77, 0], ⟨24, true, (69187/200000)⟩⟩, ⟨.polynomial 54, [1, 5, 24], ⟨124, true, (520961/1000000)⟩⟩, ⟨.polynomial 29, [9], ⟨123, true, (43187/125000)⟩⟩]
def state45 : List Endpoint := [⟨123, true, (43187/125000)⟩, ⟨124, true, (520961/1000000)⟩, ⟨24, true, (69187/200000)⟩, ⟨247, true, (133099/1000000)⟩, ⟨37, true, (107977/500000)⟩, ⟨17, true, (122469/1000000)⟩, ⟨146, true, (138767/500000)⟩, ⟨127, true, (29861/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨123, true, (43187/125000)⟩, ⟨124, true, (520961/1000000)⟩, ⟨24, true, (69187/200000)⟩, ⟨247, true, (133099/1000000)⟩, ⟨37, true, (107977/500000)⟩, ⟨146, true, (138767/500000)⟩, ⟨13, true, (4881/25000)⟩, ⟨234, true, (43187/125000)⟩, ⟨68, true, (4451/25000)⟩, ⟨36, true, (259739/1000000)⟩, ⟨357, false, (20537/40000)⟩, ⟨367, false, (23461/100000)⟩, ⟨157, true, (71153/500000)⟩, ⟨468, false, (261791/1000000)⟩, ⟨478, false, (95353/200000)⟩, ⟨147, true, (238557/1000000)⟩, ⟨78, true, (22903/125000)⟩, ⟨457, true, (10761/100000)⟩, ⟨147, false, (2829/6250)⟩, ⟨146, false, (240807/500000)⟩, ⟨136, true, (301881/1000000)⟩, ⟨347, true, (66171/200000)⟩, ⟨367, true, (115881/1000000)⟩, ⟨478, true, (65199/200000)⟩, ⟨46, true, (153987/500000)⟩, ⟨569, true, (59989/500000)⟩, ⟨467, true, (60987/500000)⟩, ⟨468, true, (111021/1000000)⟩, ⟨359, true, (6661/40000)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2908323117/3465055000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (93/1000)⟩, ⟨134, true, (347/500)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 6, 8, 10, 12, 16, 17, 18, 20, 21, 24, 26, 33, 36, 37, 40, 45, 46, 49, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 3,1, false⟩, [32, 40, 24, 9, 6, 30], ⟨136, false, (436133/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [32, 28, 9, 25, 33, 40], ⟨346, false, (5191/20000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 0,2, false⟩, [32, 17, 40, 23, 53, 4, 52], ⟨27, true, (119837/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [33, 18, 41, 24, 10, 3], ⟨237, true, (83537/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [34, 19, 42, 25, 4, 5], ⟨127, true, (14931/100000)⟩⟩, ⟨.barycentric ⟨(3,6,1), 7, 5,9, false⟩, [4, 39, 27, 43, 33, 40, 30], ⟨579, true, (114431/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [20, 39, 33, 32, 13, 2, 51], ⟨236, true, (79751/500000)⟩⟩, ⟨.polynomial 33, [0, 50, 47], ⟨234, true, (172751/500000)⟩⟩]
def state46 : List Endpoint := [⟨234, true, (172751/500000)⟩, ⟨236, true, (79751/500000)⟩, ⟨579, true, (114431/1000000)⟩, ⟨127, true, (14931/100000)⟩, ⟨237, true, (83537/500000)⟩, ⟨27, true, (119837/1000000)⟩, ⟨346, false, (5191/20000)⟩, ⟨136, false, (436133/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [11, 3, 23], ⟨124, true, (260483/500000)⟩⟩, ⟨.polynomial 57, [9, 24, 0, 47, 39], ⟨127, true, (149311/1000000)⟩⟩, ⟨.polynomial 51, [14, 44, 56, 48, 21], ⟨17, true, (12247/100000)⟩⟩, ⟨.polynomial 41, [55, 49, 28, 11, 53, 52, 40], ⟨247, true, (66551/500000)⟩⟩, ⟨.polynomial 61, [55, 50, 38, 12, 0, 32, 42], ⟨267, true, (10379/100000)⟩⟩, ⟨.polynomial 19, [10, 61, 1], ⟨24, true, (345939/1000000)⟩⟩, ⟨.polynomial 45, [3, 60, 48], ⟨16, true, (30847/100000)⟩⟩, ⟨.polynomial 54, [3, 5, 30], ⟨124, true, (52097/100000)⟩⟩]
def state47 : List Endpoint := [⟨124, true, (52097/100000)⟩, ⟨16, true, (30847/100000)⟩, ⟨24, true, (345939/1000000)⟩, ⟨267, true, (10379/100000)⟩, ⟨247, true, (66551/500000)⟩, ⟨17, true, (12247/100000)⟩, ⟨127, true, (149311/1000000)⟩, ⟨124, true, (260483/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 46, [6, 3, 50], ⟨126, true, (346101/1000000)⟩⟩, ⟨.polynomial 29, [9], ⟨123, true, (172751/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 6, 0,2, false⟩, [48, 23, 38, 58, 69, 4, 68], ⟨26, true, (45029/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,3, false⟩, [49, 34, 57, 40, 11, 1], ⟨237, true, (167077/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 2,1, true⟩, [50, 35, 58, 41, 2, 4], ⟨127, true, (149313/1000000)⟩⟩, ⟨.barycentric ⟨(4,7,8), 6, 2,3, false⟩, [35, 54, 48, 47, 13, 1, 66], ⟨236, true, (9969/62500)⟩⟩]
def state48 : List Endpoint := [⟨236, true, (9969/62500)⟩, ⟨127, true, (149313/1000000)⟩, ⟨237, true, (167077/1000000)⟩, ⟨26, true, (45029/250000)⟩, ⟨123, true, (172751/500000)⟩, ⟨126, true, (346101/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-347/500),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor2 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-172751/500000),[])]
def factor4 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-9969/62500),[])]
def factor7 : Polynomial := [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10]), ((-111021/1000000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10]), ((261791/1000000),[])]
def factor9 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-30847/100000),[])]
def factor10 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((5191/20000),[])]
def factor11 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-167077/1000000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-65199/200000),[])]
def factor13 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-114431/1000000),[])]
def factor14 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-12247/100000),[])]
def factor15 : Polynomial := [(-1,[4, 9]), (-1,[5, 8]), (1,[4, 5]), (1,[8]), ((-71153/500000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-60987/500000),[])]
def factor18 : Polynomial := [(-1,[6, 9]), (1,[5, 6]), (1,[7, 8]), (-1,[5, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6]), ((-138767/500000),[])]
def factor20 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-238557/1000000),[])]
def factor21 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-4451/25000),[])]
def factor22 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-22903/125000),[])]
def factor23 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-153987/500000),[])]
def factor24 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-346101/1000000),[])]
def factor26 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-149313/1000000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[5]),(-1,[3])]
def factor29 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor30 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation31
def rel : Relation := Relation.quad (3,4,9,1) [6, 7] false
end CoordinateRelation31
def factor31 : Polynomial := [(1,[13]), (-1,[3, 12]), (1,[2, 3]), (1,[5, 12]), (-1,[2, 5]), ((-93/125),[])]
namespace CoordinateRelation32
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation32
def factor32 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation33
def terms : SignedPoly := earSupportTerms (1,0,2,6,4) true (26739241/25000000)
end CoordinateRelation33
def factor33 : Polynomial := [((-14698891/25000000),[5]), ((14698891/25000000),[0]), ((26739241/25000000),[5, 6]), ((-26739241/25000000),[0, 6])]
def factor34 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[6, 11]), (1,[2, 11]), (1,[7, 10]), (-1,[2, 7]), ((-93/1000),[])]
def factor36 : Polynomial := [(1,[2, 7]), (1,[5, 6]), (-1,[2, 5]), ((-301881/1000000),[])]
def factor37 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((95353/200000),[])]
def factor38 : Polynomial := [(1,[2, 9]), (1,[5, 8]), (-1,[2, 5]), ((-93/1000),[])]
def factor39 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((2829/6250),[])]
def factor40 : Polynomial := [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2]), ((20537/40000),[])]
def factor41 : Polynomial := [(-1,[8]), (1,[6]), ((-62/251),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40, factor41]
theorem coordinateFactors_hold (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (172751/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((172751/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (9969/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((9969/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, true, (111021/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change (((111021/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, false, (261791/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,6,8)) ≤ (((261791/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (30847/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((30847/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, false, (5191/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((5191/20000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (167077/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((167077/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (65199/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((65199/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (114431/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((114431/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (12247/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((12247/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨157, true, (71153/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,7) true hs (by decide) (by decide +kernel)
    change (((71153/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (60987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((60987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨167, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨146, true, (138767/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change (((138767/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,6)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (238557/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((238557/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (4451/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((4451/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (22903/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((22903/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (346101/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((346101/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (149313/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((149313/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (3,4,9,1) [6, 7] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation32.terms (by simpa [CoordinateRelation32.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation32.terms) hs (by decide +kernel) hr
    unfold factor32
    norm_num [CoordinateRelation32.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 1 0 2 6 4 true (3049/10000) (1061/2500) (3049/10000) (26739241/25000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (1,0,2) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨12, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (0,2,6) true (1061/2500) (45029/250000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨26, true, (45029/250000)⟩) (by decide +kernel)))
      (square_floor hs (2,6,4) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨246, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation33.terms) hs (by decide +kernel) hr
    have hU := hb (⟨146, false, (240807/500000)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (4,1,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,6)) ≤ (((240807/500000):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds true (Bracket.eval W (0,4,1)) :=
      Bracket.read_sound (b := (0,4,1)) (sg := true) hs (by decide +kernel)
    have hy : 0 ≤ sgArea true (Bracket.eval W (0,4,1)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor33
    norm_num [CoordinateRelation33.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨368, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,6,8)) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (301881/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) false hs (by decide) (by decide +kernel)
    change (((301881/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, false, (95353/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((95353/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨137, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,7)) at he
    rw [← hsg] at he
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, false, (2829/6250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,1,7)) ≤ (((2829/6250):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, false, (20537/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,7)) ≤ (((20537/40000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.ha_separation.2 (Bracket.read_sound (b := (6,7,1)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel))
    unfold factor41
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(496833/1000000)), ((31/251),(91723/250000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((42637/62500),(406243/500000)), ((37429/100000),(497329/1000000)), ((154499/500000),(22619/40000)), ((72973/200000),(309563/500000)), ((237331/250000),1), ((31/251),(36499/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]

def box0 : Box := [((31/251),(31657/55000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((458841/1000000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((298069/500000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(355343/500000)⟩, ⟨1,3,true,(163501/200000)⟩, ⟨1,10,true,(803969/1000000)⟩, ⟨1,11,false,(36499/200000)⟩, ⟨2,1,false,(91723/250000)⟩, ⟨2,2,true,(158277/250000)⟩, ⟨3,5,true,(458841/1000000)⟩, ⟨4,13,true,(298069/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors coarseBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(516423/1000000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((483577/1000000),(220/251)), ((102671/250000),(85669/100000)), ((52957/250000),(220/251)), ((31/251),(220/251)), ((31/251),(220/251)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((641199/1000000),1)]
def cutGroup1 : List Cut := [⟨5,13,true,(641199/1000000)⟩, ⟨6,7,true,(52957/250000)⟩, ⟨7,6,false,(85669/100000)⟩, ⟨8,6,true,(400761/1000000)⟩, ⟨9,0,false,(516423/1000000)⟩, ⟨9,5,true,(483577/1000000)⟩, ⟨9,6,true,(409661/1000000)⟩, ⟨10,6,true,(102671/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(516423/1000000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((483577/1000000),(220/251)), ((102671/250000),(85669/100000)), ((52957/250000),(724287/1000000)), ((32529/200000),(113413/200000)), ((248831/1000000),(4619/6250)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((641199/1000000),1)]
def cutGroup2 : List Cut := [⟨11,9,true,(44377/200000)⟩, ⟨12,8,false,(113413/200000)⟩, ⟨13,9,false,(848031/1000000)⟩, ⟨14,8,true,(32529/200000)⟩, ⟨15,9,false,(838273/1000000)⟩, ⟨16,9,true,(248831/1000000)⟩, ⟨17,7,false,(724287/1000000)⟩, ⟨18,9,false,(4619/6250)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(516423/1000000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((483577/1000000),(220/251)), ((445537/1000000),(85669/100000)), ((60309/200000),(516919/1000000)), ((199491/1000000),(113413/200000)), ((306729/1000000),(627607/1000000)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((641199/1000000),1)]
def cutGroup3 : List Cut := [⟨19,7,false,(598961/1000000)⟩, ⟨20,9,false,(318969/500000)⟩, ⟨21,7,true,(60309/200000)⟩, ⟨22,9,true,(306729/1000000)⟩, ⟨23,7,false,(516919/1000000)⟩, ⟨24,9,false,(627607/1000000)⟩, ⟨25,6,true,(445537/1000000)⟩, ⟨26,8,true,(199491/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(516423/1000000)), ((31/251),(91723/250000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((34357/62500),(85669/100000)), ((60309/200000),(516919/1000000)), ((199491/1000000),(113413/200000)), ((306729/1000000),(627607/1000000)), ((803969/1000000),1), ((31/251),(36499/200000)), ((31/251),(91723/250000)), ((699581/1000000),1)]
def cutGroup4 : List Cut := [⟨27,6,true,(106231/200000)⟩, ⟨28,5,true,(163501/200000)⟩, ⟨29,4,true,(158277/250000)⟩, ⟨29,12,false,(91723/250000)⟩, ⟨30,4,true,(163501/200000)⟩, ⟨31,13,true,(699581/1000000)⟩, ⟨32,2,true,(163501/200000)⟩, ⟨33,6,true,(34357/62500)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31/251),(63011/125000)), ((31/251),(91723/250000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((669857/1000000),(207079/250000)), ((4471/12500),(516919/1000000)), ((199491/1000000),(113413/200000)), ((306729/1000000),(627607/1000000)), ((237331/250000),1), ((31/251),(36499/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup5 : List Cut := [⟨1,10,true,(52261/62500)⟩, ⟨34,10,true,(237331/250000)⟩, ⟨4,13,true,(182101/200000)⟩, ⟨5,13,true,(237331/250000)⟩, ⟨35,6,false,(207079/250000)⟩, ⟨9,0,false,(63011/125000)⟩, ⟨36,6,true,(669857/1000000)⟩, ⟨36,7,true,(4471/12500)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((31/251),(63011/125000)), ((31/251),(91723/250000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((669857/1000000),(406243/500000)), ((4471/12500),(63073/125000)), ((3801/12500),(113413/200000)), ((72973/200000),(622267/1000000)), ((237331/250000),1), ((31/251),(36499/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup6 : List Cut := [⟨37,8,true,(208439/1000000)⟩, ⟨38,8,true,(151829/500000)⟩, ⟨38,9,true,(1821/5000)⟩, ⟨39,9,true,(72973/200000)⟩, ⟨23,7,false,(63073/125000)⟩, ⟨24,9,false,(622267/1000000)⟩, ⟨40,8,true,(3801/12500)⟩, ⟨35,6,false,(406243/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((31/251),(496833/1000000)), ((31/251),(91723/250000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((42637/62500),(406243/500000)), ((37429/100000),(497329/1000000)), ((154499/500000),(113413/200000)), ((72973/200000),(309563/500000)), ((237331/250000),1), ((31/251),(36499/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup7 : List Cut := [⟨35,7,true,(72391/200000)⟩, ⟨9,0,false,(496833/1000000)⟩, ⟨36,6,true,(42637/62500)⟩, ⟨36,7,true,(37429/100000)⟩, ⟨38,8,true,(154499/500000)⟩, ⟨18,9,false,(620589/1000000)⟩, ⟨23,7,false,(497329/1000000)⟩, ⟨24,9,false,(309563/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨41,8,false,(22619/40000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : UpperPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state48, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hAFP hAFQ hAEP hAEQ hBFQ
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
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  exact coordinate_bounds p hs hstate48

end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (9,3,7) false, Bracket.fact (8,9,6) false, Bracket.fact (8,1,7) true, Bracket.fact (7,8,9) true, Bracket.fact (1,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,9) true, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,1,6) false, Bracket.fact (2,5,6) false, Bracket.fact (2,4,7) true, Bracket.fact (2,4,6) false, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.upper_in_radial_octagon 0 p.upperP
  have hQ := p.upper_in_radial_octagon 1 p.upperQ
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,6) true) := by
    apply Bracket.fact_intro (0,3,6) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
            [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-3632084373871/15687500000000))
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
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-4750330618417/125500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,3,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-3856297023/12500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-14380946157/196093750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    apply Bracket.fact_intro (2,4,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 true
            [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((3568977627/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,4,6) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((21288421/315005000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    apply Bracket.fact_intro (2,5,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 true
            [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1])] ((-3881723474617/62750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,6) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,6) false) := by
    apply Bracket.fact_intro (2,1,6) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 6 true
            [(-1,[1, 7]), (-1,[5, 6]), (1,[1, 5])] ((-19754166659/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,6) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-1043184922229/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,1,7) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-109343837/800000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,6,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,6,9) true) := by
    apply Bracket.fact_intro (2,6,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 9 false
            [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7])] ((-748304643/2500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,6,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-35253729419/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (2,7,8) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((28947/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (2,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-5019/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,5,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-25203/100000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (3,5,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (3,6,9) true) := by
    apply Bracket.fact_intro (3,6,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 false
            [(-1,[6, 13]), (1,[2, 13]), (1,[7, 12]), (-1,[2, 7])] ((22358341917/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (3,6,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-113711947487/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (4,6,9) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-182873982907/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb18 := (Bracket.fact (4,7,9) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-274861899/3906250000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (5,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-64060553739/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (5,7,8) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (1,6,8) false) := by
    apply Bracket.fact_intro (1,6,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 true
            [(1,[6, 11]), (-1,[5, 6]), (-1,[7, 10]), (1,[5, 10])] ((90245298613/3137500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb21 := (Bracket.fact (1,6,8) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (7,8,9) true) := by
    apply Bracket.fact_intro (7,8,9) true
    have hl := p.domain.abs_clearance (a := 7) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 7 8 9 false
            [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12])] ((1453787861556687/15750250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb22 := (Bracket.fact (7,8,9) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (8,1,7) true) := by
    apply Bracket.fact_intro (8,1,7) true
    change 0 < sarea (W 8) (W 1) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 8 1 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (8,1,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (8,1,7) false) :: tb22
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,1,7) false hp,ht22⟩
    have hl := p.domain.triangle_checked (t := (1,6,8)) (sg := false) (ps := [7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
          [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((32619173103953/125500000000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb23 := (Bracket.fact (8,1,7) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  have hf23 : SFact.Holds W (Bracket.fact (8,9,6) false) := by
    apply Bracket.fact_intro (8,9,6) false
    change sarea (W 8) (W 9) (W 6) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 8 9 6 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (8,9,6)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (8,9,6) true) :: tb23
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (8,9,6) true hp,ht23⟩
    have hl := p.domain.quad_checked (q := (3,8,9,1)) (ps := [7, 6]) hts (by decide +kernel)
    have hu := Polynomial.le_of_corners [(1,[10, 13]), (-1,[11, 12]), (1,[2, 11]), (1,[5, 12]), (-1,[2, 5])]
      (by decide +kernel) Stage0.terminalBox.lower Stage0.terminalBox.upper (coords a h b c e f X)
      (71385623887/100000000000) (fun i _ => hbox i) (by decide +kernel)
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb24 := (Bracket.fact (8,9,6) false) :: tb23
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
    have hl := p.domain.quad_checked (q := (3,8,6,9)) (ps := [7]) hts (by decide +kernel)
    have hu := Polynomial.le_of_corners [(1,[7, 10]), (-1,[6, 11]), (1,[2, 11]), (1,[6, 13]), (-1,[2, 13]), (-1,[7, 12])]
      (by decide +kernel) Stage0.terminalBox.lower Stage0.terminalBox.upper (coords a h b c e f X)
      (108446352597499/251000000000000) (fun i _ => hbox i) (by decide +kernel)
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb25 := (Bracket.fact (9,3,7) false) :: tb24
  have ht25 : AllHold (SFact.Holds W) tb25 :=
    List.forall_mem_cons.mpr ⟨hf24,ht24⟩
  exact ht25

def seeds : List Endpoint := [⟨138, false, (3103829372749/10040000000000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (6898311/50200000)⟩, ⟨134, false, (220/251)⟩, ⟨125, false, (12813696663/15750250000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨16, false, (76779927/125500000)⟩, ⟨46, false, (54092039466831/125500000000000)⟩, ⟨34, false, (52265857573/63001000000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨569, true, (43930593147/200000000000)⟩, ⟨568, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6873332387251/10040000000000)⟩, ⟨157, true, (43713282881/200000000000)⟩, ⟨156, true, (2414013187/6250000000)⟩, ⟨148, true, (63501/100000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨138, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (279/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (163501/200000)⟩, ⟨349, true, (6699809842027/12550000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (163501/200000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨235, true, (450613/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (279/1000)⟩, ⟨45, true, (10735142427/63001000000)⟩, ⟨36, true, (3632084373871/15687500000000)⟩, ⟨13, true, (1638443521/6250000000)⟩, ⟨35, true, (163501/200000)⟩, ⟨34, true, (347/500)⟩]
theorem seeds_hold (p : UpperPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,8) false (3103829372749/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((3103829372749/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (6898311/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((6898311/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (12813696663/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((12813696663/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (76779927/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((76779927/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) false (54092039466831/125500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 false
              [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((54092039466831/125500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52265857573/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52265857573/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,9) false (43930593147/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-43930593147/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (6873332387251/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-6873332387251/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (43713282881/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-43713282881/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (2414013187/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-2414013187/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,1,8) true (63501/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 8 false
              [(1,[11]), (1,[5, 10]), (-1,[5]), (-1,[3, 10])] ((-63501/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (163501/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-163501/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (6699809842027/12550000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-6699809842027/12550000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (163501/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-163501/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,5) true (450613/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 false
              [(-1,[2]), (1,[1])] ((-450613/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10735142427/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10735142427/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,6) true (3632084373871/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 6 false
              [(-1,[2, 7]), (1,[0, 2]), (-1,[0, 6])] ((-3632084373871/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,1) true (1638443521/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 false
              [(-1,[2, 5]), (1,[0, 2])] ((-1638443521/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,5) true (163501/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-163501/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,1,6) 7
def clause : Clause := [[(1,[16]), (-1,[17]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,5,1) 6
def clause : Clause := [[(1,[135]), (-1,[356]), (-1,[156]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,1,8) 7
def clause : Clause := [[(1,[138]), (-1,[137]), (-1,[178]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (5,8,9) 6
def clause : Clause := [[(1,[589]), (-1,[568]), (-1,[689]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [[(-1,[34, 67]), (-1,[36, 47]), (1,[37, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [[(1,[46, 78]), (-1,[47, 68]), (-1,[48, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (-1,[13, 356]), (1,[36, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,4,1,7,8⟩
def clause : Clause := [[(1,[134, 378]), (-1,[347, 138]), (-1,[348, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,4,1,7,9⟩
def clause : Clause := [[(-1,[134, 379]), (1,[347, 139]), (-1,[349, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨3,4,1,8,9⟩
def clause : Clause := [[(1,[134, 389]), (-1,[348, 139]), (-1,[349, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(1,[135, 378]), (-1,[357, 138]), (-1,[358, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨3,1,6,7,8⟩
def clause : Clause := [[(1,[136, 378]), (-1,[137, 368]), (-1,[138, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨3,1,7,8,9⟩
def clause : Clause := [[(-1,[137, 389]), (-1,[138, 379]), (1,[139, 378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(-1,[235, 157]), (1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,3,1,6,7⟩
def clause : Clause := [[(-1,[135, 567]), (-1,[356, 157]), (1,[357, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨1,3,4,5,7⟩
def clause : Clause := [[(1,[134, 157]), (-1,[135, 147]), (-1,[137, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨1,3,4,7,8⟩
def clause : Clause := [[(-1,[134, 178]), (-1,[137, 148]), (1,[138, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨1,3,5,6,7⟩
def clause : Clause := [[(-1,[135, 167]), (1,[136, 157]), (-1,[137, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,3,5,7,8⟩
def clause : Clause := [[(-1,[135, 178]), (-1,[137, 158]), (1,[138, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,3,5,8,9⟩
def clause : Clause := [[(1,[135, 189]), (-1,[138, 159]), (-1,[139, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,3,7,8,9⟩
def clause : Clause := [[(-1,[137, 189]), (1,[138, 179]), (-1,[139, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨1,4,5,7,8⟩
def clause : Clause := [[(-1,[145, 178]), (1,[147, 158]), (-1,[148, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨1,5,6,7,8⟩
def clause : Clause := [[(-1,[156, 178]), (-1,[157, 168]), (1,[158, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,5,7,8,9⟩
def clause : Clause := [[(1,[157, 189]), (-1,[158, 179]), (-1,[159, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨6,0,3,1,7⟩
def clause : Clause := [[(-1,[36, 167]), (1,[16, 367]), (-1,[67, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨6,0,5,1,7⟩
def clause : Clause := [[(-1,[56, 167]), (1,[16, 567]), (-1,[67, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨6,3,5,7,8⟩
def clause : Clause := [[(-1,[356, 678]), (1,[367, 568]), (-1,[368, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (-1,[47, 357]), (1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(1,[37, 567]), (-1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨7,0,3,1,8⟩
def clause : Clause := [[(-1,[37, 178]), (1,[17, 378]), (-1,[78, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨7,0,4,5,1⟩
def clause : Clause := [[(-1,[47, 157]), (1,[57, 147]), (-1,[17, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨7,0,4,1,6⟩
def clause : Clause := [[(-1,[47, 167]), (1,[17, 467]), (-1,[67, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨7,0,5,1,6⟩
def clause : Clause := [[(-1,[57, 167]), (1,[17, 567]), (-1,[67, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨7,0,1,6,8⟩
def clause : Clause := [[(-1,[17, 678]), (-1,[67, 178]), (1,[78, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(-1,[357, 178]), (-1,[137, 578]), (1,[378, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨7,3,1,6,8⟩
def clause : Clause := [[(-1,[137, 678]), (-1,[367, 178]), (1,[378, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨7,4,5,1,6⟩
def clause : Clause := [[(-1,[457, 167]), (1,[147, 567]), (-1,[467, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.plucker ⟨7,5,1,6,8⟩
def clause : Clause := [[(-1,[157, 678]), (-1,[567, 178]), (1,[578, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.plucker ⟨8,0,3,4,1⟩
def clause : Clause := [[(1,[38, 148]), (-1,[48, 138]), (1,[18, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨8,0,3,1,7⟩
def clause : Clause := [[(-1,[38, 178]), (1,[18, 378]), (-1,[78, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.plucker ⟨8,0,4,5,1⟩
def clause : Clause := [[(-1,[48, 158]), (1,[58, 148]), (-1,[18, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.plucker ⟨8,0,5,1,7⟩
def clause : Clause := [[(-1,[58, 178]), (1,[18, 578]), (-1,[78, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨8,0,5,1,9⟩
def clause : Clause := [[(-1,[58, 189]), (-1,[18, 589]), (1,[89, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.plucker ⟨8,0,5,6,9⟩
def clause : Clause := [[(-1,[58, 689]), (1,[68, 589]), (-1,[89, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.plucker ⟨8,0,1,6,7⟩
def clause : Clause := [[(1,[18, 678]), (-1,[68, 178]), (-1,[78, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨8,0,1,6,9⟩
def clause : Clause := [[(-1,[18, 689]), (-1,[68, 189]), (1,[89, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause]
theorem clauses_hold (_p : UpperPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [7, 42, 14], ⟨17, false, (425793/1000000)⟩⟩, ⟨.polynomial 1, [2, 34, 22], ⟨136, false, (99313/250000)⟩⟩, ⟨.polynomial 1, [3, 35, 33], ⟨156, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [3, 33, 15], ⟨378, false, (123147/1000000)⟩⟩, ⟨.polynomial 3, [21, 20, 14], ⟨589, true, (101413/250000)⟩⟩, ⟨.polynomial 4, [54, 50, 52, 51, 14], ⟨56, true, (64497/200000)⟩⟩, ⟨.polynomial 5, [56, 48, 53, 50, 14], ⟨37, true, (99851/500000)⟩⟩, ⟨.polynomial 6, [51, 48, 50, 49, 15], ⟨78, true, (169811/1000000)⟩⟩]
def state0 : List Endpoint := [⟨78, true, (169811/1000000)⟩, ⟨37, true, (99851/500000)⟩, ⟨56, true, (64497/200000)⟩, ⟨589, true, (101413/250000)⟩, ⟨378, false, (123147/1000000)⟩, ⟨156, false, (100899/200000)⟩, ⟨136, false, (99313/250000)⟩, ⟨17, false, (425793/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [57, 39, 56, 41, 9], ⟨36, true, (144019/500000)⟩⟩, ⟨.polynomial 8, [47, 38, 45, 43, 12], ⟨358, true, (63027/500000)⟩⟩, ⟨.polynomial 9, [13, 6, 46, 40, 39], ⟨347, false, (177937/500000)⟩⟩, ⟨.polynomial 10, [48, 37, 46, 41, 0], ⟨139, true, (353147/1000000)⟩⟩, ⟨.polynomial 11, [48, 0, 47, 41, 15], ⟨389, true, (103701/500000)⟩⟩, ⟨.polynomial 12, [14, 9, 3, 43, 42], ⟨357, false, (43107/125000)⟩⟩, ⟨.polynomial 13, [44, 41, 43, 42, 10], ⟨136, true, (70233/250000)⟩⟩, ⟨.polynomial 13, [13, 11, 45, 42, 44], ⟨367, false, (72171/500000)⟩⟩]
def state1 : List Endpoint := [⟨367, false, (72171/500000)⟩, ⟨136, true, (70233/250000)⟩, ⟨357, false, (43107/125000)⟩, ⟨389, true, (103701/500000)⟩, ⟨139, true, (353147/1000000)⟩, ⟨347, false, (177937/500000)⟩, ⟨358, true, (63027/500000)⟩, ⟨36, true, (144019/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [46, 3, 45, 42, 12], ⟨139, true, (11479/31250)⟩⟩, ⟨.polynomial 15, [21, 3, 56, 51, 57], ⟨157, false, (56737/125000)⟩⟩, ⟨.polynomial 16, [4, 15, 51, 38, 52], ⟨567, false, (11747/62500)⟩⟩, ⟨.polynomial 17, [22, 1, 49, 44, 53], ⟨147, false, (236299/500000)⟩⟩, ⟨.polynomial 18, [57, 32, 50, 42, 20], ⟨147, true, (436957/1000000)⟩⟩, ⟨.polynomial 19, [19, 3, 51, 42, 55], ⟨167, false, (11039/62500)⟩⟩, ⟨.polynomial 20, [56, 34, 52, 41, 4], ⟨138, true, (307769/1000000)⟩⟩, ⟨.polynomial 20, [57, 35, 53, 42, 23], ⟨157, true, (225937/500000)⟩⟩]
def state2 : List Endpoint := [⟨157, true, (225937/500000)⟩, ⟨138, true, (307769/1000000)⟩, ⟨167, false, (11039/62500)⟩, ⟨147, true, (436957/1000000)⟩, ⟨147, false, (236299/500000)⟩, ⟨567, false, (11747/62500)⟩, ⟨157, false, (56737/125000)⟩, ⟨139, true, (11479/31250)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨157, true, (225937/500000)⟩, ⟨138, true, (307769/1000000)⟩, ⟨167, false, (11039/62500)⟩, ⟨147, true, (436957/1000000)⟩, ⟨147, false, (236299/500000)⟩, ⟨567, false, (11747/62500)⟩, ⟨157, false, (56737/125000)⟩, ⟨139, true, (11479/31250)⟩, ⟨367, false, (72171/500000)⟩, ⟨136, true, (70233/250000)⟩, ⟨347, false, (177937/500000)⟩, ⟨36, true, (144019/500000)⟩, ⟨78, true, (169811/1000000)⟩, ⟨37, true, (99851/500000)⟩, ⟨56, true, (64497/200000)⟩, ⟨589, true, (101413/250000)⟩, ⟨378, false, (123147/1000000)⟩, ⟨17, false, (425793/1000000)⟩, ⟨138, false, (3103829372749/10040000000000)⟩, ⟨348, false, (6898311/50200000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨16, false, (76779927/125500000)⟩, ⟨689, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨168, true, (93/1000)⟩, ⟨578, true, (279/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (6873332387251/10040000000000)⟩, ⟨156, true, (2414013187/6250000000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨357, true, (279/1000)⟩, ⟨356, true, (93/1000)⟩, ⟨135, true, (163501/200000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 17, 18, 19, 20, 23, 24, 26, 29, 30, 31, 34, 35, 36, 37, 39, 42, 43, 45, 47, 48, 49, 51, 54, 56, 57, 58, 66, 67, 68] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 20, [18, 6, 35, 29, 25], ⟨135, false, (412113/500000)⟩⟩, ⟨.polynomial 20, [19, 7, 39, 26, 36], ⟨158, false, (172829/250000)⟩⟩, ⟨.polynomial 21, [3, 30, 9, 31, 1], ⟨189, true, (13593/40000)⟩⟩, ⟨.polynomial 22, [38, 0, 10, 28, 21], ⟨179, true, (212731/1000000)⟩⟩, ⟨.polynomial 23, [8, 2, 37, 29, 4], ⟨148, false, (697603/1000000)⟩⟩, ⟨.polynomial 24, [35, 30, 5, 31, 3], ⟨167, true, (28187/250000)⟩⟩, ⟨.polynomial 25, [35, 2, 34, 31, 12], ⟨189, true, (339909/1000000)⟩⟩, ⟨.polynomial 26, [18, 1, 46, 16, 29], ⟨367, true, (23947/250000)⟩⟩]
def state3 : List Endpoint := [⟨367, true, (23947/250000)⟩, ⟨189, true, (339909/1000000)⟩, ⟨167, true, (28187/250000)⟩, ⟨148, false, (697603/1000000)⟩, ⟨179, true, (212731/1000000)⟩, ⟨189, true, (13593/40000)⟩, ⟨158, false, (172829/250000)⟩, ⟨135, false, (412113/500000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 27, [22, 2, 47, 38, 30], ⟨567, true, (1846/15625)⟩⟩, ⟨.polynomial 28, [46, 33, 43, 0, 17], ⟨568, true, (3401/25000)⟩⟩, ⟨.polynomial 29, [23, 42, 51, 46, 20], ⟨57, true, (62549/500000)⟩⟩, ⟨.polynomial 30, [0, 3, 50, 47, 16], ⟨37, true, (100903/500000)⟩⟩, ⟨.polynomial 31, [0, 37, 24, 47, 28], ⟨17, true, (280643/1000000)⟩⟩, ⟨.polynomial 32, [54, 13, 0, 45, 17], ⟨57, true, (36037/250000)⟩⟩, ⟨.polynomial 33, [55, 8, 53, 17, 31], ⟨467, true, (1876/15625)⟩⟩, ⟨.polynomial 34, [1, 9, 54, 15, 20], ⟨17, true, (310061/1000000)⟩⟩]
def state4 : List Endpoint := [⟨17, true, (310061/1000000)⟩, ⟨467, true, (1876/15625)⟩, ⟨57, true, (36037/250000)⟩, ⟨17, true, (280643/1000000)⟩, ⟨37, true, (100903/500000)⟩, ⟨57, true, (62549/500000)⟩, ⟨568, true, (3401/25000)⟩, ⟨567, true, (1846/15625)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 34, [2, 10, 55, 16, 33], ⟨567, true, (68433/500000)⟩⟩, ⟨.polynomial 35, [1, 41, 56, 42, 19], ⟨78, true, (53057/250000)⟩⟩, ⟨.polynomial 36, [54, 43, 53, 45, 24], ⟨378, true, (11433/100000)⟩⟩, ⟨.polynomial 36, [35, 25, 55, 44, 54], ⟨578, false, (20127/62500)⟩⟩, ⟨.polynomial 37, [56, 44, 1, 3, 0], ⟨367, true, (129163/1000000)⟩⟩, ⟨.polynomial 38, [56, 45, 0, 46, 37], ⟨167, true, (5243/31250)⟩⟩, ⟨.polynomial 39, [54, 0, 7, 22, 26], ⟨567, true, (73907/500000)⟩⟩, ⟨.polynomial 40, [3, 25, 0, 48, 23], ⟨678, false, (23863/250000)⟩⟩]
def state5 : List Endpoint := [⟨678, false, (23863/250000)⟩, ⟨567, true, (73907/500000)⟩, ⟨167, true, (5243/31250)⟩, ⟨367, true, (129163/1000000)⟩, ⟨578, false, (20127/62500)⟩, ⟨378, true, (11433/100000)⟩, ⟨78, true, (53057/250000)⟩, ⟨567, true, (68433/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨678, false, (23863/250000)⟩, ⟨578, false, (20127/62500)⟩, ⟨78, true, (53057/250000)⟩, ⟨568, true, (3401/25000)⟩, ⟨189, true, (339909/1000000)⟩, ⟨148, false, (697603/1000000)⟩, ⟨158, false, (172829/250000)⟩, ⟨138, true, (307769/1000000)⟩, ⟨589, true, (101413/250000)⟩, ⟨378, false, (123147/1000000)⟩, ⟨348, false, (6898311/50200000)⟩, ⟨89, false, (220/251)⟩, ⟨18, false, (189/251)⟩, ⟨689, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨158, true, (6873332387251/10040000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨48, true, (347/500)⟩]
theorem retainChecked6 : references state5 [0, 4, 6, 14, 17, 19, 22, 25, 39, 40, 43, 44, 45, 47, 49, 53, 55, 64] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 41, [17, 7, 12, 10, 5], ⟨38, true, (39463/250000)⟩⟩, ⟨.polynomial 42, [0, 15, 3, 8, 10], ⟨18, true, (649609/1000000)⟩⟩, ⟨.polynomial 43, [19, 17, 0, 18, 7], ⟨58, true, (38383/50000)⟩⟩, ⟨.polynomial 44, [0, 17, 5, 18, 4], ⟨18, true, (33643/50000)⟩⟩, ⟨.polynomial 45, [1, 8, 0, 12, 10], ⟨89, true, (193067/250000)⟩⟩, ⟨.polynomial 45, [16, 11, 2, 9, 1], ⟨589, false, (512737/1000000)⟩⟩, ⟨.polynomial 46, [3, 19, 1, 9, 0], ⟨68, true, (43017/125000)⟩⟩, ⟨.polynomial 47, [19, 7, 0, 21, 9], ⟨168, false, (93931/500000)⟩⟩]
def state6 : List Endpoint := [⟨168, false, (93931/500000)⟩, ⟨68, true, (43017/125000)⟩, ⟨589, false, (512737/1000000)⟩, ⟨89, true, (193067/250000)⟩, ⟨18, true, (33643/50000)⟩, ⟨58, true, (38383/50000)⟩, ⟨18, true, (649609/1000000)⟩, ⟨38, true, (39463/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 48, [4, 21, 1, 12, 0], ⟨89, true, (955759/1000000)⟩⟩]
def state7 : List Endpoint := [⟨89, true, (955759/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hAFP hAFQ hAEP hAEQ hBFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  have hstate0 := replayWithCorners_sound hs hx hr hb checked0
  have hstate1 := replayWithCorners_sound hs hx hr hstate0 checked1
  have hstate2 := replayWithCorners_sound hs hx hr hstate1 checked2
  have hkept3 := retain_endpoints hstate2 retainChecked3
  have hstate3 := replayWithCorners_sound hs hx hr hkept3 checked3
  have hstate4 := replayWithCorners_sound hs hx hr hstate3 checked4
  have hstate5 := replayWithCorners_sound hs hx hr hstate4 checked5
  have hkept6 := retain_endpoints hstate5 retainChecked6
  have hstate6 := replayWithCorners_sound hs hx hr hkept6 checked6
  have hstate7 := replayWithCorners_sound hs hx hr hstate6 checked7
  exact false_of_endpoints (index := areaIndex (0,8,9))
    (l := 0) (u := 20) (low := (955759/1000000)) (high := (220/251))
    hstate7 (by decide +kernel) (by decide +kernel) (by norm_num)

end Stage1

theorem excluded (p : UpperPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 3 7)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : False := by
  have hbox := Stage0.phaseOne_box p hc hAFP hAFQ hAEP hAEQ hBFQ
  exact Stage1.excluded p hc hbox hAFP hAFQ hAEP hAEQ hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.UpperSigns.RE_HA.Rmmmmp
