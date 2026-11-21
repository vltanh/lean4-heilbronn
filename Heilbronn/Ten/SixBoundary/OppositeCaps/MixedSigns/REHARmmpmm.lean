module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHA
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.REHABoundsR

/-! The scalar contradiction of the HA/RE route Rmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmmpmm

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

open MixedSigns.RE_HA (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,0) true, Bracket.fact (6,4,2) false, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (7,2,1) false, Bracket.fact (3,6,9) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((253826001101/2750000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (3,5,6) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((39280574551353/552200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (4,6,9) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((10658156073769/690250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (5,6,8) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  let tb11 := (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (3,6,9) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .hull 4, .central false, .hull 3, false, false⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨6, .hull 5, .central false, .hull 3, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩]) ht3 (by rfl)
  let tb13 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,0) true) :: tb11
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
  have hf13 : SFact.Holds W (Bracket.fact (5,0,7) true) := by
    apply Bracket.fact_intro (5,0,7) true
    exact p.entry_cap_outside (k := 5) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb14 := (Bracket.fact (5,0,7) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (9,2,7) true) := by
    apply Bracket.fact_intro (9,2,7) true
    exact p.entry_cap_outside (k := 6) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb15 := (Bracket.fact (9,2,7) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (5,0,6)) (sg := true) ht15 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht15 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb16 := (Bracket.fact (2,5,7) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (0,7,9) true) :: (Bracket.fact (0,4,7) false) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyTrace_sound (steps := [(⟨0,2,4,6,7⟩, Bracket.fact (0,4,7) false), (⟨0,2,4,7,9⟩, Bracket.fact (0,7,9) true)]) ht16 (by decide +kernel)
  have hf18 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    have hp : InTriangle (W 6) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,0,6)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 7) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hp hq
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,4,7) false
    exact h
  let tb19 := (Bracket.fact (2,4,7) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨458, false, (1298235891/2761000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨127, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (279/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,5,8) true (1298235891/2761000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((1298235891/2761000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((31657/55000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (52743206361/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((52743206361/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (31657/55000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 2 9 true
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
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-109791801/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (690175889/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-690175889/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (283799081883/605000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-283799081883/605000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (10257793639/63001000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-10257793639/63001000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (5180129643639/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-5180129643639/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,2,3,4,8⟩
def clause : Clause := [[(-1,[23, 48]), (-1,[24, 38]), (1,[28, 34])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [[(-1,[34, 67]), (1,[36, 47]), (-1,[37, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [[(-1,[46, 78]), (1,[47, 68]), (-1,[48, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,0,3,7,8⟩
def clause : Clause := [[(1,[34, 478]), (-1,[47, 348]), (-1,[48, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨8,0,4,6,7⟩
def clause : Clause := [[(-1,[48, 678]), (-1,[68, 478]), (1,[78, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.six 0 3 2 4 6 9
def clause : Clause := [[(1,[246, 39]), (-1,[469, 23]), (-1,[269, 34]), (-1,[249, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 3 0 4 7 8
def clause : Clause := [[(-1,[47, 238]), (-1,[478, 23]), (-1,[78, 234]), (1,[48, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 2 7 3 4 5 1
def clause : Clause := [[(-1,[345, 127]), (-1,[145, 237]), (-1,[135, 247]), (1,[134, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (1,[467, 13]), (-1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 1 0 5 6 7
def clause : Clause := [[(-1,[56, 137]), (1,[567, 13]), (-1,[67, 135]), (-1,[57, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [[(-1,[34, 678]), (-1,[348, 67]), (1,[48, 367]), (-1,[38, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (-1,[347, 68]), (-1,[47, 368]), (1,[37, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 6 9 0 2 3 4
def clause : Clause := [[(-1,[23, 469]), (-1,[234, 69]), (-1,[34, 269]), (1,[24, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def terms : SignedPoly := earSupportTerms (8,0,1,5,4) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [((-10137/20000),[]), (1,[(4,0,3)]), (1,[(0,6,7)]), (1,[(3,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,5,7) 6
def clause : Clause := [[(1,[57]), (-1,[56]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [[(-1,[34, 59]), (1,[35, 49]), (-1,[39, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨4,0,3,7,9⟩
def clause : Clause := [[(1,[34, 479]), (-1,[47, 349]), (-1,[49, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (1,[257, 34]), (-1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (1,[78, 346]), (-1,[68, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 5 1 0 3 4 9
def clause : Clause := [[(-1,[34, 159]), (-1,[349, 15]), (1,[49, 135]), (-1,[39, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.supportQuad (0,4,8,3) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨0,4,5,6,7⟩
def clause : Clause := [[(-1,[45, 67]), (-1,[46, 57]), (1,[47, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := earSupportTerms (2,3,4,9,1) true (67081/40000)
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.plucker ⟨0,2,4,6,7⟩
def clause : Clause := [[(-1,[24, 67]), (1,[26, 47]), (-1,[27, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 0 4 2 3 6 9
def clause : Clause := [[(-1,[236, 49]), (1,[369, 24]), (-1,[269, 34]), (-1,[239, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 8 0 1 5 4 false (66/125) (38/125) (351/1000) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,5,4) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (1,5,4) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 1 5 4 true
              [(1,[3, 4]), (-1,[4, 5]), (-1,[]), (1,[5])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]))) (by decide +kernel),
    signed_clause hs C24.terms (by
      have hS := p.triangle_spread (i := 4) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 4) (b := 0) (c := 3) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,4)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 0)|+|sarea (W 6) (W 7) (W 3)| ≤ sarea (W 4) (W 0) (W 3) at hS
      have hb : sarea (W 6) (W 7) (W 0) < 0 := Bracket.read_sound (b := (6,7,0)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 0) (W 6) (W 7),sarea_cycle (W 3) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (0,4,8,3) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    signed_clause hs C41.terms (by simpa [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    ear_support_clause hs 2 3 4 9 1 true (66/125) (463/1000) (38/125) (67081/40000) (by decide +kernel) (by norm_num)
      (square_floor hs (2,3,4) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,4,9) true (463/1000) (81401818937/379637500000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (3,4,9) true (81401818937/379637500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-81401818937/379637500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 58, 49], ⟨468, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [9, 48, 22], ⟨47, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [68, 58, 67, 62, 15], ⟨28, true, (108087/1000000)⟩⟩, ⟨.polynomial 3, [66, 53, 64, 61, 1], ⟨36, true, (129087/1000000)⟩⟩, ⟨.polynomial 4, [62, 51, 60, 54, 2], ⟨68, true, (129087/1000000)⟩⟩, ⟨.polynomial 5, [62, 37, 61, 38, 18], ⟨478, true, (108087/1000000)⟩⟩, ⟨.polynomial 6, [49, 25, 43, 31, 11], ⟨149, true, (9303/100000)⟩⟩, ⟨.polynomial 7, [4, 39, 63, 52, 13], ⟨38, true, (113023/1000000)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (113023/1000000)⟩, ⟨149, true, (9303/100000)⟩, ⟨478, true, (108087/1000000)⟩, ⟨68, true, (129087/1000000)⟩, ⟨36, true, (129087/1000000)⟩, ⟨28, true, (108087/1000000)⟩, ⟨47, false, (566989/1000000)⟩, ⟨468, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [64, 25, 3, 2, 7], ⟨78, true, (138441/1000000)⟩⟩, ⟨.polynomial 9, [31, 75, 45, 72, 50, 5, 19], ⟨246, true, (60449/500000)⟩⟩, ⟨.polynomial 10, [67, 55, 4, 76, 1, 56, 18], ⟨237, true, (3097/31250)⟩⟩, ⟨.polynomial 11, [46, 49, 36, 0, 41, 53, 14], ⟨257, true, (9969/100000)⟩⟩, ⟨.polynomial 12, [70, 40, 62, 46, 69, 41, 23], ⟨467, true, (14257/125000)⟩⟩, ⟨.polynomial 13, [68, 41, 63, 43, 67, 42, 24], ⟨567, true, (14257/125000)⟩⟩, ⟨.polynomial 14, [77, 31, 46, 64, 6, 1, 22], ⟨367, true, (1429/12500)⟩⟩, ⟨.polynomial 15, [78, 32, 48, 10, 72, 42, 14], ⟨37, true, (180769/1000000)⟩⟩]
def state1 : List Endpoint := [⟨37, true, (180769/1000000)⟩, ⟨367, true, (1429/12500)⟩, ⟨567, true, (14257/125000)⟩, ⟨467, true, (14257/125000)⟩, ⟨257, true, (9969/100000)⟩, ⟨237, true, (3097/31250)⟩, ⟨246, true, (60449/500000)⟩, ⟨78, true, (138441/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [82, 38, 62, 64, 79, 52, 32], ⟨369, true, (71839/500000)⟩⟩, ⟨.polynomial 17, [81, 75, 7], ⟨24, true, (153449/500000)⟩⟩, ⟨.polynomial 18, [76, 68, 5], ⟨47, true, (37507/125000)⟩⟩, ⟨.polynomial 19, [27, 10, 13], ⟨47, false, (506461/1000000)⟩⟩, ⟨.polynomial 20, [75, 70, 6], ⟨57, true, (37507/125000)⟩⟩, ⟨.polynomial 21, [10, 63, 54], ⟨234, true, (17819/62500)⟩⟩, ⟨.polynomial 22, [9, 16, 39], ⟨468, true, (315143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [39, 13, 81, 87, 74, 60, 16], ⟨169, true, (118073/1000000)⟩⟩]
def state2 : List Endpoint := [⟨169, true, (118073/1000000)⟩, ⟨468, true, (315143/1000000)⟩, ⟨234, true, (17819/62500)⟩, ⟨57, true, (37507/125000)⟩, ⟨47, false, (506461/1000000)⟩, ⟨47, true, (37507/125000)⟩, ⟨24, true, (153449/500000)⟩, ⟨369, true, (71839/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [38, 60, 72, 88, 5, 66, 44], ⟨467, true, (25291/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [39, 61, 73, 89, 4, 13, 43], ⟨567, true, (7971/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [39, 59, 7, 10, 82, 58], ⟨478, true, (55213/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [7, 2, 77, 85, 90, 11], ⟨36, true, (160631/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [8, 3, 78, 86, 84, 19], ⟨68, true, (76429/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [37, 6, 0, 87, 95, 7, 74], ⟨236, true, (131997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [38, 7, 1, 88, 43, 62], ⟨346, false, (552347/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [39, 8, 2, 89, 39], ⟨468, false, (507131/1000000)⟩⟩]
def state3 : List Endpoint := [⟨468, false, (507131/1000000)⟩, ⟨346, false, (552347/1000000)⟩, ⟨236, true, (131997/1000000)⟩, ⟨68, true, (76429/500000)⟩, ⟨36, true, (160631/1000000)⟩, ⟨478, true, (55213/500000)⟩, ⟨567, true, (7971/62500)⟩, ⟨467, true, (25291/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨468, false, (507131/1000000)⟩, ⟨346, false, (552347/1000000)⟩, ⟨236, true, (131997/1000000)⟩, ⟨68, true, (76429/500000)⟩, ⟨36, true, (160631/1000000)⟩, ⟨478, true, (55213/500000)⟩, ⟨567, true, (7971/62500)⟩, ⟨467, true, (25291/200000)⟩, ⟨169, true, (118073/1000000)⟩, ⟨234, true, (17819/62500)⟩, ⟨24, true, (153449/500000)⟩, ⟨369, true, (71839/500000)⟩, ⟨367, true, (1429/12500)⟩, ⟨38, true, (113023/1000000)⟩, ⟨149, true, (9303/100000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 17, 24, 25, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 55, 56, 57, 58, 61, 62, 63, 64, 65, 68, 71, 72, 73, 74, 75, 76, 77, 80, 82, 83, 84, 85, 87, 88, 90, 91, 94, 95, 96, 98] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [21, 38, 44, 2, 46, 40, 14], ⟨469, true, (127899/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 32, 6, 8, 62, 5, 14], ⟨37, true, (229931/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [2, 33, 7, 9, 59, 5], ⟨78, true, (160553/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 34, 8, 10, 12, 5, 53], ⟨237, true, (1709/12500)⟩⟩, ⟨.polynomial 23, [61, 19], ⟨58, true, (460827/1000000)⟩⟩, ⟨.polynomial 24, [57, 17], ⟨34, true, (71417/100000)⟩⟩, ⟨.polynomial 25, [10, 60, 44], ⟨13, true, (346631/1000000)⟩⟩, ⟨.polynomial 26, [11, 58, 18], ⟨39, true, (397309/1000000)⟩⟩]
def state4 : List Endpoint := [⟨39, true, (397309/1000000)⟩, ⟨13, true, (346631/1000000)⟩, ⟨34, true, (71417/100000)⟩, ⟨58, true, (460827/1000000)⟩, ⟨237, true, (1709/12500)⟩, ⟨78, true, (160553/1000000)⟩, ⟨37, true, (229931/1000000)⟩, ⟨469, true, (127899/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [66, 60, 15], ⟨47, true, (62491/200000)⟩⟩, ⟨.polynomial 1, [31, 6, 14], ⟨47, false, (48201/100000)⟩⟩, ⟨.polynomial 28, [66, 62, 16], ⟨57, true, (4899/15625)⟩⟩, ⟨.polynomial 29, [7, 58, 53], ⟨234, true, (2017/6250)⟩⟩, ⟨.polynomial 30, [56, 55, 20], ⟨129, true, (304073/1000000)⟩⟩, ⟨.polynomial 2, [76, 70, 23, 26, 40], ⟨28, true, (118527/1000000)⟩⟩, ⟨.polynomial 31, [8, 69, 6, 73, 40], ⟨49, true, (149581/1000000)⟩⟩, ⟨.polynomial 3, [9, 67, 13, 73, 5], ⟨36, true, (45539/250000)⟩⟩]
def state5 : List Endpoint := [⟨36, true, (45539/250000)⟩, ⟨49, true, (149581/1000000)⟩, ⟨28, true, (118527/1000000)⟩, ⟨129, true, (304073/1000000)⟩, ⟨234, true, (2017/6250)⟩, ⟨57, true, (4899/15625)⟩, ⟨47, false, (48201/100000)⟩, ⟨47, true, (62491/200000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 4, [74, 13, 73, 68, 6], ⟨68, true, (164879/1000000)⟩⟩, ⟨.polynomial 5, [8, 58, 74, 59, 44], ⟨478, true, (27951/250000)⟩⟩, ⟨.polynomial 32, [9, 58, 3, 60, 45], ⟨479, true, (48321/500000)⟩⟩, ⟨.polynomial 33, [12, 52, 72, 58, 35], ⟨15, true, (26419/250000)⟩⟩, ⟨.polynomial 6, [68, 53, 7, 56, 39], ⟨149, true, (1209/12500)⟩⟩, ⟨.polynomial 7, [7, 62, 78, 71, 41], ⟨38, true, (57247/500000)⟩⟩, ⟨.polynomial 34, [71, 20, 57, 85, 69, 82, 49], ⟨257, true, (26693/250000)⟩⟩, ⟨.polynomial 9, [22, 86, 66, 17, 69, 7, 47], ⟨246, true, (140853/1000000)⟩⟩]
def state6 : List Endpoint := [⟨246, true, (140853/1000000)⟩, ⟨257, true, (26693/250000)⟩, ⟨38, true, (57247/500000)⟩, ⟨149, true, (1209/12500)⟩, ⟨15, true, (26419/250000)⟩, ⟨479, true, (48321/500000)⟩, ⟨478, true, (27951/250000)⟩, ⟨68, true, (164879/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [76, 65, 55, 18, 7, 66, 25], ⟨78, true, (81833/500000)⟩⟩, ⟨.polynomial 36, [19, 58, 65, 5, 17, 61, 42], ⟨49, true, (157613/1000000)⟩⟩, ⟨.polynomial 14, [20, 57, 67, 78, 4, 33, 48], ⟨367, true, (118919/1000000)⟩⟩, ⟨.polynomial 16, [90, 26, 15, 78, 21, 70, 57], ⟨369, true, (156993/1000000)⟩⟩, ⟨.polynomial 17, [90, 86, 4], ⟨24, true, (326853/1000000)⟩⟩, ⟨.polynomial 19, [51, 4, 11], ⟨47, false, (477519/1000000)⟩⟩, ⟨.polynomial 22, [37, 12, 61], ⟨468, true, (331259/1000000)⟩⟩, ⟨.polynomial 37, [25, 53], ⟨38, true, (57329/500000)⟩⟩]
def state7 : List Endpoint := [⟨38, true, (57329/500000)⟩, ⟨468, true, (331259/1000000)⟩, ⟨47, false, (477519/1000000)⟩, ⟨24, true, (326853/1000000)⟩, ⟨369, true, (156993/1000000)⟩, ⟨367, true, (118919/1000000)⟩, ⟨49, true, (157613/1000000)⟩, ⟨78, true, (81833/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [62, 8, 90, 94, 85, 19, 11], ⟨169, true, (2439/20000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [61, 76, 84, 95, 24, 80, 14], ⟨467, true, (129047/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [62, 77, 85, 96, 23, 11, 66], ⟨567, true, (65429/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [5, 1, 87, 93, 29, 33], ⟨36, true, (183869/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [6, 2, 88, 94, 93, 11], ⟨68, true, (41759/250000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [7, 3, 89, 95, 100, 25, 33], ⟨236, true, (73127/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [60, 7, 1, 96, 97, 33], ⟨56, true, (46517/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [61, 8, 2, 97, 66, 80], ⟨346, false, (67073/125000)⟩⟩]
def state8 : List Endpoint := [⟨346, false, (67073/125000)⟩, ⟨56, true, (46517/500000)⟩, ⟨236, true, (73127/500000)⟩, ⟨68, true, (41759/250000)⟩, ⟨36, true, (183869/1000000)⟩, ⟨567, true, (65429/500000)⟩, ⟨467, true, (129047/1000000)⟩, ⟨169, true, (2439/20000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨346, false, (67073/125000)⟩, ⟨56, true, (46517/500000)⟩, ⟨236, true, (73127/500000)⟩, ⟨68, true, (41759/250000)⟩, ⟨36, true, (183869/1000000)⟩, ⟨567, true, (65429/500000)⟩, ⟨467, true, (129047/1000000)⟩, ⟨169, true, (2439/20000)⟩, ⟨38, true, (57329/500000)⟩, ⟨468, true, (331259/1000000)⟩, ⟨24, true, (326853/1000000)⟩, ⟨369, true, (156993/1000000)⟩, ⟨367, true, (118919/1000000)⟩, ⟨49, true, (157613/1000000)⟩, ⟨149, true, (1209/12500)⟩, ⟨478, true, (27951/250000)⟩, ⟨234, true, (2017/6250)⟩, ⟨34, true, (71417/100000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨248, false, (41580/63001)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨35, true, (5180129643639/11000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 19, 22, 28, 34, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 97, 98, 99, 100, 102, 103] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [24, 9, 3, 58, 24], ⟨468, false, (492953/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [24, 41, 47, 3, 49, 43, 15], ⟨469, true, (130549/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [2, 8, 14, 46, 64, 12, 63], ⟨27, true, (144827/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 36, 18, 9, 20, 7, 11], ⟨37, true, (121729/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [3, 37, 19, 10, 61, 7], ⟨78, true, (168813/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [4, 38, 20, 11, 21, 7, 57], ⟨237, true, (2319/15625)⟩⟩, ⟨.polynomial 24, [60, 18], ⟨34, true, (718769/1000000)⟩⟩, ⟨.polynomial 25, [11, 63, 47], ⟨13, true, (369869/1000000)⟩⟩]
def state9 : List Endpoint := [⟨13, true, (369869/1000000)⟩, ⟨34, true, (718769/1000000)⟩, ⟨237, true, (2319/15625)⟩, ⟨78, true, (168813/1000000)⟩, ⟨37, true, (121729/500000)⟩, ⟨27, true, (144827/1000000)⟩, ⟨469, true, (130549/1000000)⟩, ⟨468, false, (492953/1000000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 26, [12, 61, 19], ⟨39, true, (216931/500000)⟩⟩, ⟨.polynomial 27, [67, 63, 15], ⟨47, true, (315047/1000000)⟩⟩, ⟨.polynomial 1, [34, 5, 25], ⟨47, false, (118093/250000)⟩⟩, ⟨.polynomial 28, [12, 65, 16], ⟨57, true, (79223/250000)⟩⟩, ⟨.polynomial 29, [6, 61, 56], ⟨234, true, (20901/62500)⟩⟩, ⟨.polynomial 30, [59, 58, 20], ⟨129, true, (6159/20000)⟩⟩, ⟨.polynomial 2, [76, 71, 24, 22, 43], ⟨28, true, (121859/1000000)⟩⟩, ⟨.polynomial 3, [8, 69, 11, 73, 4], ⟨36, true, (94721/500000)⟩⟩]
def state10 : List Endpoint := [⟨36, true, (94721/500000)⟩, ⟨28, true, (121859/1000000)⟩, ⟨129, true, (6159/20000)⟩, ⟨234, true, (20901/62500)⟩, ⟨57, true, (79223/250000)⟩, ⟨47, false, (118093/250000)⟩, ⟨47, true, (315047/1000000)⟩, ⟨39, true, (216931/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 38, [75, 70, 74, 4, 5], ⟨56, true, (23611/250000)⟩⟩, ⟨.polynomial 4, [75, 12, 74, 71, 6], ⟨68, true, (169869/1000000)⟩⟩, ⟨.polynomial 39, [78, 58, 2, 59, 45], ⟨356, true, (191913/1000000)⟩⟩, ⟨.polynomial 5, [9, 62, 76, 63, 48], ⟨478, true, (28023/250000)⟩⟩, ⟨.polynomial 32, [10, 62, 33, 64, 49], ⟨479, true, (98199/1000000)⟩⟩, ⟨.polynomial 33, [13, 56, 76, 62, 39], ⟨15, true, (13601/125000)⟩⟩, ⟨.polynomial 6, [72, 57, 8, 60, 43], ⟨149, true, (9729/100000)⟩⟩, ⟨.polynomial 7, [8, 66, 80, 75, 45], ⟨38, true, (114963/1000000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (114963/1000000)⟩, ⟨149, true, (9729/100000)⟩, ⟨15, true, (13601/125000)⟩, ⟨479, true, (98199/1000000)⟩, ⟨478, true, (28023/250000)⟩, ⟨356, true, (191913/1000000)⟩, ⟨68, true, (169869/1000000)⟩, ⟨56, true, (23611/250000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 34, [75, 20, 61, 86, 73, 84, 53], ⟨257, true, (13671/125000)⟩⟩, ⟨.polynomial 9, [23, 87, 70, 18, 73, 9, 51], ⟨246, true, (71779/500000)⟩⟩, ⟨.polynomial 35, [80, 69, 59, 19, 8, 70, 26], ⟨78, true, (21267/125000)⟩⟩, ⟨.polynomial 36, [20, 62, 69, 5, 18, 65, 46], ⟨49, true, (164017/1000000)⟩⟩, ⟨.polynomial 14, [21, 61, 71, 82, 4, 34, 52], ⟨367, true, (59981/500000)⟩⟩, ⟨.polynomial 16, [91, 27, 16, 82, 22, 74, 61], ⟨369, true, (79773/500000)⟩⟩, ⟨.polynomial 17, [91, 88, 4], ⟨24, true, (164779/500000)⟩⟩, ⟨.polynomial 40, [15, 14, 12], ⟨35, true, (475799/1000000)⟩⟩]
def state12 : List Endpoint := [⟨35, true, (475799/1000000)⟩, ⟨24, true, (164779/500000)⟩, ⟨369, true, (79773/500000)⟩, ⟨367, true, (59981/500000)⟩, ⟨49, true, (164017/1000000)⟩, ⟨78, true, (21267/125000)⟩, ⟨246, true, (71779/500000)⟩, ⟨257, true, (13671/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 19, [56, 5, 12], ⟨47, false, (470761/1000000)⟩⟩, ⟨.polynomial 20, [16, 87, 38], ⟨57, true, (159151/500000)⟩⟩, ⟨.polynomial 22, [40, 14, 67], ⟨468, true, (334139/1000000)⟩⟩, ⟨.polynomial 37, [28, 59], ⟨38, true, (115397/1000000)⟩⟩, ⟨.polynomial 41, [23], ⟨123, true, (20901/62500)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,9, true⟩, [69, 11, 95, 98, 92, 23, 14], ⟨169, true, (122549/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [68, 83, 91, 99, 28, 87, 17], ⟨467, true, (129717/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [69, 84, 92, 100, 5, 14, 73], ⟨567, true, (132047/1000000)⟩⟩]
def state13 : List Endpoint := [⟨567, true, (132047/1000000)⟩, ⟨467, true, (129717/1000000)⟩, ⟨169, true, (122549/1000000)⟩, ⟨123, true, (20901/62500)⟩, ⟨38, true, (115397/1000000)⟩, ⟨468, true, (334139/1000000)⟩, ⟨57, true, (159151/500000)⟩, ⟨47, false, (470761/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨567, true, (132047/1000000)⟩, ⟨467, true, (129717/1000000)⟩, ⟨169, true, (122549/1000000)⟩, ⟨123, true, (20901/62500)⟩, ⟨38, true, (115397/1000000)⟩, ⟨468, true, (334139/1000000)⟩, ⟨57, true, (159151/500000)⟩, ⟨47, false, (470761/1000000)⟩, ⟨35, true, (475799/1000000)⟩, ⟨24, true, (164779/500000)⟩, ⟨369, true, (79773/500000)⟩, ⟨367, true, (59981/500000)⟩, ⟨49, true, (164017/1000000)⟩, ⟨78, true, (21267/125000)⟩, ⟨246, true, (71779/500000)⟩, ⟨149, true, (9729/100000)⟩, ⟨478, true, (28023/250000)⟩, ⟨36, true, (94721/500000)⟩, ⟨234, true, (20901/62500)⟩, ⟨34, true, (718769/1000000)⟩, ⟨237, true, (2319/15625)⟩, ⟨37, true, (121729/500000)⟩, ⟨27, true, (144827/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 24, 27, 33, 34, 36, 37, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 102] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [31, 44, 60, 17, 8, 45], ⟨356, true, (963/5000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [8, 2, 59, 63, 10, 23], ⟨26, true, (18743/200000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [9, 3, 60, 64, 21, 23], ⟨36, true, (19009/100000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,5, true⟩, [10, 4, 61, 65, 66, 9], ⟨56, true, (47523/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [11, 5, 62, 66, 65, 17], ⟨68, true, (21339/125000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [12, 6, 63, 67, 69, 23, 25], ⟨236, true, (151639/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [34, 11, 1, 68, 39, 53], ⟨346, false, (532497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [35, 12, 2, 69, 35], ⟨468, false, (489277/1000000)⟩⟩]
def state14 : List Endpoint := [⟨468, false, (489277/1000000)⟩, ⟨346, false, (532497/1000000)⟩, ⟨236, true, (151639/1000000)⟩, ⟨68, true, (21339/125000)⟩, ⟨56, true, (47523/500000)⟩, ⟨36, true, (19009/100000)⟩, ⟨26, true, (18743/200000)⟩, ⟨356, true, (963/5000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [35, 52, 58, 2, 60, 54, 23], ⟨469, true, (130959/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [2, 10, 20, 57, 73, 18, 7], ⟨27, true, (146417/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 47, 26, 11, 29, 7, 14], ⟨37, true, (49439/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [3, 48, 27, 12, 72, 6], ⟨78, true, (85511/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [4, 49, 28, 13, 30, 6, 68], ⟨237, true, (152321/1000000)⟩⟩, ⟨.polynomial 42, [16, 38], ⟨239, true, (219639/1000000)⟩⟩, ⟨.polynomial 24, [72, 25], ⟨34, true, (179953/250000)⟩⟩, ⟨.polynomial 43, [13, 77, 29], ⟨24, true, (330273/1000000)⟩⟩]
def state15 : List Endpoint := [⟨24, true, (330273/1000000)⟩, ⟨34, true, (179953/250000)⟩, ⟨239, true, (219639/1000000)⟩, ⟨237, true, (152321/1000000)⟩, ⟨78, true, (85511/500000)⟩, ⟨37, true, (49439/200000)⟩, ⟨27, true, (146417/1000000)⟩, ⟨469, true, (130959/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 44, [13, 12, 15], ⟨35, true, (59717/125000)⟩⟩, ⟨.polynomial 25, [14, 77, 61], ⟨13, true, (37609/100000)⟩⟩, ⟨.polynomial 26, [15, 75, 28], ⟨39, true, (110659/250000)⟩⟩, ⟨.polynomial 27, [81, 77, 20], ⟨47, true, (315717/1000000)⟩⟩, ⟨.polynomial 1, [48, 8, 36], ⟨47, false, (3759/8000)⟩⟩, ⟨.polynomial 28, [17, 79, 21], ⟨57, true, (320093/1000000)⟩⟩, ⟨.polynomial 29, [9, 75, 70], ⟨234, true, (338321/1000000)⟩⟩, ⟨.polynomial 30, [73, 72, 25], ⟨129, true, (308549/1000000)⟩⟩]
def state16 : List Endpoint := [⟨129, true, (308549/1000000)⟩, ⟨234, true, (338321/1000000)⟩, ⟨57, true, (320093/1000000)⟩, ⟨47, false, (3759/8000)⟩, ⟨47, true, (315717/1000000)⟩, ⟨39, true, (110659/250000)⟩, ⟨13, true, (37609/100000)⟩, ⟨35, true, (59717/125000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 45, [8, 82, 14, 86, 3], ⟨26, true, (23587/250000)⟩⟩, ⟨.polynomial 3, [10, 83, 14, 87, 4], ⟨36, true, (95697/500000)⟩⟩, ⟨.polynomial 38, [89, 84, 88, 4, 5], ⟨56, true, (4779/50000)⟩⟩, ⟨.polynomial 4, [89, 15, 88, 85, 6], ⟨68, true, (171209/1000000)⟩⟩, ⟨.polynomial 39, [11, 72, 2, 73, 59], ⟨356, true, (194167/1000000)⟩⟩, ⟨.polynomial 5, [9, 76, 90, 77, 62], ⟨478, true, (56083/500000)⟩⟩, ⟨.polynomial 32, [10, 76, 42, 78, 63], ⟨479, true, (49541/500000)⟩⟩, ⟨.polynomial 33, [13, 70, 90, 76, 54], ⟨15, true, (54823/500000)⟩⟩]
def state17 : List Endpoint := [⟨15, true, (54823/500000)⟩, ⟨479, true, (49541/500000)⟩, ⟨478, true, (56083/500000)⟩, ⟨356, true, (194167/1000000)⟩, ⟨68, true, (171209/1000000)⟩, ⟨56, true, (4779/50000)⟩, ⟨36, true, (95697/500000)⟩, ⟨26, true, (23587/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 6, [86, 71, 8, 74, 58], ⟨149, true, (48689/500000)⟩⟩, ⟨.polynomial 34, [88, 22, 74, 97, 86, 16, 66], ⟨257, true, (55421/500000)⟩⟩, ⟨.polynomial 9, [25, 98, 83, 19, 86, 8, 64], ⟨246, true, (144229/1000000)⟩⟩, ⟨.polynomial 46, [29, 47, 84, 20, 21, 97, 71], ⟨369, true, (162667/1000000)⟩⟩, ⟨.polynomial 35, [94, 83, 73, 21, 8, 84, 29], ⟨78, true, (85929/500000)⟩⟩, ⟨.polynomial 36, [22, 76, 83, 5, 18, 79, 61], ⟨49, true, (165569/1000000)⟩⟩, ⟨.polynomial 14, [23, 75, 85, 96, 42, 39, 66], ⟨367, true, (30067/250000)⟩⟩, ⟨.polynomial 17, [14, 101, 4], ⟨24, true, (331577/1000000)⟩⟩]
def state18 : List Endpoint := [⟨24, true, (331577/1000000)⟩, ⟨367, true, (30067/250000)⟩, ⟨49, true, (165569/1000000)⟩, ⟨78, true, (85929/500000)⟩, ⟨369, true, (162667/1000000)⟩, ⟨246, true, (144229/1000000)⟩, ⟨257, true, (55421/500000)⟩, ⟨149, true, (48689/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨24, true, (331577/1000000)⟩, ⟨367, true, (30067/250000)⟩, ⟨49, true, (165569/1000000)⟩, ⟨78, true, (85929/500000)⟩, ⟨369, true, (162667/1000000)⟩, ⟨246, true, (144229/1000000)⟩, ⟨257, true, (55421/500000)⟩, ⟨149, true, (48689/500000)⟩, ⟨479, true, (49541/500000)⟩, ⟨478, true, (56083/500000)⟩, ⟨356, true, (194167/1000000)⟩, ⟨56, true, (4779/50000)⟩, ⟨36, true, (95697/500000)⟩, ⟨26, true, (23587/250000)⟩, ⟨129, true, (308549/1000000)⟩, ⟨234, true, (338321/1000000)⟩, ⟨47, true, (315717/1000000)⟩, ⟨34, true, (179953/250000)⟩, ⟨237, true, (152321/1000000)⟩, ⟨37, true, (49439/200000)⟩, ⟨27, true, (146417/1000000)⟩, ⟨567, true, (132047/1000000)⟩, ⟨467, true, (129717/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 20, 25, 27, 29, 30, 40, 41, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 40, [12, 11, 10], ⟨35, true, (481141/1000000)⟩⟩, ⟨.polynomial 19, [29, 4, 10], ⟨47, false, (93793/200000)⟩⟩, ⟨.polynomial 20, [13, 60, 23], ⟨57, true, (320627/1000000)⟩⟩, ⟨.polynomial 22, [25, 12, 40], ⟨468, true, (334883/1000000)⟩⟩, ⟨.polynomial 37, [21, 32], ⟨38, true, (28891/250000)⟩⟩, ⟨.polynomial 41, [20], ⟨123, true, (338321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [41, 57, 17, 19, 65, 20, 45], ⟨169, true, (61429/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [41, 56, 64, 20, 23, 60, 15], ⟨467, true, (64991/500000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (64991/500000)⟩, ⟨169, true, (61429/500000)⟩, ⟨123, true, (338321/1000000)⟩, ⟨38, true, (28891/250000)⟩, ⟨468, true, (334883/1000000)⟩, ⟨57, true, (320627/1000000)⟩, ⟨47, false, (93793/200000)⟩, ⟨35, true, (481141/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [42, 57, 65, 21, 5, 14, 46], ⟨567, true, (132661/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [40, 53, 69, 21, 8, 54], ⟨356, true, (194647/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [8, 2, 68, 72, 10, 30], ⟨26, true, (9479/100000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [9, 3, 69, 73, 28, 30], ⟨36, true, (95883/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,5, true⟩, [10, 4, 70, 74, 75, 9], ⟨56, true, (95871/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [11, 5, 71, 75, 74, 16], ⟨68, true, (171707/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [12, 6, 72, 76, 78, 29, 32], ⟨236, true, (153413/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [43, 11, 1, 77, 48, 62], ⟨346, false, (531391/1000000)⟩⟩]
def state20 : List Endpoint := [⟨346, false, (531391/1000000)⟩, ⟨236, true, (153413/1000000)⟩, ⟨68, true, (171707/1000000)⟩, ⟨56, true, (95871/1000000)⟩, ⟨36, true, (95883/500000)⟩, ⟨26, true, (9479/100000)⟩, ⟨356, true, (194647/1000000)⟩, ⟨567, true, (132661/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [44, 12, 2, 78, 44], ⟨468, false, (244141/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [44, 61, 67, 2, 69, 63, 24], ⟨469, true, (65511/500000)⟩⟩, ⟨.barycentric ⟨(3,4,6), 7, 0,2, false⟩, [2, 10, 19, 66, 82, 18, 7], ⟨27, true, (147309/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 56, 28, 11, 36, 7, 14], ⟨37, true, (62039/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 57, 29, 12, 35, 5, 76], ⟨237, true, (76801/500000)⟩⟩, ⟨.polynomial 42, [15, 46], ⟨239, true, (222203/1000000)⟩⟩, ⟨.polynomial 24, [80, 23], ⟨34, true, (360059/500000)⟩⟩, ⟨.polynomial 43, [12, 85, 28], ⟨24, true, (332019/1000000)⟩⟩]
def state21 : List Endpoint := [⟨24, true, (332019/1000000)⟩, ⟨34, true, (360059/500000)⟩, ⟨239, true, (222203/1000000)⟩, ⟨237, true, (76801/500000)⟩, ⟨37, true, (62039/250000)⟩, ⟨27, true, (147309/1000000)⟩, ⟨469, true, (65511/500000)⟩, ⟨468, false, (244141/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 44, [12, 11, 14], ⟨35, true, (120571/250000)⟩⟩, ⟨.polynomial 25, [13, 85, 69], ⟨13, true, (188883/500000)⟩⟩, ⟨.polynomial 26, [14, 83, 30], ⟨39, true, (447433/1000000)⟩⟩, ⟨.polynomial 27, [89, 85, 19], ⟨47, true, (157991/500000)⟩⟩, ⟨.polynomial 28, [15, 86, 19], ⟨57, true, (80383/250000)⟩⟩, ⟨.polynomial 29, [8, 82, 77], ⟨234, true, (169801/500000)⟩⟩, ⟨.polynomial 30, [80, 79, 23], ⟨129, true, (154429/500000)⟩⟩, ⟨.polynomial 2, [95, 92, 7, 26, 64], ⟨28, true, (61463/500000)⟩⟩]
def state22 : List Endpoint := [⟨28, true, (61463/500000)⟩, ⟨129, true, (154429/500000)⟩, ⟨234, true, (169801/500000)⟩, ⟨57, true, (80383/250000)⟩, ⟨47, true, (157991/500000)⟩, ⟨39, true, (447433/1000000)⟩, ⟨13, true, (188883/500000)⟩, ⟨35, true, (120571/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨28, true, (61463/500000)⟩, ⟨129, true, (154429/500000)⟩, ⟨234, true, (169801/500000)⟩, ⟨57, true, (80383/250000)⟩, ⟨47, true, (157991/500000)⟩, ⟨39, true, (447433/1000000)⟩, ⟨13, true, (188883/500000)⟩, ⟨35, true, (120571/250000)⟩, ⟨24, true, (332019/1000000)⟩, ⟨34, true, (360059/500000)⟩, ⟨239, true, (222203/1000000)⟩, ⟨237, true, (76801/500000)⟩, ⟨37, true, (62039/250000)⟩, ⟨27, true, (147309/1000000)⟩, ⟨469, true, (65511/500000)⟩, ⟨346, false, (531391/1000000)⟩, ⟨236, true, (153413/1000000)⟩, ⟨68, true, (171707/1000000)⟩, ⟨567, true, (132661/1000000)⟩, ⟨467, true, (64991/500000)⟩, ⟨38, true, (28891/250000)⟩, ⟨47, false, (93793/200000)⟩, ⟨49, true, (165569/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 23, 24, 27, 30, 34, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [8, 58, 13, 62, 21], ⟨26, true, (19011/200000)⟩⟩, ⟨.polynomial 3, [10, 59, 13, 63, 22], ⟨36, true, (192017/1000000)⟩⟩, ⟨.polynomial 38, [65, 60, 64, 5, 23], ⟨56, true, (96051/1000000)⟩⟩, ⟨.polynomial 39, [10, 47, 1, 48, 34], ⟨356, true, (195221/1000000)⟩⟩, ⟨.polynomial 5, [8, 51, 65, 52, 37], ⟨478, true, (28049/250000)⟩⟩, ⟨.polynomial 32, [9, 51, 27, 53, 38], ⟨479, true, (49661/500000)⟩⟩, ⟨.polynomial 33, [12, 45, 65, 51, 29], ⟨15, true, (6867/62500)⟩⟩, ⟨.polynomial 6, [61, 46, 8, 49, 33], ⟨149, true, (6089/62500)⟩⟩]
def state23 : List Endpoint := [⟨149, true, (6089/62500)⟩, ⟨15, true, (6867/62500)⟩, ⟨479, true, (49661/500000)⟩, ⟨478, true, (28049/250000)⟩, ⟨356, true, (195221/1000000)⟩, ⟨56, true, (96051/1000000)⟩, ⟨36, true, (192017/1000000)⟩, ⟨26, true, (19011/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 34, [63, 20, 49, 72, 61, 15, 41], ⟨257, true, (27883/250000)⟩⟩, ⟨.polynomial 9, [23, 73, 58, 18, 61, 7, 39], ⟨246, true, (144433/1000000)⟩⟩, ⟨.polynomial 46, [26, 32, 59, 19, 20, 72, 46], ⟨369, true, (8191/50000)⟩⟩, ⟨.polynomial 35, [69, 58, 48, 20, 28, 59, 26], ⟨78, true, (43089/250000)⟩⟩, ⟨.polynomial 36, [21, 51, 58, 5, 17, 54, 36], ⟨49, true, (166333/1000000)⟩⟩, ⟨.polynomial 14, [22, 50, 60, 71, 33, 32, 41], ⟨367, true, (963/8000)⟩⟩, ⟨.polynomial 17, [13, 76, 4], ⟨24, true, (41561/125000)⟩⟩, ⟨.polynomial 40, [13, 12, 11], ⟨35, true, (483289/1000000)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (483289/1000000)⟩, ⟨24, true, (41561/125000)⟩, ⟨367, true, (963/8000)⟩, ⟨49, true, (166333/1000000)⟩, ⟨78, true, (43089/250000)⟩, ⟨369, true, (8191/50000)⟩, ⟨246, true, (144433/1000000)⟩, ⟨257, true, (27883/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 19, [44, 4, 11], ⟨47, false, (468437/1000000)⟩⟩, ⟨.polynomial 20, [14, 75, 35], ⟨57, true, (20107/62500)⟩⟩, ⟨.polynomial 22, [37, 13, 55], ⟨468, true, (167589/500000)⟩⟩, ⟨.polynomial 37, [28, 47], ⟨38, true, (115613/1000000)⟩⟩, ⟨.polynomial 41, [22], ⟨123, true, (169801/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [56, 72, 18, 20, 80, 22, 60], ⟨169, true, (15381/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [56, 71, 79, 21, 26, 75, 16], ⟨467, true, (16259/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [57, 72, 80, 22, 5, 14, 61], ⟨567, true, (33237/250000)⟩⟩]
def state25 : List Endpoint := [⟨567, true, (33237/250000)⟩, ⟨467, true, (16259/125000)⟩, ⟨169, true, (15381/125000)⟩, ⟨123, true, (169801/500000)⟩, ⟨38, true, (115613/1000000)⟩, ⟨468, true, (167589/500000)⟩, ⟨57, true, (20107/62500)⟩, ⟨47, false, (468437/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [55, 68, 84, 22, 8, 69], ⟨356, true, (97681/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [8, 2, 83, 87, 10, 38], ⟨26, true, (19051/200000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [9, 3, 84, 88, 35, 38], ⟨36, true, (192233/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,5, true⟩, [10, 4, 85, 89, 90, 9], ⟨56, true, (19239/200000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [11, 5, 86, 90, 89, 16], ⟨68, true, (171999/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [12, 6, 87, 91, 93, 31, 40], ⟨236, true, (153989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [58, 11, 1, 92, 63, 77], ⟨346, false, (265533/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [59, 12, 2, 93, 59], ⟨468, false, (48799/100000)⟩⟩]
def state26 : List Endpoint := [⟨468, false, (48799/100000)⟩, ⟨346, false, (265533/500000)⟩, ⟨236, true, (153989/1000000)⟩, ⟨68, true, (171999/1000000)⟩, ⟨56, true, (19239/200000)⟩, ⟨36, true, (192233/1000000)⟩, ⟨26, true, (19051/200000)⟩, ⟨356, true, (97681/500000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [59, 76, 82, 2, 84, 78, 24], ⟨469, true, (26211/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [1, 70, 28, 10, 18, 7, 33], ⟨27, true, (147841/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 71, 29, 11, 43, 7, 14], ⟨37, true, (124217/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 72, 30, 12, 37, 5, 91], ⟨237, true, (154019/1000000)⟩⟩, ⟨.polynomial 42, [15, 61], ⟨239, true, (44609/200000)⟩⟩, ⟨.polynomial 24, [95, 23], ⟨34, true, (28809/40000)⟩⟩, ⟨.polynomial 43, [12, 100, 28], ⟨24, true, (20793/62500)⟩⟩, ⟨.polynomial 44, [12, 11, 14], ⟨35, true, (48379/100000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (48379/100000)⟩, ⟨24, true, (20793/62500)⟩, ⟨34, true, (28809/40000)⟩, ⟨239, true, (44609/200000)⟩, ⟨237, true, (154019/1000000)⟩, ⟨37, true, (124217/500000)⟩, ⟨27, true, (147841/1000000)⟩, ⟨469, true, (26211/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨35, true, (48379/100000)⟩, ⟨24, true, (20793/62500)⟩, ⟨34, true, (28809/40000)⟩, ⟨239, true, (44609/200000)⟩, ⟨237, true, (154019/1000000)⟩, ⟨37, true, (124217/500000)⟩, ⟨27, true, (147841/1000000)⟩, ⟨469, true, (26211/200000)⟩, ⟨346, false, (265533/500000)⟩, ⟨236, true, (153989/1000000)⟩, ⟨68, true, (171999/1000000)⟩, ⟨56, true, (19239/200000)⟩, ⟨36, true, (192233/1000000)⟩, ⟨567, true, (33237/250000)⟩, ⟨467, true, (16259/125000)⟩, ⟨169, true, (15381/125000)⟩, ⟨38, true, (115613/1000000)⟩, ⟨47, false, (468437/1000000)⟩, ⟨49, true, (166333/1000000)⟩, ⟨369, true, (8191/50000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 20, 23, 27, 29, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 25, [12, 57, 41], ⟨13, true, (378233/1000000)⟩⟩, ⟨.polynomial 26, [13, 55, 20], ⟨39, true, (449053/1000000)⟩⟩, ⟨.polynomial 27, [61, 57, 16], ⟨47, true, (39509/125000)⟩⟩, ⟨.polynomial 28, [14, 58, 16], ⟨57, true, (322143/1000000)⟩⟩, ⟨.polynomial 29, [8, 54, 49], ⟨234, true, (340019/1000000)⟩⟩, ⟨.polynomial 30, [52, 51, 20], ⟨129, true, (38631/125000)⟩⟩, ⟨.polynomial 2, [67, 64, 7, 22, 36], ⟨28, true, (61519/500000)⟩⟩, ⟨.polynomial 45, [8, 62, 13, 66, 24], ⟨26, true, (477/5000)⟩⟩]
def state28 : List Endpoint := [⟨26, true, (477/5000)⟩, ⟨28, true, (61519/500000)⟩, ⟨129, true, (38631/125000)⟩, ⟨234, true, (340019/1000000)⟩, ⟨57, true, (322143/1000000)⟩, ⟨47, true, (39509/125000)⟩, ⟨39, true, (449053/1000000)⟩, ⟨13, true, (378233/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 3, [10, 63, 13, 67, 25], ⟨36, true, (19231/100000)⟩⟩, ⟨.polynomial 38, [69, 64, 68, 5, 26], ⟨56, true, (2407/25000)⟩⟩, ⟨.polynomial 39, [10, 51, 1, 52, 38], ⟨356, true, (195627/1000000)⟩⟩, ⟨.polynomial 5, [8, 55, 69, 56, 41], ⟨478, true, (56103/500000)⟩⟩, ⟨.polynomial 32, [9, 55, 30, 57, 42], ⟨479, true, (9943/100000)⟩⟩, ⟨.polynomial 33, [12, 49, 69, 55, 33], ⟨15, true, (21987/200000)⟩⟩, ⟨.polynomial 6, [65, 50, 8, 53, 37], ⟨149, true, (24363/250000)⟩⟩, ⟨.polynomial 34, [67, 20, 53, 76, 65, 15, 45], ⟨257, true, (111753/1000000)⟩⟩]
def state29 : List Endpoint := [⟨257, true, (111753/1000000)⟩, ⟨149, true, (24363/250000)⟩, ⟨15, true, (21987/200000)⟩, ⟨479, true, (9943/100000)⟩, ⟨478, true, (56103/500000)⟩, ⟨356, true, (195627/1000000)⟩, ⟨56, true, (2407/25000)⟩, ⟨36, true, (19231/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 9, [23, 77, 62, 18, 65, 7, 43], ⟨246, true, (5781/40000)⟩⟩, ⟨.polynomial 46, [26, 35, 63, 19, 20, 76, 50], ⟨369, true, (164257/1000000)⟩⟩, ⟨.polynomial 35, [73, 62, 52, 20, 28, 63, 26], ⟨78, true, (172531/1000000)⟩⟩, ⟨.polynomial 36, [21, 55, 62, 5, 17, 58, 40], ⟨49, true, (41647/250000)⟩⟩, ⟨.polynomial 14, [22, 54, 64, 75, 36, 34, 45], ⟨367, true, (12041/100000)⟩⟩, ⟨.polynomial 17, [13, 80, 4], ⟨24, true, (13317/40000)⟩⟩, ⟨.polynomial 40, [13, 12, 11], ⟨35, true, (484217/1000000)⟩⟩, ⟨.polynomial 19, [48, 4, 11], ⟨47, false, (117063/250000)⟩⟩]
def state30 : List Endpoint := [⟨47, false, (117063/250000)⟩, ⟨35, true, (484217/1000000)⟩, ⟨24, true, (13317/40000)⟩, ⟨367, true, (12041/100000)⟩, ⟨49, true, (41647/250000)⟩, ⟨78, true, (172531/1000000)⟩, ⟨369, true, (164257/1000000)⟩, ⟨246, true, (5781/40000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 20, [14, 79, 37], ⟨57, true, (80557/250000)⟩⟩, ⟨.polynomial 22, [39, 13, 59], ⟨468, true, (167639/500000)⟩⟩, ⟨.polynomial 37, [28, 51], ⟨38, true, (115631/1000000)⟩⟩, ⟨.polynomial 41, [22], ⟨123, true, (340019/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [60, 76, 18, 20, 84, 22, 64], ⟨169, true, (61573/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [60, 75, 83, 21, 26, 79, 16], ⟨467, true, (32527/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [61, 76, 84, 22, 5, 14, 65], ⟨567, true, (133067/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [59, 72, 88, 22, 8, 73], ⟨356, true, (195687/1000000)⟩⟩]
def state31 : List Endpoint := [⟨356, true, (195687/1000000)⟩, ⟨567, true, (133067/1000000)⟩, ⟨467, true, (32527/250000)⟩, ⟨169, true, (61573/500000)⟩, ⟨123, true, (340019/1000000)⟩, ⟨38, true, (115631/1000000)⟩, ⟨468, true, (167639/500000)⟩, ⟨57, true, (80557/250000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [8, 2, 87, 91, 10, 38], ⟨26, true, (19097/200000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [9, 3, 88, 92, 35, 38], ⟨36, true, (96193/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,5, true⟩, [10, 4, 89, 93, 94, 9], ⟨56, true, (19267/200000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [11, 5, 90, 94, 93, 16], ⟨68, true, (86051/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [12, 6, 91, 95, 97, 31, 40], ⟨236, true, (154179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [62, 11, 1, 96, 67, 81], ⟨346, false, (530951/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [63, 12, 2, 97, 63], ⟨468, false, (487887/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [63, 80, 86, 2, 88, 82, 24], ⟨469, true, (5243/40000)⟩⟩]
def state32 : List Endpoint := [⟨469, true, (5243/40000)⟩, ⟨468, false, (487887/1000000)⟩, ⟨346, false, (530951/1000000)⟩, ⟨236, true, (154179/1000000)⟩, ⟨68, true, (86051/500000)⟩, ⟨56, true, (19267/200000)⟩, ⟨36, true, (96193/500000)⟩, ⟨26, true, (19097/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨469, true, (5243/40000)⟩, ⟨468, false, (487887/1000000)⟩, ⟨346, false, (530951/1000000)⟩, ⟨236, true, (154179/1000000)⟩, ⟨68, true, (86051/500000)⟩, ⟨56, true, (19267/200000)⟩, ⟨36, true, (96193/500000)⟩, ⟨26, true, (19097/200000)⟩, ⟨356, true, (195687/1000000)⟩, ⟨567, true, (133067/1000000)⟩, ⟨467, true, (32527/250000)⟩, ⟨169, true, (61573/500000)⟩, ⟨123, true, (340019/1000000)⟩, ⟨38, true, (115631/1000000)⟩, ⟨47, false, (117063/250000)⟩, ⟨24, true, (13317/40000)⟩, ⟨367, true, (12041/100000)⟩, ⟨49, true, (41647/250000)⟩, ⟨369, true, (164257/1000000)⟩, ⟨246, true, (5781/40000)⟩, ⟨478, true, (56103/500000)⟩, ⟨28, true, (61519/500000)⟩, ⟨234, true, (340019/1000000)⟩, ⟨34, true, (28809/40000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 18, 19, 20, 22, 23, 28, 33, 35, 42, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [1, 38, 20, 10, 15, 7, 21], ⟨27, true, (148093/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 39, 21, 11, 24, 7, 14], ⟨37, true, (248529/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 40, 22, 12, 24, 5, 59], ⟨237, true, (38539/250000)⟩⟩, ⟨.polynomial 42, [15, 29], ⟨239, true, (223319/1000000)⟩⟩, ⟨.polynomial 24, [63, 20], ⟨34, true, (36013/50000)⟩⟩, ⟨.polynomial 43, [12, 68, 24], ⟨24, true, (33301/100000)⟩⟩, ⟨.polynomial 44, [12, 11, 14], ⟨35, true, (60551/125000)⟩⟩, ⟨.polynomial 25, [13, 68, 52], ⟨13, true, (189193/500000)⟩⟩]
def state33 : List Endpoint := [⟨13, true, (189193/500000)⟩, ⟨35, true, (60551/125000)⟩, ⟨24, true, (33301/100000)⟩, ⟨34, true, (36013/50000)⟩, ⟨239, true, (223319/1000000)⟩, ⟨237, true, (38539/250000)⟩, ⟨37, true, (248529/1000000)⟩, ⟨27, true, (148093/1000000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 26, [14, 66, 26], ⟨39, true, (449643/1000000)⟩⟩, ⟨.polynomial 27, [72, 68, 19], ⟨47, true, (79027/250000)⟩⟩, ⟨.polynomial 28, [15, 69, 19], ⟨57, true, (161201/500000)⟩⟩, ⟨.polynomial 29, [8, 65, 60], ⟨234, true, (85039/250000)⟩⟩, ⟨.polynomial 47, [15, 63, 57], ⟨123, true, (340179/1000000)⟩⟩, ⟨.polynomial 30, [64, 63, 24], ⟨129, true, (154573/500000)⟩⟩, ⟨.polynomial 2, [79, 76, 8, 27, 48], ⟨28, true, (123089/1000000)⟩⟩, ⟨.polynomial 45, [9, 74, 14, 78, 29], ⟨26, true, (1493/15625)⟩⟩]
def state34 : List Endpoint := [⟨26, true, (1493/15625)⟩, ⟨28, true, (123089/1000000)⟩, ⟨129, true, (154573/500000)⟩, ⟨123, true, (340179/1000000)⟩, ⟨234, true, (85039/250000)⟩, ⟨57, true, (161201/500000)⟩, ⟨47, true, (79027/250000)⟩, ⟨39, true, (449643/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 3, [11, 75, 14, 79, 30], ⟨36, true, (48103/250000)⟩⟩, ⟨.polynomial 38, [81, 76, 80, 6, 31], ⟨56, true, (9637/100000)⟩⟩, ⟨.polynomial 39, [11, 63, 1, 64, 50], ⟨356, true, (97891/500000)⟩⟩, ⟨.polynomial 5, [9, 67, 81, 68, 53], ⟨478, true, (11221/100000)⟩⟩, ⟨.polynomial 32, [10, 67, 37, 69, 54], ⟨479, true, (99467/1000000)⟩⟩, ⟨.polynomial 33, [13, 61, 81, 67, 45], ⟨15, true, (27489/250000)⟩⟩, ⟨.polynomial 6, [77, 62, 8, 65, 49], ⟨149, true, (48733/500000)⟩⟩, ⟨.polynomial 34, [79, 21, 65, 88, 77, 16, 57], ⟨257, true, (111839/1000000)⟩⟩]
def state35 : List Endpoint := [⟨257, true, (111839/1000000)⟩, ⟨149, true, (48733/500000)⟩, ⟨15, true, (27489/250000)⟩, ⟨479, true, (99467/1000000)⟩, ⟨478, true, (11221/100000)⟩, ⟨356, true, (97891/500000)⟩, ⟨56, true, (9637/100000)⟩, ⟨36, true, (48103/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 9, [24, 89, 74, 19, 77, 7, 55], ⟨246, true, (144557/1000000)⟩⟩, ⟨.polynomial 46, [28, 42, 75, 20, 21, 88, 62], ⟨369, true, (164401/1000000)⟩⟩, ⟨.polynomial 35, [85, 74, 64, 21, 30, 75, 28], ⟨78, true, (172593/1000000)⟩⟩, ⟨.polynomial 36, [22, 67, 74, 5, 18, 70, 52], ⟨49, true, (4167/25000)⟩⟩, ⟨.polynomial 14, [23, 66, 76, 87, 41, 38, 57], ⟨367, true, (120423/1000000)⟩⟩, ⟨.polynomial 17, [13, 92, 4], ⟨24, true, (333109/1000000)⟩⟩, ⟨.polynomial 40, [13, 12, 11], ⟨35, true, (121141/250000)⟩⟩, ⟨.polynomial 19, [60, 4, 11], ⟨47, false, (234093/500000)⟩⟩]
def state36 : List Endpoint := [⟨47, false, (234093/500000)⟩, ⟨35, true, (121141/250000)⟩, ⟨24, true, (333109/1000000)⟩, ⟨367, true, (120423/1000000)⟩, ⟨49, true, (4167/25000)⟩, ⟨78, true, (172593/1000000)⟩, ⟨369, true, (164401/1000000)⟩, ⟨246, true, (144557/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 20, [14, 91, 41], ⟨57, true, (322437/1000000)⟩⟩, ⟨.polynomial 22, [43, 13, 71], ⟨468, true, (167659/500000)⟩⟩, ⟨.polynomial 37, [29, 63], ⟨38, true, (28909/250000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [71, 87, 17, 19, 95, 21, 75], ⟨169, true, (30797/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [71, 86, 94, 20, 26, 90, 15], ⟨467, true, (65061/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [72, 87, 95, 21, 4, 13, 76], ⟨567, true, (26623/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,5, false⟩, [70, 83, 99, 21, 7, 84], ⟨356, true, (48951/250000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [7, 2, 98, 102, 9, 38], ⟨26, true, (19117/200000)⟩⟩]
def state37 : List Endpoint := [⟨26, true, (19117/200000)⟩, ⟨356, true, (48951/250000)⟩, ⟨567, true, (26623/200000)⟩, ⟨467, true, (65061/500000)⟩, ⟨169, true, (30797/250000)⟩, ⟨38, true, (28909/250000)⟩, ⟨468, true, (167659/500000)⟩, ⟨57, true, (322437/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨26, true, (19117/200000)⟩, ⟨356, true, (48951/250000)⟩, ⟨567, true, (26623/200000)⟩, ⟨467, true, (65061/500000)⟩, ⟨169, true, (30797/250000)⟩, ⟨38, true, (28909/250000)⟩, ⟨468, true, (167659/500000)⟩, ⟨57, true, (322437/1000000)⟩, ⟨47, false, (234093/500000)⟩, ⟨24, true, (333109/1000000)⟩, ⟨367, true, (120423/1000000)⟩, ⟨49, true, (4167/25000)⟩, ⟨78, true, (172593/1000000)⟩, ⟨369, true, (164401/1000000)⟩, ⟨246, true, (144557/1000000)⟩, ⟨149, true, (48733/500000)⟩, ⟨478, true, (11221/100000)⟩, ⟨28, true, (123089/1000000)⟩, ⟨123, true, (340179/1000000)⟩, ⟨234, true, (85039/250000)⟩, ⟨34, true, (36013/50000)⟩, ⟨237, true, (38539/250000)⟩, ⟨37, true, (248529/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨129, false, (31657/55000)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 20, 25, 27, 28, 35, 37, 38, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [8, 3, 57, 61, 20, 22], ⟨36, true, (192439/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,5, true⟩, [9, 4, 58, 62, 63, 8], ⟨56, true, (9639/100000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [10, 5, 59, 63, 62, 14], ⟨68, true, (172139/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [11, 6, 60, 64, 66, 22, 24], ⟨236, true, (77121/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [32, 10, 1, 65, 36, 50], ⟨346, false, (53091/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [33, 11, 2, 66, 33], ⟨468, false, (9757/20000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [33, 49, 55, 2, 57, 51, 21], ⟨469, true, (26217/200000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [1, 43, 23, 10, 16, 7, 24], ⟨27, true, (741/5000)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (741/5000)⟩, ⟨469, true, (26217/200000)⟩, ⟨468, false, (9757/20000)⟩, ⟨346, false, (53091/100000)⟩, ⟨236, true, (77121/500000)⟩, ⟨68, true, (172139/1000000)⟩, ⟨56, true, (9639/100000)⟩, ⟨36, true, (192439/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 44, 24, 11, 28, 7, 13], ⟨37, true, (124281/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 45, 25, 12, 28, 5, 64], ⟨237, true, (77101/500000)⟩⟩, ⟨.polynomial 42, [28, 35], ⟨239, true, (3491/15625)⟩⟩, ⟨.polynomial 24, [68, 21], ⟨34, true, (720273/1000000)⟩⟩, ⟨.polynomial 43, [12, 73, 26], ⟨24, true, (166571/500000)⟩⟩, ⟨.polynomial 44, [12, 11, 14], ⟨35, true, (484633/1000000)⟩⟩, ⟨.polynomial 25, [13, 73, 57], ⟨13, true, (378439/1000000)⟩⟩, ⟨.polynomial 26, [14, 71, 28], ⟨39, true, (5623/12500)⟩⟩]
def state39 : List Endpoint := [⟨39, true, (5623/12500)⟩, ⟨13, true, (378439/1000000)⟩, ⟨35, true, (484633/1000000)⟩, ⟨24, true, (166571/500000)⟩, ⟨34, true, (720273/1000000)⟩, ⟨239, true, (3491/15625)⟩, ⟨237, true, (77101/500000)⟩, ⟨37, true, (124281/500000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 27, [77, 73, 19], ⟨47, true, (158061/500000)⟩⟩, ⟨.polynomial 28, [15, 74, 19], ⟨57, true, (64501/200000)⟩⟩, ⟨.polynomial 29, [8, 70, 65], ⟨234, true, (170101/500000)⟩⟩, ⟨.polynomial 30, [68, 67, 23], ⟨129, true, (77297/250000)⟩⟩, ⟨.polynomial 2, [83, 80, 7, 25, 52], ⟨28, true, (123109/1000000)⟩⟩, ⟨.polynomial 45, [8, 78, 13, 82, 29], ⟨26, true, (95613/1000000)⟩⟩, ⟨.polynomial 3, [10, 79, 13, 83, 30], ⟨36, true, (3007/15625)⟩⟩, ⟨.polynomial 38, [85, 80, 84, 5, 31], ⟨56, true, (24101/250000)⟩⟩]
def state40 : List Endpoint := [⟨56, true, (24101/250000)⟩, ⟨36, true, (3007/15625)⟩, ⟨26, true, (95613/1000000)⟩, ⟨28, true, (123109/1000000)⟩, ⟨129, true, (77297/250000)⟩, ⟨234, true, (170101/500000)⟩, ⟨57, true, (64501/200000)⟩, ⟨47, true, (158061/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 5, [7, 70, 84, 71, 56], ⟨478, true, (112211/1000000)⟩⟩, ⟨.polynomial 32, [8, 70, 36, 72, 57], ⟨479, true, (99481/1000000)⟩⟩, ⟨.polynomial 33, [11, 64, 84, 70, 49], ⟨15, true, (109963/1000000)⟩⟩, ⟨.polynomial 6, [80, 65, 7, 68, 53], ⟨149, true, (1523/15625)⟩⟩, ⟨.polynomial 34, [82, 19, 68, 91, 80, 14, 60], ⟨257, true, (111871/1000000)⟩⟩, ⟨.polynomial 9, [22, 92, 77, 17, 80, 6, 59], ⟨246, true, (144569/1000000)⟩⟩, ⟨.polynomial 46, [26, 41, 78, 18, 19, 91, 65], ⟨369, true, (164453/1000000)⟩⟩, ⟨.polynomial 35, [88, 77, 67, 19, 28, 78, 26], ⟨78, true, (34523/200000)⟩⟩]
def state41 : List Endpoint := [⟨78, true, (34523/200000)⟩, ⟨369, true, (164453/1000000)⟩, ⟨246, true, (144569/1000000)⟩, ⟨257, true, (111871/1000000)⟩, ⟨149, true, (1523/15625)⟩, ⟨15, true, (109963/1000000)⟩, ⟨479, true, (99481/1000000)⟩, ⟨478, true, (112211/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨78, true, (34523/200000)⟩, ⟨369, true, (164453/1000000)⟩, ⟨246, true, (144569/1000000)⟩, ⟨257, true, (111871/1000000)⟩, ⟨149, true, (1523/15625)⟩, ⟨15, true, (109963/1000000)⟩, ⟨479, true, (99481/1000000)⟩, ⟨478, true, (112211/1000000)⟩, ⟨56, true, (24101/250000)⟩, ⟨26, true, (95613/1000000)⟩, ⟨28, true, (123109/1000000)⟩, ⟨129, true, (77297/250000)⟩, ⟨234, true, (170101/500000)⟩, ⟨47, true, (158061/500000)⟩, ⟨39, true, (5623/12500)⟩, ⟨34, true, (720273/1000000)⟩, ⟨237, true, (77101/500000)⟩, ⟨37, true, (124281/500000)⟩, ⟨27, true, (741/5000)⟩, ⟨567, true, (26623/200000)⟩, ⟨467, true, (65061/500000)⟩, ⟨38, true, (28909/250000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨123, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 20, 22, 23, 24, 34, 35, 37, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 36, [15, 35, 42, 5, 14, 38, 23], ⟨49, true, (166711/1000000)⟩⟩, ⟨.polynomial 14, [16, 34, 44, 54, 22, 21, 27], ⟨367, true, (30107/250000)⟩⟩, ⟨.polynomial 17, [11, 59, 4], ⟨24, true, (166591/500000)⟩⟩, ⟨.polynomial 19, [29, 3, 10], ⟨47, false, (468163/1000000)⟩⟩, ⟨.polynomial 20, [12, 57, 23], ⟨57, true, (322519/1000000)⟩⟩, ⟨.polynomial 22, [25, 12, 38], ⟨468, true, (335333/1000000)⟩⟩, ⟨.polynomial 37, [21, 32], ⟨38, true, (57819/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [39, 54, 15, 16, 61, 18, 42], ⟨169, true, (30801/250000)⟩⟩]
def state42 : List Endpoint := [⟨169, true, (30801/250000)⟩, ⟨38, true, (57819/500000)⟩, ⟨468, true, (335333/1000000)⟩, ⟨57, true, (322519/1000000)⟩, ⟨47, false, (468163/1000000)⟩, ⟨24, true, (166591/500000)⟩, ⟨367, true, (30107/250000)⟩, ⟨49, true, (166711/1000000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [39, 53, 60, 17, 21, 57, 14], ⟨467, true, (130127/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 5,7, true⟩, [40, 54, 61, 18, 4, 12, 43], ⟨567, true, (133133/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [6, 1, 63, 67, 7, 28], ⟨26, true, (153/1600)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [7, 2, 64, 68, 26, 28], ⟨36, true, (192457/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,5, true⟩, [8, 3, 65, 69, 70, 7], ⟨56, true, (96411/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [9, 4, 66, 70, 69, 13], ⟨68, true, (172151/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [10, 5, 67, 71, 73, 26, 30], ⟨236, true, (19283/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [41, 9, 1, 72, 45, 58], ⟨346, false, (530897/1000000)⟩⟩]
def state43 : List Endpoint := [⟨346, false, (530897/1000000)⟩, ⟨236, true, (19283/125000)⟩, ⟨68, true, (172151/1000000)⟩, ⟨56, true, (96411/1000000)⟩, ⟨36, true, (192457/1000000)⟩, ⟨26, true, (153/1600)⟩, ⟨567, true, (133133/1000000)⟩, ⟨467, true, (130127/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [42, 10, 2, 73, 42], ⟨468, false, (243919/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [42, 57, 63, 2, 65, 59, 21], ⟨469, true, (13109/100000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [1, 51, 25, 9, 15, 7, 28], ⟨27, true, (148243/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 52, 26, 10, 34, 7, 12], ⟨37, true, (248573/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 53, 27, 11, 32, 5, 71], ⟨237, true, (154217/1000000)⟩⟩, ⟨.polynomial 24, [74, 19], ⟨34, true, (360139/500000)⟩⟩, ⟨.polynomial 43, [11, 79, 24], ⟨24, true, (166597/500000)⟩⟩, ⟨.polynomial 25, [11, 78, 63], ⟨13, true, (378457/1000000)⟩⟩]
def state44 : List Endpoint := [⟨13, true, (378457/1000000)⟩, ⟨24, true, (166597/500000)⟩, ⟨34, true, (360139/500000)⟩, ⟨237, true, (154217/1000000)⟩, ⟨37, true, (248573/1000000)⟩, ⟨27, true, (148243/1000000)⟩, ⟨469, true, (13109/100000)⟩, ⟨468, false, (243919/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 26, [12, 76, 25], ⟨39, true, (44991/100000)⟩⟩, ⟨.polynomial 27, [82, 78, 16], ⟨47, true, (316127/1000000)⟩⟩, ⟨.polynomial 28, [13, 79, 16], ⟨57, true, (20159/62500)⟩⟩, ⟨.polynomial 29, [6, 76, 71], ⟨234, true, (340217/1000000)⟩⟩, ⟨.polynomial 30, [74, 73, 20], ⟨129, true, (77301/250000)⟩⟩, ⟨.polynomial 2, [88, 85, 6, 22, 59], ⟨28, true, (123117/1000000)⟩⟩, ⟨.polynomial 45, [7, 83, 11, 87, 26], ⟨26, true, (23909/250000)⟩⟩, ⟨.polynomial 3, [9, 84, 11, 88, 27], ⟨36, true, (192461/1000000)⟩⟩]
def state45 : List Endpoint := [⟨36, true, (192461/1000000)⟩, ⟨26, true, (23909/250000)⟩, ⟨28, true, (123117/1000000)⟩, ⟨129, true, (77301/250000)⟩, ⟨234, true, (340217/1000000)⟩, ⟨57, true, (20159/62500)⟩, ⟨47, true, (316127/1000000)⟩, ⟨39, true, (44991/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨36, true, (192461/1000000)⟩, ⟨26, true, (23909/250000)⟩, ⟨28, true, (123117/1000000)⟩, ⟨129, true, (77301/250000)⟩, ⟨234, true, (340217/1000000)⟩, ⟨57, true, (20159/62500)⟩, ⟨47, true, (316127/1000000)⟩, ⟨39, true, (44991/100000)⟩, ⟨13, true, (378457/1000000)⟩, ⟨34, true, (360139/500000)⟩, ⟨237, true, (154217/1000000)⟩, ⟨37, true, (248573/1000000)⟩, ⟨27, true, (148243/1000000)⟩, ⟨469, true, (13109/100000)⟩, ⟨346, false, (530897/1000000)⟩, ⟨68, true, (172151/1000000)⟩, ⟨467, true, (130127/1000000)⟩, ⟨38, true, (57819/500000)⟩, ⟨47, false, (468163/1000000)⟩, ⟨49, true, (166711/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (690175889/3150050000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 18, 23, 25, 28, 31, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 38, [54, 49, 53, 5, 18], ⟨56, true, (3013/31250)⟩⟩, ⟨.polynomial 5, [7, 40, 53, 41, 28], ⟨478, true, (28053/250000)⟩⟩, ⟨.polynomial 32, [8, 40, 21, 42, 29], ⟨479, true, (49743/500000)⟩⟩, ⟨.polynomial 33, [11, 34, 53, 40, 23], ⟨15, true, (21993/200000)⟩⟩, ⟨.polynomial 9, [17, 59, 45, 13, 48, 4, 29], ⟨246, true, (72287/500000)⟩⟩, ⟨.polynomial 35, [54, 44, 35, 14, 20, 45, 19], ⟨78, true, (86311/500000)⟩⟩, ⟨.polynomial 36, [15, 37, 44, 2, 13, 40, 27], ⟨49, true, (83361/500000)⟩⟩, ⟨.polynomial 14, [16, 37, 46, 56, 24, 23, 30], ⟨367, true, (12043/100000)⟩⟩]
def state46 : List Endpoint := [⟨367, true, (12043/100000)⟩, ⟨49, true, (83361/500000)⟩, ⟨78, true, (86311/500000)⟩, ⟨246, true, (72287/500000)⟩, ⟨15, true, (21993/200000)⟩, ⟨479, true, (49743/500000)⟩, ⟨478, true, (28053/250000)⟩, ⟨56, true, (3013/31250)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 17, [9, 61, 3], ⟨24, true, (33321/100000)⟩⟩, ⟨.polynomial 19, [32, 3, 7], ⟨47, false, (93631/200000)⟩⟩, ⟨.polynomial 22, [26, 8, 40], ⟨468, true, (335339/1000000)⟩⟩, ⟨.polynomial 37, [20, 34], ⟨38, true, (115639/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 1,9, true⟩, [41, 55, 11, 13, 62, 15, 43], ⟨169, true, (12321/100000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [41, 54, 61, 14, 19, 58, 10], ⟨467, true, (130129/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,2, false⟩, [4, 0, 63, 67, 5, 26], ⟨26, true, (95641/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [5, 1, 64, 68, 24, 26], ⟨36, true, (12029/62500)⟩⟩]
def state47 : List Endpoint := [⟨36, true, (12029/62500)⟩, ⟨26, true, (95641/1000000)⟩, ⟨467, true, (130129/1000000)⟩, ⟨169, true, (12321/100000)⟩, ⟨38, true, (115639/1000000)⟩, ⟨468, true, (335339/1000000)⟩, ⟨47, false, (93631/200000)⟩, ⟨24, true, (33321/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [6, 2, 65, 69, 68, 10], ⟨68, true, (43039/250000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [7, 3, 66, 70, 72, 21, 27], ⟨236, true, (154271/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [41, 7, 1, 71, 45, 57], ⟨346, false, (530891/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [42, 8, 2, 72, 42], ⟨468, false, (487833/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,2, false⟩, [0, 50, 18, 6, 11, 5, 22], ⟨27, true, (7413/50000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [1, 51, 19, 7, 30, 5, 9], ⟨37, true, (124289/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 52, 20, 8, 26, 4, 69], ⟨237, true, (77111/500000)⟩⟩, ⟨.polynomial 24, [72, 15], ⟨34, true, (18007/25000)⟩⟩]
def state48 : List Endpoint := [⟨34, true, (18007/25000)⟩, ⟨237, true, (77111/500000)⟩, ⟨37, true, (124289/500000)⟩, ⟨27, true, (7413/50000)⟩, ⟨468, false, (487833/1000000)⟩, ⟨346, false, (530891/1000000)⟩, ⟨236, true, (154271/1000000)⟩, ⟨68, true, (43039/250000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨34, true, (18007/25000)⟩, ⟨237, true, (77111/500000)⟩, ⟨37, true, (124289/500000)⟩, ⟨27, true, (7413/50000)⟩, ⟨346, false, (530891/1000000)⟩, ⟨68, true, (43039/250000)⟩, ⟨36, true, (12029/62500)⟩, ⟨26, true, (95641/1000000)⟩, ⟨467, true, (130129/1000000)⟩, ⟨169, true, (12321/100000)⟩, ⟨47, false, (93631/200000)⟩, ⟨49, true, (83361/500000)⟩, ⟨246, true, (72287/500000)⟩, ⟨478, true, (28053/250000)⟩, ⟨139, false, (69/100)⟩, ⟨125, false, (2908323117/3465055000)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨29, false, (31657/55000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨349, true, (81401818937/379637500000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (283799081883/605000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 14, 17, 19, 22, 44, 46, 47, 48, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 43, [7, 42, 12], ⟨24, true, (66643/200000)⟩⟩, ⟨.polynomial 25, [7, 41, 28], ⟨13, true, (11827/31250)⟩⟩, ⟨.polynomial 27, [44, 40, 10], ⟨47, true, (316129/1000000)⟩⟩, ⟨.polynomial 29, [4, 37, 34], ⟨234, true, (170111/500000)⟩⟩, ⟨.polynomial 30, [37, 36, 13], ⟨129, true, (30921/100000)⟩⟩, ⟨.polynomial 48, [13, 18, 26], ⟨468, true, (335341/1000000)⟩⟩, ⟨.polynomial 45, [5, 44, 9, 48, 16], ⟨26, true, (47823/500000)⟩⟩, ⟨.polynomial 3, [7, 45, 9, 49, 17], ⟨36, true, (38493/200000)⟩⟩]
def state49 : List Endpoint := [⟨36, true, (38493/200000)⟩, ⟨26, true, (47823/500000)⟩, ⟨468, true, (335341/1000000)⟩, ⟨129, true, (30921/100000)⟩, ⟨234, true, (170111/500000)⟩, ⟨47, true, (316129/1000000)⟩, ⟨13, true, (11827/31250)⟩, ⟨24, true, (66643/200000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 32, [5, 37, 19, 39, 27], ⟨479, true, (3109/31250)⟩⟩, ⟨.polynomial 33, [7, 31, 48, 37, 23], ⟨15, true, (54983/500000)⟩⟩, ⟨.polynomial 6, [45, 32, 5, 35, 25], ⟨149, true, (24369/250000)⟩⟩, ⟨.polynomial 35, [49, 41, 32, 11, 16, 42, 15], ⟨78, true, (1381/8000)⟩⟩, ⟨.polynomial 49, [40, 9, 2, 43, 10, 36, 30], ⟨147, true, (209589/1000000)⟩⟩, ⟨.polynomial 50, [6, 50, 45], ⟨29, true, (140823/500000)⟩⟩, ⟨.polynomial 51, [6, 54, 41], ⟨13, true, (75693/200000)⟩⟩, ⟨.polynomial 19, [31, 3, 28], ⟨47, false, (58519/125000)⟩⟩]
def state50 : List Endpoint := [⟨47, false, (58519/125000)⟩, ⟨13, true, (75693/200000)⟩, ⟨29, true, (140823/500000)⟩, ⟨147, true, (209589/1000000)⟩, ⟨78, true, (1381/8000)⟩, ⟨149, true, (24369/250000)⟩, ⟨15, true, (54983/500000)⟩, ⟨479, true, (3109/31250)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 19, [13, 32, 4], ⟨478, false, (52847/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 4,7, true⟩, [37, 49, 54, 10, 14, 51, 8], ⟨467, true, (13013/100000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [2, 0, 56, 60, 59, 6], ⟨68, true, (86079/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [3, 1, 57, 61, 63, 15, 20], ⟨236, true, (154273/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [36, 14, 1, 62, 39, 50], ⟨346, false, (530889/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [37, 15, 2, 63, 37], ⟨468, false, (487831/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,4, true⟩, [38, 35, 10, 19, 41, 52], ⟨347, false, (127367/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [1, 44, 36, 5, 19, 3, 59], ⟨237, true, (9639/62500)⟩⟩]
def state51 : List Endpoint := [⟨237, true, (9639/62500)⟩, ⟨347, false, (127367/500000)⟩, ⟨468, false, (487831/1000000)⟩, ⟨346, false, (530889/1000000)⟩, ⟨236, true, (154273/1000000)⟩, ⟨68, true, (86079/500000)⟩, ⟨467, true, (13013/100000)⟩, ⟨478, false, (52847/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-18007/25000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-75693/200000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-30921/100000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-24369/250000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-86079/500000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-9639/62500),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-28053/250000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((52847/200000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-209589/1000000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-1381/8000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-316129/1000000),[])]
def factor19 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation27
def rel : Relation := Relation.quad (0,2,9,1) [6] false
end CoordinateRelation27
def factor27 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[5, 12]), ((-449/1000),[])]
namespace CoordinateRelation28
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation28
def factor28 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation29
def terms : SignedPoly := earSupportTerms (0,4,5,9,1) true (102677689/100000000)
end CoordinateRelation29
def factor29 : Polynomial := [((189/251),[5, 12]), ((6872099939/25100000000),[0, 12]), ((-102677689/100000000),[5]), ((102677689/100000000),[13]), ((-102677689/100000000),[3, 12])]
def factor30 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor31 : Polynomial := [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12]), ((-140823/500000),[])]
def factor32 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor33 : Polynomial := [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10]), ((487831/1000000),[])]
def factor34 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor35 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((127367/500000),[])]
def factor36 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((530889/1000000),[])]
def factor37 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (18007/25000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((18007/25000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (75693/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((75693/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨129, true, (30921/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((30921/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (24369/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((24369/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (86079/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((86079/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (9639/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((9639/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (28053/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((28053/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, false, (52847/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((52847/200000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (209589/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((209589/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (1381/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((1381/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (316129/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((316129/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,9,1) [6] false (by decide +kernel)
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
  · have hr := signed_clause hs CoordinateRelation28.terms (by simpa [CoordinateRelation28.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 0 4 5 9 1 true (807/2000) (3049/10000) (3049/10000) (102677689/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (0,4,5) true (807/2000) (10257793639/63001000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (10257793639/63001000000)⟩) (by decide +kernel)))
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
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨29, true, (140823/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,9) true hs (by decide) (by decide +kernel)
    change (((140823/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,9)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨468, false, (487831/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,6,8)) ≤ (((487831/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, false, (127367/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((127367/500000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, false, (530889/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((530889/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((8193/62500),(413049/1000000)), ((54303/250000),(264713/1000000)), ((412103/500000),(217027/250000)), ((163501/200000),(423607/500000)), ((826837/1000000),(871707/1000000)), ((163501/200000),(416137/500000)), ((120287/500000),(100953/250000)), ((305853/1000000),(495371/1000000)), ((115257/200000),(196583/250000)), ((310629/1000000),(496019/1000000)), ((963461/1000000),1), ((71047/500000),(76607/500000)), ((158617/500000),(45263/125000)), ((495303/500000),1)]

def box0 : Box := [((31/251),(4447/10000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((5553/10000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((215847/250000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(743121/1000000)⟩, ⟨1,0,false,(4447/10000)⟩, ⟨1,5,true,(5553/10000)⟩, ⟨2,3,true,(163501/200000)⟩, ⟨2,10,true,(215847/250000)⟩, ⟨2,11,false,(36499/200000)⟩, ⟨3,1,false,(91723/250000)⟩, ⟨3,2,true,(158277/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(4447/10000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((94429/200000),(220/251)), ((5553/10000),(424203/500000)), ((128293/1000000),(135801/250000)), ((43301/200000),(15453/25000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((215847/250000),1), ((31/251),(36499/200000)), ((32877/125000),(31657/55000)), ((24839/31250),1)]
def cutGroup1 : List Cut := [⟨4,12,true,(32877/125000)⟩, ⟨5,13,true,(36087/50000)⟩, ⟨6,4,true,(94429/200000)⟩, ⟨6,5,false,(424203/500000)⟩, ⟨6,13,true,(24839/31250)⟩, ⟨7,6,true,(128293/1000000)⟩, ⟨8,6,false,(135801/250000)⟩, ⟨8,7,false,(15453/25000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(4447/10000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((94429/200000),(220/251)), ((5553/10000),(424203/500000)), ((73513/500000),(135801/250000)), ((295663/1000000),(586253/1000000)), ((226039/500000),(425489/500000)), ((29613/100000),(2071/3125)), ((215847/250000),1), ((31/251),(36499/200000)), ((32877/125000),(31657/55000)), ((24839/31250),1)]
def cutGroup2 : List Cut := [⟨9,7,true,(295663/1000000)⟩, ⟨10,9,true,(12801/62500)⟩, ⟨11,8,false,(425489/500000)⟩, ⟨12,8,true,(226039/500000)⟩, ⟨13,9,false,(2071/3125)⟩, ⟨14,9,true,(29613/100000)⟩, ⟨15,7,false,(586253/1000000)⟩, ⟨16,6,true,(73513/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(4447/10000)), ((31/251),(91723/250000)), ((158277/250000),(871707/1000000)), ((163501/200000),(423607/500000)), ((94429/200000),(871707/1000000)), ((163501/200000),(424203/500000)), ((73513/500000),(100953/250000)), ((295663/1000000),(586253/1000000)), ((26287/50000),(425489/500000)), ((29613/100000),(496019/1000000)), ((215847/250000),1), ((31/251),(36499/200000)), ((32877/125000),(31657/55000)), ((24839/31250),1)]
def cutGroup3 : List Cut := [⟨17,6,false,(100953/250000)⟩, ⟨18,9,false,(496019/1000000)⟩, ⟨19,8,true,(26287/50000)⟩, ⟨20,3,false,(424203/500000)⟩, ⟨20,5,true,(163501/200000)⟩, ⟨21,2,false,(871707/1000000)⟩, ⟨22,4,false,(871707/1000000)⟩, ⟨23,3,false,(423607/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(4447/10000)), ((8113/50000),(91723/250000)), ((163501/200000),(871707/1000000)), ((163501/200000),(423607/500000)), ((163501/200000),(871707/1000000)), ((163501/200000),(423607/500000)), ((73513/500000),(100953/250000)), ((295663/1000000),(586253/1000000)), ((26287/50000),(425489/500000)), ((29613/100000),(496019/1000000)), ((215847/250000),1), ((31/251),(36499/200000)), ((32877/125000),(45263/125000)), ((16873/20000),1)]
def cutGroup4 : List Cut := [⟨23,4,true,(772619/1000000)⟩, ⟨23,12,false,(45263/125000)⟩, ⟨24,5,false,(423607/500000)⟩, ⟨25,1,true,(16063/125000)⟩, ⟨26,4,true,(163501/200000)⟩, ⟨27,1,true,(8113/50000)⟩, ⟨28,2,true,(163501/200000)⟩, ⟨29,13,true,(16873/20000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((8193/62500),(413049/1000000)), ((54303/250000),(264713/1000000)), ((412103/500000),(871707/1000000)), ((163501/200000),(423607/500000)), ((163501/200000),(871707/1000000)), ((163501/200000),(423607/500000)), ((73513/500000),(100953/250000)), ((295663/1000000),(586253/1000000)), ((26287/50000),(425489/500000)), ((29613/100000),(496019/1000000)), ((465787/500000),1), ((71047/500000),(76607/500000)), ((32877/125000),(45263/125000)), ((16873/20000),1)]
def cutGroup5 : List Cut := [⟨30,0,true,(8193/62500)⟩, ⟨31,1,true,(54303/250000)⟩, ⟨1,0,false,(413049/1000000)⟩, ⟨2,10,true,(465787/500000)⟩, ⟨2,11,false,(76607/500000)⟩, ⟨3,1,false,(264713/1000000)⟩, ⟨3,2,true,(412103/500000)⟩, ⟨3,11,true,(71047/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((8193/62500),(413049/1000000)), ((54303/250000),(264713/1000000)), ((412103/500000),(217027/250000)), ((163501/200000),(423607/500000)), ((826837/1000000),(871707/1000000)), ((163501/200000),(416137/500000)), ((73513/500000),(100953/250000)), ((295663/1000000),(586253/1000000)), ((26287/50000),(425489/500000)), ((29613/100000),(496019/1000000)), ((963461/1000000),1), ((71047/500000),(76607/500000)), ((158617/500000),(45263/125000)), ((495303/500000),1)]
def cutGroup6 : List Cut := [⟨4,12,true,(158617/500000)⟩, ⟨4,13,true,(171279/200000)⟩, ⟨32,2,false,(217027/250000)⟩, ⟨32,10,true,(963461/1000000)⟩, ⟨5,13,true,(914981/1000000)⟩, ⟨6,4,true,(826837/1000000)⟩, ⟨6,5,false,(416137/500000)⟩, ⟨6,13,true,(495303/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((8193/62500),(413049/1000000)), ((54303/250000),(264713/1000000)), ((412103/500000),(217027/250000)), ((163501/200000),(423607/500000)), ((826837/1000000),(871707/1000000)), ((163501/200000),(416137/500000)), ((120287/500000),(100953/250000)), ((305853/1000000),(497993/1000000)), ((115257/200000),(196583/250000)), ((62011/200000),(496019/1000000)), ((963461/1000000),1), ((71047/500000),(76607/500000)), ((158617/500000),(45263/125000)), ((495303/500000),1)]
def cutGroup7 : List Cut := [⟨33,6,true,(59233/250000)⟩, ⟨8,7,false,(497993/1000000)⟩, ⟨9,7,true,(305853/1000000)⟩, ⟨34,8,false,(196583/250000)⟩, ⟨12,8,true,(35847/62500)⟩, ⟨35,8,true,(115257/200000)⟩, ⟨14,9,true,(62011/200000)⟩, ⟨36,6,true,(120287/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨37,9,true,(310629/1000000)⟩, ⟨15,7,false,(495371/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state51, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor17.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor17 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBFP hBHP hBPS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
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
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  exact coordinate_false p hbox hs hstate51


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  exact Stage0.excluded p hc hbox hAFP hAEP hBFP hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmmpmm
