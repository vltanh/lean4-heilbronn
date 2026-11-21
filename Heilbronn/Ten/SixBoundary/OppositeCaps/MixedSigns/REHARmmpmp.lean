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

/-! The scalar contradiction of the HA/RE route Rmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmmpmp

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

def facts : List SFact := [Bracket.fact (2,4,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,4,7) false, Bracket.fact (2,5,7) false, Bracket.fact (9,2,7) true, Bracket.fact (5,0,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,8) false, Bracket.fact (6,9,3) false, Bracket.fact (6,4,2) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,1) false, Bracket.fact (7,0,3) true, Bracket.fact (2,7,8) false, Bracket.fact (6,0,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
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
  let tb11 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,4,2) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,1) false) :: (Bracket.fact (7,0,3) true) :: (Bracket.fact (2,7,8) false) :: (Bracket.fact (6,0,9) false) :: (Bracket.fact (2,6,8) false) :: tb3
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .central false, .hull 2, .hull 3, false, false⟩, ⟨3, .hull 6, .central true, .hull 5, false, false⟩, ⟨2, .hull 6, .central true, .hull 5, false, true⟩, ⟨7, .central true, .hull 2, .hull 3, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨1, .central false, .hull 3, .hull 4, false, false⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht3 (by rfl)
  let tb13 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,8) false) :: tb11
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 3, .hull 4, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht11 (by rfl)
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

def seeds : List Endpoint := [⟨458, false, (1298235891/2761000000)⟩, ⟨139, false, (69/100)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨134, true, (109791801/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨234, true, (279/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨38, true, (93/1000)⟩, ⟨37, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (2,4,8) false (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((41580/63001))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (109791801/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-109791801/251000000))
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
    cost_seed p.domain hs (2,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,5) true (556731883/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-556731883/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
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
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (-1,[256, 48]), (1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 2 3 0 4 7 8
def clause : Clause := [[(-1,[47, 238]), (-1,[478, 23]), (-1,[78, 234]), (1,[48, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (1,[467, 13]), (-1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [[(-1,[34, 678]), (-1,[348, 67]), (1,[48, 367]), (-1,[38, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (-1,[347, 68]), (-1,[47, 368]), (1,[37, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (2,3,4,7)
def clause : Clause := [[(1,[234]), (-1,[247]), (-1,[237]), (-1,[347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def terms : SignedPoly := earSupportTerms (8,0,1,5,4) false (1399489/1000000)
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := earSupportTerms (9,5,4,3,2) false (1399489/1000000)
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
def rel : Relation := Relation.fan (0,4,7) 6
def clause : Clause := [[(1,[47]), (-1,[46]), (-1,[467]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,4) 7
def clause : Clause := [[(1,[234]), (-1,[237]), (-1,[347]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (1,[78, 346]), (-1,[68, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.supportQuad (0,4,8,3) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C31

namespace C32
def rel : Relation := Relation.six 0 3 2 4 5 6
def clause : Clause := [[(-1,[245, 36]), (-1,[456, 23]), (-1,[256, 34]), (1,[246, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 7 3 1 6 9
def clause : Clause := [[(-1,[136, 79]), (-1,[169, 37]), (1,[369, 17]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 1 6 0 3 4 5
def clause : Clause := [[(-1,[34, 156]), (-1,[345, 16]), (-1,[45, 136]), (1,[35, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.fan (4,6,8) 7
def clause : Clause := [[(1,[468]), (-1,[467]), (-1,[678]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(1,[35, 147]), (-1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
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
    ear_support_clause hs 9 5 4 3 2 false (38/125) (351/1000) (66/125) (1399489/1000000) (by decide +kernel) (by norm_num)
      (square_floor hs (9,5,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,5,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,3) false (351/1000) (31/251) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (5,4,3) false (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsR.Stage0.terminalBox 5 4 3 true
              [(-1,[]), (-1,[2, 3]), (1,[3, 4]), (1,[2])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (4,3,2) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,3,2) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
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
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (0,4,8,3) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 54, 47], ⟨468, false, (566989/1000000)⟩⟩, ⟨.polynomial 1, [9, 47, 19], ⟨47, false, (566989/1000000)⟩⟩, ⟨.polynomial 2, [65, 54, 64, 58, 14], ⟨28, true, (108087/1000000)⟩⟩, ⟨.polynomial 3, [62, 51, 60, 57, 1], ⟨36, true, (129087/1000000)⟩⟩, ⟨.polynomial 4, [58, 50, 56, 52, 2], ⟨68, true, (129087/1000000)⟩⟩, ⟨.polynomial 5, [58, 36, 57, 37, 17], ⟨478, true, (108087/1000000)⟩⟩, ⟨.polynomial 6, [64, 23, 55, 36, 13], ⟨139, true, (100951/1000000)⟩⟩, ⟨.polynomial 7, [4, 38, 59, 50, 9], ⟨38, true, (113023/1000000)⟩⟩]
def state0 : List Endpoint := [⟨38, true, (113023/1000000)⟩, ⟨139, true, (100951/1000000)⟩, ⟨478, true, (108087/1000000)⟩, ⟨68, true, (129087/1000000)⟩, ⟨36, true, (129087/1000000)⟩, ⟨28, true, (108087/1000000)⟩, ⟨47, false, (566989/1000000)⟩, ⟨468, false, (566989/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 22, 3, 2, 7], ⟨78, true, (138441/1000000)⟩⟩, ⟨.polynomial 9, [51, 4, 31, 6, 49, 61, 15], ⟨246, true, (3399/31250)⟩⟩, ⟨.polynomial 10, [63, 53, 4, 73, 1, 54, 18], ⟨237, true, (3097/31250)⟩⟩, ⟨.polynomial 11, [65, 38, 59, 44, 64, 39, 21], ⟨467, true, (14257/125000)⟩⟩, ⟨.polynomial 12, [52, 5, 48, 42, 51, 40, 17], ⟨569, true, (14397/125000)⟩⟩, ⟨.polynomial 13, [72, 27, 44, 61, 5, 1, 21], ⟨367, true, (1429/12500)⟩⟩, ⟨.polynomial 14, [73, 28, 46, 9, 67, 40, 13], ⟨37, true, (180769/1000000)⟩⟩, ⟨.polynomial 15, [75, 69, 5], ⟨24, true, (18423/62500)⟩⟩]
def state1 : List Endpoint := [⟨24, true, (18423/62500)⟩, ⟨37, true, (180769/1000000)⟩, ⟨367, true, (1429/12500)⟩, ⟨569, true, (14397/125000)⟩, ⟨467, true, (14257/125000)⟩, ⟨237, true, (3097/31250)⟩, ⟨246, true, (3399/31250)⟩, ⟨78, true, (138441/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [12, 66, 44], ⟨13, true, (315087/1000000)⟩⟩, ⟨.polynomial 17, [71, 65, 5], ⟨47, true, (37507/125000)⟩⟩, ⟨.polynomial 18, [26, 9, 12], ⟨47, false, (506461/1000000)⟩⟩, ⟨.polynomial 19, [8, 60, 51], ⟨234, true, (17819/62500)⟩⟩, ⟨.polynomial 20, [60, 56, 7], ⟨259, true, (37647/125000)⟩⟩, ⟨.polynomial 21, [9, 15, 35], ⟨468, true, (315143/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [35, 62, 73, 82, 4, 63, 43], ⟨467, true, (120907/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 2,1, false⟩, [35, 55, 5, 8, 84, 28, 26], ⟨127, false, (345599/500000)⟩⟩]
def state2 : List Endpoint := [⟨127, false, (345599/500000)⟩, ⟨467, true, (120907/1000000)⟩, ⟨468, true, (315143/1000000)⟩, ⟨259, true, (37647/125000)⟩, ⟨234, true, (17819/62500)⟩, ⟨47, false, (506461/1000000)⟩, ⟨47, true, (37507/125000)⟩, ⟨13, true, (315087/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 4,8, true⟩, [36, 56, 6, 9, 76, 55], ⟨478, true, (55213/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [35, 53, 75, 21, 80, 59, 48], ⟨456, true, (25809/200000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [7, 3, 74, 80, 85, 11], ⟨36, true, (160631/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [8, 4, 75, 81, 79, 18], ⟨68, true, (76429/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 2,3, false⟩, [36, 6, 0, 82, 91, 8, 71], ⟨236, true, (131997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [37, 7, 1, 83, 41, 60], ⟨346, false, (552347/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [38, 8, 2, 84, 38], ⟨468, false, (507131/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [35, 56, 67, 2, 92, 14, 80], ⟨16, true, (120429/1000000)⟩⟩]
def state3 : List Endpoint := [⟨16, true, (120429/1000000)⟩, ⟨468, false, (507131/1000000)⟩, ⟨346, false, (552347/1000000)⟩, ⟨236, true, (131997/1000000)⟩, ⟨68, true, (76429/500000)⟩, ⟨36, true, (160631/1000000)⟩, ⟨456, true, (25809/200000)⟩, ⟨478, true, (55213/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨16, true, (120429/1000000)⟩, ⟨468, false, (507131/1000000)⟩, ⟨346, false, (552347/1000000)⟩, ⟨236, true, (131997/1000000)⟩, ⟨68, true, (76429/500000)⟩, ⟨36, true, (160631/1000000)⟩, ⟨456, true, (25809/200000)⟩, ⟨478, true, (55213/500000)⟩, ⟨127, false, (345599/500000)⟩, ⟨467, true, (120907/1000000)⟩, ⟨259, true, (37647/125000)⟩, ⟨234, true, (17819/62500)⟩, ⟨24, true, (18423/62500)⟩, ⟨367, true, (1429/12500)⟩, ⟨38, true, (113023/1000000)⟩, ⟨458, false, (1298235891/2761000000)⟩, ⟨139, false, (69/100)⟩, ⟨248, false, (41580/63001)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨589, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨278, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨34, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 16, 18, 24, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 55, 56, 57, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 74, 75, 77, 80, 81, 83, 84, 86, 87, 91, 92, 93, 95] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,8,4), 7, 5,9, false⟩, [17, 7, 44, 49, 10, 33, 30], ⟨579, true, (12783/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [9, 30, 47, 48, 11, 32, 0], ⟨569, true, (1964/15625)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [3, 30, 9, 11, 61, 7, 16], ⟨37, true, (229931/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [4, 31, 10, 12, 59, 7], ⟨78, true, (160553/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [5, 32, 11, 13, 15, 7, 55], ⟨237, true, (1709/12500)⟩⟩, ⟨.polynomial 22, [61, 20], ⟨58, true, (460827/1000000)⟩⟩, ⟨.polynomial 23, [16, 25], ⟨359, true, (139129/1000000)⟩⟩, ⟨.polynomial 24, [60, 20], ⟨34, true, (71417/100000)⟩⟩]
def state4 : List Endpoint := [⟨34, true, (71417/100000)⟩, ⟨359, true, (139129/1000000)⟩, ⟨58, true, (460827/1000000)⟩, ⟨237, true, (1709/12500)⟩, ⟨78, true, (160553/1000000)⟩, ⟨37, true, (229931/1000000)⟩, ⟨569, true, (1964/15625)⟩, ⟨579, true, (12783/100000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [13, 8, 46], ⟨13, true, (18703/50000)⟩⟩, ⟨.polynomial 26, [66, 62, 18], ⟨47, true, (306907/1000000)⟩⟩, ⟨.polynomial 1, [32, 6, 17], ⟨47, false, (48201/100000)⟩⟩, ⟨.polynomial 27, [6, 60, 53], ⟨234, true, (2017/6250)⟩⟩, ⟨.polynomial 28, [60, 57, 10], ⟨259, true, (19481/62500)⟩⟩, ⟨.polynomial 2, [75, 69, 25, 27, 39], ⟨28, true, (116889/1000000)⟩⟩, ⟨.polynomial 3, [6, 67, 11, 71, 3], ⟨36, true, (45539/250000)⟩⟩, ⟨.polynomial 4, [72, 11, 71, 68, 4], ⟨68, true, (164879/1000000)⟩⟩]
def state5 : List Endpoint := [⟨68, true, (164879/1000000)⟩, ⟨36, true, (45539/250000)⟩, ⟨28, true, (116889/1000000)⟩, ⟨259, true, (19481/62500)⟩, ⟨234, true, (2017/6250)⟩, ⟨47, false, (48201/100000)⟩, ⟨47, true, (306907/1000000)⟩, ⟨13, true, (18703/50000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 5, [6, 57, 72, 58, 42], ⟨478, true, (111187/1000000)⟩⟩, ⟨.polynomial 6, [8, 48, 71, 57, 33], ⟨15, true, (109373/1000000)⟩⟩, ⟨.polynomial 6, [9, 49, 72, 58, 39], ⟨139, true, (57173/500000)⟩⟩, ⟨.polynomial 7, [5, 60, 75, 70, 36], ⟨38, true, (114263/1000000)⟩⟩, ⟨.polynomial 29, [73, 61, 48, 12, 4, 62, 22], ⟨78, true, (81833/500000)⟩⟩, ⟨.polynomial 13, [13, 49, 62, 74, 1, 30, 43], ⟨367, true, (118039/1000000)⟩⟩, ⟨.polynomial 16, [7, 22, 60], ⟨13, true, (79117/200000)⟩⟩, ⟨.polynomial 18, [45, 2, 6], ⟨47, false, (59767/125000)⟩⟩]
def state6 : List Endpoint := [⟨47, false, (59767/125000)⟩, ⟨13, true, (79117/200000)⟩, ⟨367, true, (118039/1000000)⟩, ⟨78, true, (81833/500000)⟩, ⟨38, true, (114263/1000000)⟩, ⟨139, true, (57173/500000)⟩, ⟨15, true, (109373/1000000)⟩, ⟨478, true, (111187/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 30, [66, 2, 33], ⟨346, true, (165973/500000)⟩⟩, ⟨.polynomial 21, [34, 8, 53], ⟨468, true, (162547/500000)⟩⟩, ⟨.polynomial 31, [18, 48], ⟨38, true, (57329/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [54, 75, 82, 87, 17, 76, 61], ⟨467, true, (12183/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [54, 3, 85, 13, 10, 68, 63], ⟨156, true, (148889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [55, 4, 86, 14, 83, 10, 61], ⟨169, true, (95371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,1, false⟩, [56, 72, 20, 27, 54, 53], ⟨17, false, (39703/62500)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [7, 3, 84, 88, 23, 28], ⟨36, true, (11477/62500)⟩⟩]
def state7 : List Endpoint := [⟨36, true, (11477/62500)⟩, ⟨17, false, (39703/62500)⟩, ⟨169, true, (95371/1000000)⟩, ⟨156, true, (148889/1000000)⟩, ⟨467, true, (12183/100000)⟩, ⟨38, true, (57329/500000)⟩, ⟨468, true, (162547/500000)⟩, ⟨346, true, (165973/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨36, true, (11477/62500)⟩, ⟨17, false, (39703/62500)⟩, ⟨169, true, (95371/1000000)⟩, ⟨156, true, (148889/1000000)⟩, ⟨467, true, (12183/100000)⟩, ⟨38, true, (57329/500000)⟩, ⟨468, true, (162547/500000)⟩, ⟨47, false, (59767/125000)⟩, ⟨13, true, (79117/200000)⟩, ⟨367, true, (118039/1000000)⟩, ⟨78, true, (81833/500000)⟩, ⟨478, true, (111187/1000000)⟩, ⟨259, true, (19481/62500)⟩, ⟨234, true, (2017/6250)⟩, ⟨34, true, (71417/100000)⟩, ⟨359, true, (139129/1000000)⟩, ⟨58, true, (460827/1000000)⟩, ⟨237, true, (1709/12500)⟩, ⟨456, true, (25809/200000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨369, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨56, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 15, 19, 20, 24, 25, 26, 27, 38, 48, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [7, 4, 51, 55, 54, 10], ⟨68, true, (8341/50000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [8, 5, 52, 56, 60, 14, 18], ⟨236, true, (29237/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [26, 8, 1, 57, 30, 43], ⟨346, false, (67103/125000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [27, 9, 2, 58, 27], ⟨468, false, (493169/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [26, 42, 49, 2, 16, 19, 35], ⟨569, true, (32579/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [26, 42, 49, 3, 63, 13, 57], ⟨16, true, (130371/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 36, 17, 10, 20, 6, 11], ⟨37, true, (121631/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [3, 37, 18, 11, 61, 6], ⟨78, true, (84241/500000)⟩⟩]
def state8 : List Endpoint := [⟨78, true, (84241/500000)⟩, ⟨37, true, (121631/500000)⟩, ⟨16, true, (130371/1000000)⟩, ⟨569, true, (32579/250000)⟩, ⟨468, false, (493169/1000000)⟩, ⟨346, false, (67103/125000)⟩, ⟨236, true, (29237/200000)⟩, ⟨68, true, (8341/50000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [4, 38, 19, 12, 21, 6, 57], ⟨237, true, (14831/100000)⟩⟩, ⟨.polynomial 24, [60, 18], ⟨34, true, (717889/1000000)⟩⟩, ⟨.polynomial 25, [10, 4, 48], ⟨13, true, (407003/1000000)⟩⟩, ⟨.polynomial 26, [66, 62, 15], ⟨47, true, (30783/100000)⟩⟩, ⟨.polynomial 1, [36, 4, 23], ⟨47, false, (11833/25000)⟩⟩, ⟨.polynomial 27, [4, 60, 55], ⟨234, true, (33431/100000)⟩⟩, ⟨.polynomial 28, [60, 58, 9], ⟨259, true, (79079/250000)⟩⟩, ⟨.polynomial 3, [5, 66, 8, 70, 2], ⟨36, true, (188851/1000000)⟩⟩]
def state9 : List Endpoint := [⟨36, true, (188851/1000000)⟩, ⟨259, true, (79079/250000)⟩, ⟨234, true, (33431/100000)⟩, ⟨47, false, (11833/25000)⟩, ⟨47, true, (30783/100000)⟩, ⟨13, true, (407003/1000000)⟩, ⟨34, true, (717889/1000000)⟩, ⟨237, true, (14831/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [71, 8, 70, 67, 3], ⟨68, true, (21183/125000)⟩⟩, ⟨.polynomial 5, [5, 58, 71, 59, 45], ⟨478, true, (11129/100000)⟩⟩, ⟨.polynomial 6, [7, 49, 70, 58, 37], ⟨15, true, (113813/1000000)⟩⟩, ⟨.polynomial 6, [8, 50, 71, 59, 42], ⟨139, true, (29747/250000)⟩⟩, ⟨.polynomial 32, [68, 4, 38, 79, 66, 10, 47], ⟨246, true, (124481/1000000)⟩⟩, ⟨.polynomial 33, [59, 71, 23, 14, 1, 72, 22], ⟨369, true, (47393/500000)⟩⟩, ⟨.polynomial 29, [73, 63, 52, 12, 5, 64, 19], ⟨78, true, (169837/1000000)⟩⟩, ⟨.polynomial 34, [13, 26, 66, 17, 79, 61, 50], ⟨146, true, (157593/1000000)⟩⟩]
def state10 : List Endpoint := [⟨146, true, (157593/1000000)⟩, ⟨78, true, (169837/1000000)⟩, ⟨369, true, (47393/500000)⟩, ⟨246, true, (124481/1000000)⟩, ⟨139, true, (29747/250000)⟩, ⟨15, true, (113813/1000000)⟩, ⟨478, true, (11129/100000)⟩, ⟨68, true, (21183/125000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 13, [14, 54, 65, 75, 29, 28, 48], ⟨367, true, (59351/500000)⟩⟩, ⟨.polynomial 16, [9, 19, 63], ⟨13, true, (206111/500000)⟩⟩, ⟨.polynomial 18, [50, 3, 8], ⟨47, false, (235931/500000)⟩⟩, ⟨.polynomial 30, [69, 2, 31], ⟨346, true, (83383/250000)⟩⟩, ⟨.polynomial 21, [32, 10, 58], ⟨468, true, (8153/25000)⟩⟩, ⟨.polynomial 31, [19, 53], ⟨38, true, (23051/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [59, 76, 83, 87, 18, 77, 64], ⟨467, true, (24391/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [59, 3, 86, 15, 12, 71, 66], ⟨156, true, (151947/1000000)⟩⟩]
def state11 : List Endpoint := [⟨156, true, (151947/1000000)⟩, ⟨467, true, (24391/200000)⟩, ⟨38, true, (23051/200000)⟩, ⟨468, true, (8153/25000)⟩, ⟨346, true, (83383/250000)⟩, ⟨47, false, (235931/500000)⟩, ⟨13, true, (206111/500000)⟩, ⟨367, true, (59351/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [60, 4, 87, 16, 84, 12, 64], ⟨169, true, (47943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,1, false⟩, [61, 75, 21, 26, 59, 58], ⟨17, false, (317573/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [7, 3, 85, 89, 24, 27], ⟨36, true, (94717/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [8, 4, 86, 90, 89, 12], ⟨68, true, (85127/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [9, 5, 87, 91, 95, 22, 27], ⟨236, true, (151461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [61, 8, 1, 92, 93, 53], ⟨56, true, (9373/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [62, 9, 2, 93, 66, 79], ⟨346, false, (266503/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [63, 10, 3, 94, 63], ⟨468, false, (97947/200000)⟩⟩]
def state12 : List Endpoint := [⟨468, false, (97947/200000)⟩, ⟨346, false, (266503/500000)⟩, ⟨56, true, (9373/100000)⟩, ⟨236, true, (151461/1000000)⟩, ⟨68, true, (85127/500000)⟩, ⟨36, true, (94717/500000)⟩, ⟨17, false, (317573/500000)⟩, ⟨169, true, (47943/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨468, false, (97947/200000)⟩, ⟨346, false, (266503/500000)⟩, ⟨56, true, (9373/100000)⟩, ⟨236, true, (151461/1000000)⟩, ⟨68, true, (85127/500000)⟩, ⟨36, true, (94717/500000)⟩, ⟨17, false, (317573/500000)⟩, ⟨169, true, (47943/500000)⟩, ⟨156, true, (151947/1000000)⟩, ⟨467, true, (24391/200000)⟩, ⟨38, true, (23051/200000)⟩, ⟨13, true, (206111/500000)⟩, ⟨367, true, (59351/500000)⟩, ⟨146, true, (157593/1000000)⟩, ⟨369, true, (47393/500000)⟩, ⟨246, true, (124481/1000000)⟩, ⟨478, true, (11129/100000)⟩, ⟨259, true, (79079/250000)⟩, ⟨234, true, (33431/100000)⟩, ⟨34, true, (717889/1000000)⟩, ⟨58, true, (460827/1000000)⟩, ⟨456, true, (25809/200000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 18, 19, 22, 25, 26, 30, 56, 58, 59, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [24, 14, 45, 3, 58, 11, 53], ⟨16, true, (66213/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [24, 14, 47, 16, 18, 36, 34], ⟨569, true, (4161/31250)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 34, 18, 11, 21, 7, 12], ⟨37, true, (246551/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [3, 35, 19, 12, 57, 7], ⟨78, true, (170479/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [4, 36, 20, 13, 22, 7, 54], ⟨237, true, (152109/1000000)⟩⟩, ⟨.polynomial 24, [57, 17], ⟨34, true, (89819/125000)⟩⟩, ⟨.polynomial 25, [11, 5, 45], ⟨13, true, (20743/50000)⟩⟩, ⟨.polynomial 26, [62, 59, 16], ⟨47, true, (61591/200000)⟩⟩]
def state13 : List Endpoint := [⟨47, true, (61591/200000)⟩, ⟨13, true, (20743/50000)⟩, ⟨34, true, (89819/125000)⟩, ⟨237, true, (152109/1000000)⟩, ⟨78, true, (170479/1000000)⟩, ⟨37, true, (246551/1000000)⟩, ⟨569, true, (4161/31250)⟩, ⟨16, true, (66213/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 1, [34, 4, 24], ⟨47, false, (23561/50000)⟩⟩, ⟨.polynomial 27, [4, 57, 52], ⟨234, true, (338109/1000000)⟩⟩, ⟨.polynomial 28, [57, 55, 8], ⟨259, true, (19947/62500)⟩⟩, ⟨.polynomial 3, [5, 63, 8, 66, 2], ⟨36, true, (23809/125000)⟩⟩, ⟨.polynomial 4, [67, 8, 66, 64, 3], ⟨68, true, (170613/1000000)⟩⟩, ⟨.polynomial 5, [5, 55, 67, 56, 43], ⟨478, true, (13913/125000)⟩⟩, ⟨.polynomial 6, [7, 47, 67, 55, 36], ⟨15, true, (14359/125000)⟩⟩, ⟨.polynomial 6, [8, 48, 68, 56, 40], ⟨139, true, (24019/200000)⟩⟩]
def state14 : List Endpoint := [⟨139, true, (24019/200000)⟩, ⟨15, true, (14359/125000)⟩, ⟨478, true, (13913/125000)⟩, ⟨68, true, (170613/1000000)⟩, ⟨36, true, (23809/125000)⟩, ⟨259, true, (19947/62500)⟩, ⟨234, true, (338109/1000000)⟩, ⟨47, false, (23561/50000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 32, [65, 4, 37, 75, 63, 10, 45], ⟨246, true, (124849/1000000)⟩⟩, ⟨.polynomial 33, [56, 68, 24, 14, 1, 69, 23], ⟨369, true, (95657/1000000)⟩⟩, ⟨.polynomial 29, [70, 60, 50, 12, 5, 61, 19], ⟨78, true, (17137/100000)⟩⟩, ⟨.polynomial 34, [13, 27, 63, 18, 75, 58, 48], ⟨146, true, (80251/500000)⟩⟩, ⟨.polynomial 13, [14, 52, 62, 72, 30, 29, 46], ⟨367, true, (118899/1000000)⟩⟩, ⟨.polynomial 16, [9, 20, 60], ⟨13, true, (207949/500000)⟩⟩, ⟨.polynomial 18, [48, 3, 8], ⟨47, false, (94063/200000)⟩⟩, ⟨.polynomial 30, [66, 2, 32], ⟨346, true, (166927/500000)⟩⟩]
def state15 : List Endpoint := [⟨346, true, (166927/500000)⟩, ⟨47, false, (94063/200000)⟩, ⟨13, true, (207949/500000)⟩, ⟨367, true, (118899/1000000)⟩, ⟨146, true, (80251/500000)⟩, ⟨78, true, (17137/100000)⟩, ⟨369, true, (95657/1000000)⟩, ⟨246, true, (124849/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 21, [33, 10, 56], ⟨468, true, (326259/1000000)⟩⟩, ⟨.polynomial 31, [19, 51], ⟨38, true, (57681/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [57, 73, 28, 83, 18, 74, 62], ⟨467, true, (30493/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [57, 3, 82, 15, 12, 68, 64], ⟨156, true, (152667/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [58, 4, 83, 16, 81, 12, 62], ⟨169, true, (96009/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,1, false⟩, [59, 72, 21, 26, 57, 56], ⟨17, false, (158783/250000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [7, 3, 82, 85, 24, 27], ⟨36, true, (190839/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [8, 4, 83, 86, 85, 12], ⟨68, true, (85559/500000)⟩⟩]
def state16 : List Endpoint := [⟨68, true, (85559/500000)⟩, ⟨36, true, (190839/1000000)⟩, ⟨17, false, (158783/250000)⟩, ⟨169, true, (96009/1000000)⟩, ⟨156, true, (152667/1000000)⟩, ⟨467, true, (30493/250000)⟩, ⟨38, true, (57681/500000)⟩, ⟨468, true, (326259/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨68, true, (85559/500000)⟩, ⟨36, true, (190839/1000000)⟩, ⟨17, false, (158783/250000)⟩, ⟨169, true, (96009/1000000)⟩, ⟨156, true, (152667/1000000)⟩, ⟨467, true, (30493/250000)⟩, ⟨38, true, (57681/500000)⟩, ⟨468, true, (326259/1000000)⟩, ⟨47, false, (94063/200000)⟩, ⟨13, true, (207949/500000)⟩, ⟨367, true, (118899/1000000)⟩, ⟨146, true, (80251/500000)⟩, ⟨369, true, (95657/1000000)⟩, ⟨246, true, (124849/1000000)⟩, ⟨478, true, (13913/125000)⟩, ⟨259, true, (19947/62500)⟩, ⟨234, true, (338109/1000000)⟩, ⟨34, true, (89819/125000)⟩, ⟨237, true, (152109/1000000)⟩, ⟨58, true, (460827/1000000)⟩, ⟨456, true, (25809/200000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨25, false, (69/100)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 18, 21, 22, 26, 27, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [8, 5, 51, 54, 58, 16, 18], ⟨236, true, (38289/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [26, 8, 1, 55, 56, 20], ⟨56, true, (23479/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [27, 9, 2, 56, 31, 43], ⟨346, false, (106409/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [28, 10, 3, 57, 28], ⟨468, false, (488871/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [27, 16, 48, 3, 61, 13, 56], ⟨16, true, (1661/12500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [27, 16, 50, 18, 20, 39, 37], ⟨569, true, (33603/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 37, 20, 11, 23, 7, 12], ⟨37, true, (247293/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 38, 21, 12, 23, 6, 56], ⟨237, true, (38331/250000)⟩⟩]
def state17 : List Endpoint := [⟨237, true, (38331/250000)⟩, ⟨37, true, (247293/1000000)⟩, ⟨569, true, (33603/250000)⟩, ⟨16, true, (1661/12500)⟩, ⟨468, false, (488871/1000000)⟩, ⟨346, false, (106409/200000)⟩, ⟨56, true, (23479/250000)⟩, ⟨236, true, (38289/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 24, [59, 18], ⟨34, true, (718749/1000000)⟩⟩, ⟨.polynomial 25, [10, 4, 47], ⟨13, true, (416719/1000000)⟩⟩, ⟨.polynomial 26, [64, 61, 15], ⟨47, true, (76993/250000)⟩⟩, ⟨.polynomial 27, [3, 58, 53], ⟨234, true, (84831/250000)⟩⟩, ⟨.polynomial 28, [58, 56, 6], ⟨259, true, (80103/250000)⟩⟩, ⟨.polynomial 3, [4, 64, 6, 67, 21], ⟨36, true, (11939/62500)⟩⟩, ⟨.polynomial 5, [3, 55, 67, 56, 43], ⟨478, true, (55653/500000)⟩⟩, ⟨.polynomial 6, [5, 47, 67, 55, 36], ⟨15, true, (57561/500000)⟩⟩]
def state18 : List Endpoint := [⟨15, true, (57561/500000)⟩, ⟨478, true, (55653/500000)⟩, ⟨36, true, (11939/62500)⟩, ⟨259, true, (80103/250000)⟩, ⟨234, true, (84831/250000)⟩, ⟨47, true, (76993/250000)⟩, ⟨13, true, (416719/1000000)⟩, ⟨34, true, (718749/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 6, [6, 48, 68, 56, 40], ⟨139, true, (120357/1000000)⟩⟩, ⟨.polynomial 32, [65, 3, 37, 75, 63, 8, 45], ⟨246, true, (124971/1000000)⟩⟩, ⟨.polynomial 33, [56, 68, 21, 11, 1, 69, 20], ⟨369, true, (47929/500000)⟩⟩, ⟨.polynomial 29, [70, 60, 50, 10, 19, 61, 16], ⟨78, true, (85901/500000)⟩⟩, ⟨.polynomial 34, [11, 24, 63, 15, 75, 58, 48], ⟨146, true, (16119/100000)⟩⟩, ⟨.polynomial 13, [12, 52, 62, 72, 27, 26, 46], ⟨367, true, (3717/31250)⟩⟩, ⟨.polynomial 16, [8, 17, 60], ⟨13, true, (52113/125000)⟩⟩, ⟨.polynomial 18, [48, 3, 8], ⟨47, false, (469881/1000000)⟩⟩]
def state19 : List Endpoint := [⟨47, false, (469881/1000000)⟩, ⟨13, true, (52113/125000)⟩, ⟨367, true, (3717/31250)⟩, ⟨146, true, (16119/100000)⟩, ⟨78, true, (85901/500000)⟩, ⟨369, true, (47929/500000)⟩, ⟨246, true, (124971/1000000)⟩, ⟨139, true, (120357/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 30, [66, 2, 29], ⟨346, true, (83479/250000)⟩⟩, ⟨.polynomial 21, [30, 10, 56], ⟨468, true, (163139/500000)⟩⟩, ⟨.polynomial 31, [17, 51], ⟨38, true, (57697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 4,7, true⟩, [57, 73, 25, 83, 16, 74, 62], ⟨467, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [57, 3, 82, 14, 12, 68, 64], ⟨156, true, (152837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [58, 4, 83, 15, 81, 12, 62], ⟨169, true, (96039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,1, false⟩, [59, 72, 19, 23, 57, 56], ⟨17, false, (63513/100000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [7, 3, 82, 85, 22, 24], ⟨36, true, (191201/1000000)⟩⟩]
def state20 : List Endpoint := [⟨36, true, (191201/1000000)⟩, ⟨17, false, (63513/100000)⟩, ⟨169, true, (96039/1000000)⟩, ⟨156, true, (152837/1000000)⟩, ⟨467, true, (60987/500000)⟩, ⟨38, true, (57697/500000)⟩, ⟨468, true, (163139/500000)⟩, ⟨346, true, (83479/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨36, true, (191201/1000000)⟩, ⟨17, false, (63513/100000)⟩, ⟨169, true, (96039/1000000)⟩, ⟨156, true, (152837/1000000)⟩, ⟨467, true, (60987/500000)⟩, ⟨38, true, (57697/500000)⟩, ⟨468, true, (163139/500000)⟩, ⟨47, false, (469881/1000000)⟩, ⟨13, true, (52113/125000)⟩, ⟨367, true, (3717/31250)⟩, ⟨146, true, (16119/100000)⟩, ⟨78, true, (85901/500000)⟩, ⟨369, true, (47929/500000)⟩, ⟨246, true, (124971/1000000)⟩, ⟨478, true, (55653/500000)⟩, ⟨259, true, (80103/250000)⟩, ⟨234, true, (84831/250000)⟩, ⟨34, true, (718749/1000000)⟩, ⟨237, true, (38331/250000)⟩, ⟨456, true, (25809/200000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 23, 24, 52, 53, 54, 55, 56, 57, 58, 60, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [7, 4, 48, 51, 50, 11], ⟨68, true, (171361/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [8, 5, 49, 52, 55, 17, 19], ⟨236, true, (38423/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [26, 8, 1, 53, 29, 40], ⟨346, false, (21271/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [27, 9, 2, 54, 27], ⟨468, false, (122157/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [26, 16, 45, 2, 57, 12, 53], ⟨16, true, (33251/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [26, 15, 47, 18, 20, 36, 34], ⟨569, true, (134821/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 34, 20, 10, 23, 6, 11], ⟨37, true, (123749/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 35, 21, 11, 23, 5, 53], ⟨237, true, (153707/1000000)⟩⟩]
def state21 : List Endpoint := [⟨237, true, (153707/1000000)⟩, ⟨37, true, (123749/500000)⟩, ⟨569, true, (134821/1000000)⟩, ⟨16, true, (33251/250000)⟩, ⟨468, false, (122157/250000)⟩, ⟨346, false, (21271/40000)⟩, ⟨236, true, (38423/250000)⟩, ⟨68, true, (171361/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [56, 17], ⟨34, true, (359397/500000)⟩⟩, ⟨.polynomial 25, [9, 4, 44], ⟨13, true, (83441/200000)⟩⟩, ⟨.polynomial 26, [61, 58, 14], ⟨47, true, (153987/500000)⟩⟩, ⟨.polynomial 27, [3, 55, 50], ⟨234, true, (339707/1000000)⟩⟩, ⟨.polynomial 28, [55, 53, 6], ⟨259, true, (320821/1000000)⟩⟩, ⟨.polynomial 35, [17, 27, 41], ⟨468, true, (8157/25000)⟩⟩, ⟨.polynomial 3, [5, 62, 7, 65, 21], ⟨36, true, (153/800)⟩⟩, ⟨.polynomial 6, [5, 44, 64, 52, 35], ⟨15, true, (28797/250000)⟩⟩]
def state22 : List Endpoint := [⟨15, true, (28797/250000)⟩, ⟨36, true, (153/800)⟩, ⟨468, true, (8157/25000)⟩, ⟨259, true, (320821/1000000)⟩, ⟨234, true, (339707/1000000)⟩, ⟨47, true, (153987/500000)⟩, ⟨13, true, (83441/200000)⟩, ⟨34, true, (359397/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 6, [6, 45, 65, 53, 39], ⟨139, true, (4817/40000)⟩⟩, ⟨.polynomial 32, [62, 2, 36, 71, 60, 8, 43], ⟨246, true, (125017/1000000)⟩⟩, ⟨.polynomial 33, [53, 65, 20, 11, 1, 66, 19], ⟨369, true, (95911/1000000)⟩⟩, ⟨.polynomial 29, [67, 57, 47, 10, 18, 58, 16], ⟨78, true, (8597/50000)⟩⟩, ⟨.polynomial 34, [11, 23, 60, 15, 72, 55, 46], ⟨146, true, (32271/200000)⟩⟩, ⟨.polynomial 13, [12, 49, 59, 69, 26, 25, 45], ⟨367, true, (23791/200000)⟩⟩, ⟨.polynomial 16, [7, 17, 57], ⟨13, true, (208627/500000)⟩⟩, ⟨.polynomial 18, [47, 3, 37], ⟨47, false, (469743/1000000)⟩⟩]
def state23 : List Endpoint := [⟨47, false, (469743/1000000)⟩, ⟨13, true, (208627/500000)⟩, ⟨367, true, (23791/200000)⟩, ⟨146, true, (32271/200000)⟩, ⟨78, true, (8597/50000)⟩, ⟨369, true, (95911/1000000)⟩, ⟨246, true, (125017/1000000)⟩, ⟨139, true, (4817/40000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 30, [63, 2, 28], ⟨346, true, (333929/1000000)⟩⟩, ⟨.polynomial 31, [16, 49], ⟨38, true, (115401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [53, 1, 77, 11, 10, 63, 59], ⟨156, true, (152883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [54, 2, 78, 12, 76, 10, 57], ⟨169, true, (48023/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [4, 32, 76, 79, 19, 21], ⟨36, true, (191307/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [5, 33, 77, 80, 79, 9], ⟨68, true, (171439/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [6, 34, 78, 81, 84, 18, 22], ⟨236, true, (76931/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [55, 17, 1, 82, 58, 69], ⟨346, false, (531689/1000000)⟩⟩]
def state24 : List Endpoint := [⟨346, false, (531689/1000000)⟩, ⟨236, true, (76931/500000)⟩, ⟨68, true, (171439/1000000)⟩, ⟨36, true, (191307/1000000)⟩, ⟨169, true, (48023/500000)⟩, ⟨156, true, (152883/1000000)⟩, ⟨38, true, (115401/1000000)⟩, ⟨346, true, (333929/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [56, 18, 2, 83, 56], ⟨468, false, (9771/20000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [55, 14, 74, 2, 86, 10, 82], ⟨16, true, (133047/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 13, 76, 16, 21, 65, 63], ⟨569, true, (134939/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 63, 49, 39, 26, 6, 9], ⟨37, true, (61889/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 64, 50, 40, 24, 5, 82], ⟨237, true, (153829/1000000)⟩⟩, ⟨.polynomial 24, [85, 15], ⟨34, true, (143761/200000)⟩⟩, ⟨.polynomial 25, [9, 4, 73], ⟨13, true, (208677/500000)⟩⟩, ⟨.polynomial 27, [2, 83, 78], ⟨234, true, (339829/1000000)⟩⟩]
def state25 : List Endpoint := [⟨234, true, (339829/1000000)⟩, ⟨13, true, (208677/500000)⟩, ⟨34, true, (143761/200000)⟩, ⟨237, true, (153829/1000000)⟩, ⟨37, true, (61889/250000)⟩, ⟨569, true, (134939/1000000)⟩, ⟨16, true, (133047/1000000)⟩, ⟨468, false, (9771/20000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨234, true, (339829/1000000)⟩, ⟨13, true, (208677/500000)⟩, ⟨34, true, (143761/200000)⟩, ⟨237, true, (153829/1000000)⟩, ⟨37, true, (61889/250000)⟩, ⟨569, true, (134939/1000000)⟩, ⟨16, true, (133047/1000000)⟩, ⟨346, false, (531689/1000000)⟩, ⟨68, true, (171439/1000000)⟩, ⟨169, true, (48023/500000)⟩, ⟨156, true, (152883/1000000)⟩, ⟨38, true, (115401/1000000)⟩, ⟨47, false, (469743/1000000)⟩, ⟨468, true, (8157/25000)⟩, ⟨47, true, (153987/500000)⟩, ⟨17, false, (63513/100000)⟩, ⟨467, true, (60987/500000)⟩, ⟨478, true, (55653/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 10, 12, 13, 14, 16, 26, 29, 41, 44, 54, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.polynomial 28, [42, 40, 5], ⟨259, true, (320939/1000000)⟩⟩, ⟨.polynomial 3, [3, 48, 5, 51, 13], ⟨36, true, (4783/25000)⟩⟩, ⟨.polynomial 6, [3, 30, 50, 38, 21], ⟨15, true, (14401/125000)⟩⟩, ⟨.polynomial 6, [4, 31, 51, 39, 25], ⟨139, true, (60223/500000)⟩⟩, ⟨.polynomial 32, [48, 2, 22, 57, 46, 6, 29], ⟨246, true, (125031/1000000)⟩⟩, ⟨.polynomial 33, [39, 51, 14, 9, 1, 52, 20], ⟨369, true, (3837/40000)⟩⟩, ⟨.polynomial 29, [53, 43, 33, 8, 14, 44, 13], ⟨78, true, (171983/1000000)⟩⟩, ⟨.polynomial 34, [9, 17, 46, 13, 58, 41, 32], ⟨146, true, (161401/1000000)⟩⟩]
def state26 : List Endpoint := [⟨146, true, (161401/1000000)⟩, ⟨78, true, (171983/1000000)⟩, ⟨369, true, (3837/40000)⟩, ⟨246, true, (125031/1000000)⟩, ⟨139, true, (60223/500000)⟩, ⟨15, true, (14401/125000)⟩, ⟨36, true, (4783/25000)⟩, ⟨259, true, (320939/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 13, [10, 35, 45, 55, 19, 24, 31], ⟨367, true, (118957/1000000)⟩⟩, ⟨.polynomial 16, [7, 15, 43], ⟨13, true, (417367/1000000)⟩⟩, ⟨.polynomial 18, [33, 3, 27], ⟨47, false, (4697/10000)⟩⟩, ⟨.polynomial 30, [49, 2, 27], ⟨346, true, (333931/1000000)⟩⟩, ⟨.polynomial 31, [14, 35], ⟨38, true, (115403/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [39, 1, 63, 11, 10, 49, 45], ⟨156, true, (152897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [40, 2, 64, 12, 62, 10, 43], ⟨169, true, (6003/62500)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [4, 31, 62, 65, 17, 19], ⟨36, true, (95669/500000)⟩⟩]
def state27 : List Endpoint := [⟨36, true, (95669/500000)⟩, ⟨169, true, (6003/62500)⟩, ⟨156, true, (152897/1000000)⟩, ⟨38, true, (115403/1000000)⟩, ⟨346, true, (333931/1000000)⟩, ⟨47, false, (4697/10000)⟩, ⟨13, true, (417367/1000000)⟩, ⟨367, true, (118957/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [5, 32, 63, 66, 65, 9], ⟨68, true, (171463/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [6, 33, 64, 67, 70, 17, 20], ⟨236, true, (30783/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [41, 31, 1, 68, 44, 55], ⟨346, false, (265831/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [42, 32, 2, 69, 42], ⟨468, false, (244263/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 14, 60, 2, 72, 10, 68], ⟨16, true, (133061/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 13, 62, 16, 20, 51, 49], ⟨569, true, (134973/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 49, 39, 38, 24, 6, 9], ⟨37, true, (61893/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 50, 40, 39, 23, 5, 68], ⟨237, true, (153867/1000000)⟩⟩]
def state28 : List Endpoint := [⟨237, true, (153867/1000000)⟩, ⟨37, true, (61893/250000)⟩, ⟨569, true, (134973/1000000)⟩, ⟨16, true, (133061/1000000)⟩, ⟨468, false, (244263/500000)⟩, ⟨346, false, (265831/500000)⟩, ⟨236, true, (30783/200000)⟩, ⟨68, true, (171463/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 24, [71, 15], ⟨34, true, (718807/1000000)⟩⟩, ⟨.polynomial 25, [9, 4, 59], ⟨13, true, (417399/1000000)⟩⟩, ⟨.polynomial 27, [2, 69, 64], ⟨234, true, (339867/1000000)⟩⟩, ⟨.polynomial 28, [69, 67, 5], ⟨259, true, (320973/1000000)⟩⟩, ⟨.polynomial 3, [3, 75, 5, 78, 17], ⟨36, true, (191341/1000000)⟩⟩, ⟨.polynomial 6, [3, 57, 77, 65, 48], ⟨15, true, (57607/500000)⟩⟩, ⟨.polynomial 6, [4, 58, 78, 66, 52], ⟨139, true, (120453/1000000)⟩⟩, ⟨.polynomial 32, [75, 2, 49, 84, 73, 6, 56], ⟨246, true, (25007/200000)⟩⟩]
def state29 : List Endpoint := [⟨246, true, (25007/200000)⟩, ⟨139, true, (120453/1000000)⟩, ⟨15, true, (57607/500000)⟩, ⟨36, true, (191341/1000000)⟩, ⟨259, true, (320973/1000000)⟩, ⟨234, true, (339867/1000000)⟩, ⟨13, true, (417399/1000000)⟩, ⟨34, true, (718807/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 33, [66, 78, 17, 9, 1, 79, 47], ⟨369, true, (95929/1000000)⟩⟩, ⟨.polynomial 29, [80, 70, 60, 8, 16, 71, 14], ⟨78, true, (42999/250000)⟩⟩, ⟨.polynomial 34, [9, 20, 73, 13, 85, 68, 59], ⟨146, true, (32283/200000)⟩⟩, ⟨.polynomial 13, [10, 62, 72, 82, 22, 51, 58], ⟨367, true, (59479/500000)⟩⟩, ⟨.polynomial 16, [7, 15, 70], ⟨13, true, (208701/500000)⟩⟩, ⟨.polynomial 18, [60, 3, 54], ⟨47, false, (469687/1000000)⟩⟩, ⟨.polynomial 30, [76, 2, 54], ⟨346, true, (83483/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [65, 0, 89, 10, 9, 75, 71], ⟨156, true, (152901/1000000)⟩⟩]
def state30 : List Endpoint := [⟨156, true, (152901/1000000)⟩, ⟨346, true, (83483/250000)⟩, ⟨47, false, (469687/1000000)⟩, ⟨13, true, (208701/500000)⟩, ⟨367, true, (59479/500000)⟩, ⟨146, true, (32283/200000)⟩, ⟨78, true, (42999/250000)⟩, ⟨369, true, (95929/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨156, true, (152901/1000000)⟩, ⟨346, true, (83483/250000)⟩, ⟨47, false, (469687/1000000)⟩, ⟨13, true, (208701/500000)⟩, ⟨367, true, (59479/500000)⟩, ⟨146, true, (32283/200000)⟩, ⟨78, true, (42999/250000)⟩, ⟨369, true, (95929/1000000)⟩, ⟨246, true, (25007/200000)⟩, ⟨139, true, (120453/1000000)⟩, ⟨36, true, (191341/1000000)⟩, ⟨259, true, (320973/1000000)⟩, ⟨234, true, (339867/1000000)⟩, ⟨34, true, (718807/1000000)⟩, ⟨237, true, (153867/1000000)⟩, ⟨37, true, (61893/250000)⟩, ⟨38, true, (115403/1000000)⟩, ⟨468, true, (8157/25000)⟩, ⟨47, true, (153987/500000)⟩, ⟨17, false, (63513/100000)⟩, ⟨467, true, (60987/500000)⟩, ⟨478, true, (55653/500000)⟩, ⟨456, true, (25809/200000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨15, false, (41580/63001)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨245, true, (556731883/3465055000)⟩, ⟨238, true, (93/1000)⟩, ⟨79, true, (279/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 27, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [30, 1, 53, 10, 51, 9, 33], ⟨169, true, (96049/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [3, 21, 51, 54, 14, 16], ⟨36, true, (191347/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [4, 22, 52, 55, 54, 8], ⟨68, true, (17147/100000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [5, 23, 53, 56, 59, 15, 17], ⟨236, true, (38483/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [31, 21, 1, 57, 34, 44], ⟨346, false, (265827/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [32, 22, 2, 58, 32], ⟨468, false, (488519/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [31, 13, 49, 2, 61, 9, 57], ⟨16, true, (66533/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [31, 12, 51, 15, 18, 41, 39], ⟨569, true, (134983/1000000)⟩⟩]
def state31 : List Endpoint := [⟨569, true, (134983/1000000)⟩, ⟨16, true, (66533/500000)⟩, ⟨468, false, (488519/1000000)⟩, ⟨346, false, (265827/500000)⟩, ⟨236, true, (38483/250000)⟩, ⟨68, true, (17147/100000)⟩, ⟨36, true, (191347/1000000)⟩, ⟨169, true, (96049/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 39, 29, 28, 21, 6, 24], ⟨37, true, (247577/1000000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 40, 30, 29, 21, 5, 57], ⟨237, true, (153879/1000000)⟩⟩, ⟨.polynomial 24, [60, 14], ⟨34, true, (89851/125000)⟩⟩, ⟨.polynomial 25, [9, 4, 48], ⟨13, true, (417413/1000000)⟩⟩, ⟨.polynomial 27, [2, 58, 53], ⟨234, true, (339879/1000000)⟩⟩, ⟨.polynomial 28, [58, 56, 5], ⟨259, true, (320983/1000000)⟩⟩, ⟨.polynomial 3, [3, 64, 5, 67, 16], ⟨36, true, (47837/250000)⟩⟩, ⟨.polynomial 6, [3, 47, 66, 54, 38], ⟨15, true, (7201/62500)⟩⟩]
def state32 : List Endpoint := [⟨15, true, (7201/62500)⟩, ⟨36, true, (47837/250000)⟩, ⟨259, true, (320983/1000000)⟩, ⟨234, true, (339879/1000000)⟩, ⟨13, true, (417413/1000000)⟩, ⟨34, true, (89851/125000)⟩, ⟨237, true, (153879/1000000)⟩, ⟨37, true, (247577/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 6, [4, 48, 67, 55, 42], ⟨139, true, (24091/200000)⟩⟩, ⟨.polynomial 32, [64, 2, 39, 73, 62, 6, 46], ⟨246, true, (125037/1000000)⟩⟩, ⟨.polynomial 33, [55, 67, 17, 9, 1, 68, 37], ⟨369, true, (95931/1000000)⟩⟩, ⟨.polynomial 29, [69, 59, 50, 8, 16, 60, 14], ⟨78, true, (43/250)⟩⟩, ⟨.polynomial 34, [9, 20, 62, 13, 74, 57, 49], ⟨146, true, (161419/1000000)⟩⟩, ⟨.polynomial 16, [6, 14, 58], ⟨13, true, (208707/500000)⟩⟩, ⟨.polynomial 18, [49, 2, 43], ⟨47, false, (469683/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,3, false⟩, [0, 43, 73, 76, 12, 14], ⟨36, true, (191349/1000000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (191349/1000000)⟩, ⟨47, false, (469683/1000000)⟩, ⟨13, true, (208707/500000)⟩, ⟨146, true, (161419/1000000)⟩, ⟨78, true, (43/250)⟩, ⟨369, true, (95931/1000000)⟩, ⟨246, true, (125037/1000000)⟩, ⟨139, true, (24091/200000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨36, true, (191349/1000000)⟩, ⟨47, false, (469683/1000000)⟩, ⟨13, true, (208707/500000)⟩, ⟨146, true, (161419/1000000)⟩, ⟨78, true, (43/250)⟩, ⟨369, true, (95931/1000000)⟩, ⟨246, true, (125037/1000000)⟩, ⟨15, true, (7201/62500)⟩, ⟨259, true, (320983/1000000)⟩, ⟨234, true, (339879/1000000)⟩, ⟨34, true, (89851/125000)⟩, ⟨237, true, (153879/1000000)⟩, ⟨38, true, (115403/1000000)⟩, ⟨468, true, (8157/25000)⟩, ⟨47, true, (153987/500000)⟩, ⟨467, true, (60987/500000)⟩, ⟨478, true, (55653/500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (52743206361/63001000000)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (109791801/251000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 40, 41, 42, 44, 45, 48, 49, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 76, 77, 78, 79, 80] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [1, 15, 40, 43, 42, 4], ⟨68, true, (171473/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [2, 16, 41, 44, 47, 10, 12], ⟨236, true, (153937/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [21, 15, 1, 45, 24, 34], ⟨346, false, (531651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [22, 16, 2, 46, 22], ⟨468, false, (122129/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [22, 9, 39, 2, 49, 6, 45], ⟨16, true, (133067/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [22, 8, 41, 11, 13, 31, 29], ⟨569, true, (67493/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [2, 29, 22, 21, 16, 6, 18], ⟨37, true, (123789/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [3, 30, 23, 22, 16, 5, 46], ⟨237, true, (153883/1000000)⟩⟩]
def state34 : List Endpoint := [⟨237, true, (153883/1000000)⟩, ⟨37, true, (123789/500000)⟩, ⟨569, true, (67493/500000)⟩, ⟨16, true, (133067/1000000)⟩, ⟨468, false, (122129/250000)⟩, ⟨346, false, (531651/1000000)⟩, ⟨236, true, (153937/1000000)⟩, ⟨68, true, (171473/1000000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 25, [8, 3, 37], ⟨13, true, (52177/125000)⟩⟩, ⟨.polynomial 27, [1, 47, 42], ⟨234, true, (339883/1000000)⟩⟩, ⟨.polynomial 28, [47, 45, 4], ⟨259, true, (160493/500000)⟩⟩, ⟨.polynomial 3, [21, 51, 4, 54, 12], ⟨36, true, (3827/20000)⟩⟩, ⟨.polynomial 29, [52, 44, 35, 22, 11, 45, 9], ⟨78, true, (86001/500000)⟩⟩, ⟨.polynomial 36, [44, 27, 20, 46, 4, 40, 34], ⟨147, true, (21021/100000)⟩⟩, ⟨.polynomial 16, [2, 9, 43], ⟨13, true, (417417/1000000)⟩⟩, ⟨.polynomial 18, [34, 2, 31], ⟨47, false, (469681/1000000)⟩⟩]
def state35 : List Endpoint := [⟨47, false, (469681/1000000)⟩, ⟨13, true, (417417/1000000)⟩, ⟨147, true, (21021/100000)⟩, ⟨78, true, (86001/500000)⟩, ⟨36, true, (3827/20000)⟩, ⟨259, true, (160493/500000)⟩, ⟨234, true, (339883/1000000)⟩, ⟨13, true, (52177/125000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 18, [30, 35, 3], ⟨478, false, (273013/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [1, 32, 57, 60, 59, 4], ⟨68, true, (85737/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 2,3, false⟩, [2, 33, 58, 61, 64, 8, 10], ⟨236, true, (153939/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,4, true⟩, [38, 32, 1, 62, 41, 51], ⟨346, false, (10633/20000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [39, 33, 2, 63, 41, 54, 50], ⟨356, false, (52903/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [40, 34, 3, 64, 40], ⟨468, false, (97703/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 3,4, true⟩, [41, 38, 9, 36, 44, 54], ⟨347, false, (265501/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [41, 28, 58, 4, 68, 8, 64], ⟨16, true, (33267/250000)⟩⟩]
def state36 : List Endpoint := [⟨16, true, (33267/250000)⟩, ⟨347, false, (265501/1000000)⟩, ⟨468, false, (97703/200000)⟩, ⟨356, false, (52903/100000)⟩, ⟨346, false, (10633/20000)⟩, ⟨236, true, (153939/1000000)⟩, ⟨68, true, (85737/500000)⟩, ⟨478, false, (273013/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨16, true, (33267/250000)⟩, ⟨347, false, (265501/1000000)⟩, ⟨468, false, (97703/200000)⟩, ⟨356, false, (52903/100000)⟩, ⟨346, false, (10633/20000)⟩, ⟨236, true, (153939/1000000)⟩, ⟨68, true, (85737/500000)⟩, ⟨478, false, (273013/1000000)⟩, ⟨13, true, (417417/1000000)⟩, ⟨147, true, (21021/100000)⟩, ⟨78, true, (86001/500000)⟩, ⟨259, true, (160493/500000)⟩, ⟨234, true, (339883/1000000)⟩, ⟨34, true, (89851/125000)⟩, ⟨47, true, (153987/500000)⟩, ⟨467, true, (60987/500000)⟩, ⟨478, true, (55653/500000)⟩, ⟨14, false, (189/251)⟩, ⟨678, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (10257793639/63001000000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 34, 38, 39, 40, 44, 47, 48, 49, 50, 52, 53, 56, 59, 62, 63, 64, 66, 67, 68] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(4,6,8), 7, 2,3, false⟩, [2, 18, 16, 15, 12, 5, 27], ⟨237, true, (38471/250000)⟩⟩]
def state37 : List Endpoint := [⟨237, true, (38471/250000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 3]), (-1,[0, 2]), (1,[0]), ((-89851/125000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-417417/1000000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor4 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-160493/500000),[])]
def factor5 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-33267/250000),[])]
def factor8 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-85737/500000),[])]
def factor10 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-38471/250000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-55653/500000),[])]
def factor12 : Polynomial := [(-1,[8, 11]), (1,[3, 8]), (1,[11]), (1,[9, 10]), (-1,[9]), (-1,[3, 10]), ((273013/1000000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-21021/100000),[])]
def factor14 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-86001/500000),[])]
def factor15 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8]), ((-153987/500000),[])]
def factor18 : Polynomial := [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation22
def terms : SignedPoly := [(1,[(0,3,1)]),(-1,[(0,5,1)])]
end CoordinateRelation22
def factor22 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), (-1,[4, 5]), (1,[0, 4])]
namespace CoordinateRelation23
def terms : SignedPoly := earSupportTerms (0,4,5,9,1) true (102677689/100000000)
end CoordinateRelation23
def factor23 : Polynomial := [((189/251),[5, 12]), ((6872099939/25100000000),[0, 12]), ((-102677689/100000000),[5]), ((102677689/100000000),[13]), ((-102677689/100000000),[3, 12])]
def factor24 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[8, 11]), (1,[2, 11]), (1,[9, 10]), (-1,[2, 9]), ((-93/1000),[])]
def factor26 : Polynomial := [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3]), ((265501/1000000),[])]
def factor27 : Polynomial := [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3]), ((10633/20000),[])]
def factor28 : Polynomial := [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2]), ((52903/100000),[])]
def factor29 : Polynomial := [(-1,[6, 9]), (1,[0, 6]), (1,[7, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor30 : Polynomial := [(-1,[8, 11]), (1,[7, 8]), (1,[6, 11]), (1,[9, 10]), (-1,[6, 9]), (-1,[7, 10]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨34, true, (89851/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,4) true hs (by decide) (by decide +kernel)
    change (((89851/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,4)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (417417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((417417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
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
  · have he := hb (⟨259, true, (160493/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((160493/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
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
  · have he := hb (⟨16, true, (33267/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((33267/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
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
  · have he := hb (⟨68, true, (85737/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((85737/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (38471/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((38471/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (55653/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((55653/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, false, (273013/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (4,7,8)) ≤ (((273013/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (21021/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((21021/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (86001/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((86001/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨47, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) false hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨247, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation22.terms (by simpa [CoordinateRelation22.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.2.2) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation22.terms) hs (by decide +kernel) hr
    unfold factor22
    norm_num [CoordinateRelation22.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := ear_support_clause hs 0 4 5 9 1 true (807/2000) (3049/10000) (3049/10000) (102677689/100000000)
      (by decide +kernel) (by norm_num)
      (square_floor hs (0,4,5) true (807/2000) (10257793639/63001000000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨45, true, (10257793639/63001000000)⟩) (by decide +kernel)))
      (square_floor hs (4,5,9) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨459, true, (93/1000)⟩) (by decide +kernel)))
      (square_floor hs (5,9,1) true (3049/10000) (93/1000) (by decide) (by decide +kernel) (by norm_num) (hb (⟨159, true, (93/1000)⟩) (by decide +kernel))) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation23.terms) hs (by decide +kernel) hr
    have hU := hb (⟨14, false, (189/251)⟩) (by decide +kernel)
    have hX := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (0,4,1)) ≤ (((189/251):ℚ):ℝ) at hU
    rw [← hX] at hU
    have hY : OrientHolds false (Bracket.eval W (0,1,9)) :=
      Bracket.read_sound (b := (0,1,9)) (sg := false) hs (by decide +kernel)
    have hy : 0 ≤ sgArea false (Bracket.eval W (0,1,9)) := by
      rw [sgArea_eq_abs hY]; exact abs_nonneg _
    have hM := mul_le_mul_of_nonneg_right hU hy
    unfold factor23
    norm_num [CoordinateRelation23.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel hM ⊢
    nlinarith only [hrel,hM]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨378, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,8)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨347, false, (265501/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,7) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,7)) ≤ (((265501/1000000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨346, false, (10633/20000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,6)) ≤ (((10633/20000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, false, (52903/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,5,6)) ≤ (((52903/100000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨678, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,8)) at he
    rw [← hsg] at he
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((31/251),(20013/50000)), ((31/251),(91723/250000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((11539/40000),(475411/1000000)), ((152703/500000),(96383/200000)), ((279351/500000),(392023/500000)), ((309419/1000000),(116419/250000)), ((237331/250000),1), ((31/251),(36499/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]

def box0 : Box := [((31/251),(20013/50000)), ((31/251),(91723/250000)), ((554347/1000000),(220/251)), ((163501/200000),(220/251)), ((23343/55000),(220/251)), ((29987/50000),(220/251)), ((31/251),(110777/200000)), ((43301/200000),(161721/250000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((109517/125000),1), ((31/251),(36499/200000)), ((31/251),(31657/55000)), ((702049/1000000),1)]
def cutGroup0 : List Cut := [⟨0,3,true,(741441/1000000)⟩, ⟨1,0,false,(20013/50000)⟩, ⟨1,2,true,(554347/1000000)⟩, ⟨1,5,true,(29987/50000)⟩, ⟨2,3,true,(163501/200000)⟩, ⟨2,10,true,(109517/125000)⟩, ⟨2,11,false,(36499/200000)⟩, ⟨3,1,false,(91723/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsR.Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(20013/50000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((444491/1000000),(220/251)), ((29987/50000),(220/251)), ((176719/1000000),(110777/200000)), ((294979/1000000),(593671/1000000)), ((370523/1000000),(220/251)), ((147967/1000000),(184509/250000)), ((109517/125000),1), ((31/251),(36499/200000)), ((31/251),(555509/1000000)), ((190561/250000),1)]
def cutGroup1 : List Cut := [⟨3,2,true,(158277/250000)⟩, ⟨4,4,true,(444491/1000000)⟩, ⟨4,12,false,(555509/1000000)⟩, ⟨5,13,true,(143927/200000)⟩, ⟨6,13,true,(190561/250000)⟩, ⟨7,6,true,(176719/1000000)⟩, ⟨8,7,false,(593671/1000000)⟩, ⟨9,7,true,(294979/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(20013/50000)), ((31/251),(91723/250000)), ((158277/250000),(220/251)), ((163501/200000),(220/251)), ((444491/1000000),(220/251)), ((29987/50000),(220/251)), ((43301/200000),(110777/200000)), ((294979/1000000),(571039/1000000)), ((225233/500000),(852181/1000000)), ((295507/1000000),(124531/250000)), ((109517/125000),1), ((31/251),(36499/200000)), ((31/251),(555509/1000000)), ((190561/250000),1)]
def cutGroup2 : List Cut := [⟨10,9,true,(51091/250000)⟩, ⟨11,8,false,(852181/1000000)⟩, ⟨12,8,true,(225233/500000)⟩, ⟨13,9,false,(133257/200000)⟩, ⟨14,9,true,(295507/1000000)⟩, ⟨15,7,false,(571039/1000000)⟩, ⟨16,6,true,(43301/200000)⟩, ⟨17,9,false,(124531/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(20013/50000)), ((31/251),(91723/250000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((43301/200000),(110777/200000)), ((294979/1000000),(571039/1000000)), ((525117/1000000),(852181/1000000)), ((295507/1000000),(124531/250000)), ((237331/250000),1), ((31/251),(36499/200000)), ((31/251),(91723/250000)), ((415623/500000),1)]
def cutGroup3 : List Cut := [⟨18,8,true,(525117/1000000)⟩, ⟨19,5,true,(163501/200000)⟩, ⟨20,4,true,(158277/250000)⟩, ⟨20,12,false,(91723/250000)⟩, ⟨21,4,true,(163501/200000)⟩, ⟨22,2,true,(163501/200000)⟩, ⟨23,13,true,(415623/500000)⟩, ⟨24,10,true,(237331/250000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31/251),(20013/50000)), ((31/251),(91723/250000)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((163501/200000),(220/251)), ((233021/1000000),(475411/1000000)), ((294979/1000000),(110777/200000)), ((279351/500000),(403013/500000)), ((295507/1000000),(124531/250000)), ((237331/250000),1), ((31/251),(36499/200000)), ((31/251),(91723/250000)), ((237331/250000),1)]
def cutGroup4 : List Cut := [⟨5,13,true,(182101/200000)⟩, ⟨6,13,true,(237331/250000)⟩, ⟨8,6,false,(475411/1000000)⟩, ⟨8,7,false,(110777/200000)⟩, ⟨25,8,false,(403013/500000)⟩, ⟨12,8,true,(528407/1000000)⟩, ⟨26,8,true,(279351/500000)⟩, ⟨27,6,true,(233021/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def cutGroup5 : List Cut := [⟨15,7,false,(533667/1000000)⟩, ⟨28,6,true,(11539/40000)⟩, ⟨17,9,false,(29759/62500)⟩, ⟨8,7,false,(96383/200000)⟩, ⟨25,8,false,(392023/500000)⟩, ⟨29,7,true,(152703/500000)⟩, ⟨30,9,true,(309419/1000000)⟩, ⟨17,9,false,(116419/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state37, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  have hbox := refineBox_sound hbox hf cutCheck5
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : BoundsR.Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : terminalBox.Holds (coords a h b c e f X) := by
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  have hstate33 := replayWithCorners_sound hs hx hr hstate32 checked33
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hkept37 := retain_endpoints hstate36 retainChecked37
  have hstate37 := replayWithCorners_sound hs hx hr hkept37 checked37
  exact coordinate_bounds p hbox hs hstate37


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,4,7) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (3,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,7) false, Bracket.fact (2,4,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,6,9) true, Bracket.fact (0,5,7) false, Bracket.fact (0,4,7) false, Bracket.fact (0,3,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,4,6) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (0,5,6) false :: Bracket.fact (0,4,6) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, base_holds p hc⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-903628042313/6275000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) false) := by
    apply Bracket.fact_intro (0,4,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 true
            [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8])] ((-1143772330601/25100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,5,7) false) := by
    apply Bracket.fact_intro (0,5,7) false
    have hl := p.domain.abs_clearance (a := 0) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 true
            [(1,[4, 9]), (-1,[0, 4]), (-1,[8]), (1,[0, 8])] ((-298922393/1575025000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,5,7) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-167433394767/1568750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,6,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-17672659241/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,4,6) true) := by
    apply Bracket.fact_intro (2,4,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 6 false
            [(-1,[7]), (1,[1, 7]), (1,[3, 6]), (-1,[1, 3])] ((25676761/630010000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,4,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    apply Bracket.fact_intro (2,5,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 7 true
            [(1,[4, 9]), (-1,[1, 9]), (-1,[8]), (1,[1])] ((713772340813/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,5,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-135164494899/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,1,7) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-158074052487/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,6,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-52043503889/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,8) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-4552245911/25000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (2,7,9) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-171047/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,5,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-33459/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,5,7) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((2432314282369/251000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (3,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-281615511111/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((-125606297429/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (4,7,9) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-69591400417/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,6,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-97786955151/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (5,7,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((569826665429/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (1,6,8) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-751170887335669/7875125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb20 := (Bracket.fact (6,8,9) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,4,7) false) := by
    apply Bracket.fact_intro (2,4,7) false
    change sarea (W 2) (W 4) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 2 4 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (2,4,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (2,4,7) true) :: tb20
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,7) true hp,ht20⟩
    have hl := p.domain.triangle_checked (t := (0,2,4)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
          [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1804019997851/3137500000000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb21 := (Bracket.fact (2,4,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨568, false, (18937523207/31500500000)⟩, ⟨468, false, (5379129/10040000)⟩, ⟨358, false, (36499/200000)⟩, ⟨356, false, (5903711/10040000)⟩, ⟨135, false, (220/251)⟩, ⟨348, false, (6898311/50200000)⟩, ⟨346, false, (7244038223/12600200000)⟩, ⟨134, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨57, false, (3450279518951/6275000000000)⟩, ⟨48, false, (189/251)⟩, ⟨47, false, (2913045643951/6275000000000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2575721153/3150050000)⟩, ⟨678, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨568, true, (69591400417/200000000000)⟩, ⟨158, true, (6873332387251/10040000000000)⟩, ⟨157, true, (77916457627/200000000000)⟩, ⟨468, true, (153584065983/500000000000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (163501/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (163501/200000)⟩, ⟨345, true, (31/251)⟩, ⟨78, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨16, true, (962918011/8000000000)⟩, ⟨58, true, (149474310417/200000000000)⟩, ⟨48, true, (347/500)⟩, ⟨47, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (83449/200000)⟩, ⟨45, true, (574328847/3150050000)⟩, ⟨38, true, (7357261/62750000)⟩, ⟨37, true, (903628042313/6275000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (163501/200000)⟩, ⟨34, true, (347/500)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (18937523207/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((18937523207/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,8) true (5379129/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 true
              [(1,[6, 11]), (-1,[3, 6]), (-1,[11]), (-1,[7, 10]), (1,[7]), (1,[3, 10])] ((5379129/10040000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (36499/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((36499/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,6) true (5903711/10040000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 true
              [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2])] ((5903711/10040000))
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
    cap_seed hs (3,4,6) true (7244038223/12600200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 true
              [(1,[7]), (-1,[2, 7]), (-1,[3, 6]), (1,[2, 3])] ((7244038223/12600200000))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,7) false (3450279518951/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 7 false
              [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8])] ((3450279518951/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,7) false (2913045643951/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 7 false
              [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((2913045643951/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2575721153/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2575721153/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,8) true (69591400417/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
              [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-69591400417/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,8) true (6873332387251/10040000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-6873332387251/10040000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,7) true (77916457627/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 7 false
              [(1,[4, 9]), (1,[5, 8]), (-1,[4, 5]), (-1,[8])] ((-77916457627/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (4,6,8) true (153584065983/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 8 false
              [(-1,[6, 11]), (1,[3, 6]), (1,[11]), (1,[7, 10]), (-1,[7]), (-1,[3, 10])] ((-153584065983/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (163501/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-163501/200000))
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
    cost_seed p.domain hs (0,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,6) false (962918011/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 true
              [(-1,[5, 6]), (1,[0, 6])] ((-962918011/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,5,8) false (149474310417/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-149474310417/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (83449/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-83449/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,4,5) true (574328847/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-574328847/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,8) true (7357261/62750000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-7357261/62750000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,7) true (903628042313/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
              [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-903628042313/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,1,7) 6
def clause : Clause := [[(1,[17]), (-1,[16]), (-1,[167]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (1,[36, 57]), (-1,[37, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,4,1,6,7⟩
def clause : Clause := [[(-1,[14, 67]), (-1,[46, 17]), (1,[47, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,4,6,7,8⟩
def clause : Clause := [[(-1,[46, 78]), (1,[47, 68]), (-1,[48, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,4,5,7,8⟩
def clause : Clause := [[(-1,[345, 378]), (1,[347, 358]), (-1,[348, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(1,[135, 578]), (-1,[357, 158]), (-1,[358, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,5,7,8⟩
def clause : Clause := [[(-1,[56, 678]), (-1,[67, 568]), (1,[68, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 5 6 7 8
def clause : Clause := [[(-1,[567, 38]), (-1,[678, 35]), (-1,[578, 36]), (1,[568, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 4 0 6 7 8
def clause : Clause := [[(-1,[67, 348]), (-1,[678, 34]), (1,[78, 346]), (-1,[68, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (1,[478, 35]), (-1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 6 7 8
def clause : Clause := [[(-1,[67, 358]), (-1,[678, 35]), (1,[78, 356]), (-1,[68, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 1 0 4 6 7
def clause : Clause := [[(-1,[46, 137]), (1,[467, 13]), (-1,[67, 134]), (-1,[47, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 7 0 3 4 8
def clause : Clause := [[(-1,[34, 678]), (-1,[348, 67]), (1,[48, 367]), (-1,[38, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 3 4 5 1
def clause : Clause := [[(-1,[345, 167]), (-1,[145, 367]), (-1,[135, 467]), (1,[134, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 8 0 3 4 7
def clause : Clause := [[(-1,[34, 678]), (-1,[347, 68]), (-1,[47, 368]), (1,[37, 468])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(-1,[46]), (-1,[67]), (1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (-1,[78]), (1,[48]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(-1,[56]), (-1,[67]), (1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (4,6,7,8)
def clause : Clause := [[(-1,[467]), (-1,[478]), (1,[468]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.supportQuad (4,0,3,8) [6, 7] true 2
def clause : Clause := [(rel.index facts true).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,4,8) 7
def clause : Clause := [[(1,[48]), (-1,[47]), (-1,[478]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨0,3,4,6,7⟩
def clause : Clause := [[(-1,[34, 67]), (1,[36, 47]), (-1,[37, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨3,0,4,5,7⟩
def clause : Clause := [[(-1,[34, 357]), (1,[35, 347]), (-1,[37, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨7,0,4,6,8⟩
def clause : Clause := [[(-1,[47, 678]), (-1,[67, 478]), (1,[78, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(-1,[347, 678]), (1,[367, 478]), (-1,[378, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(1,[38, 478]), (-1,[48, 378]), (1,[78, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 0 3 4 6 7 8
def clause : Clause := [[(-1,[467, 38]), (-1,[678, 34]), (-1,[478, 36]), (1,[468, 37])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (3,4,6,7)
def clause : Clause := [[(1,[346]), (-1,[367]), (-1,[347]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel false (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (4,0,3,8) [6, 7] true 2 (by decide +kernel) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 39, 20], ⟨68, false, (17641/50000)⟩⟩, ⟨.polynomial 1, [36, 35, 17], ⟨17, true, (76591/250000)⟩⟩, ⟨.polynomial 2, [47, 41, 46, 43, 16], ⟨56, true, (113717/1000000)⟩⟩, ⟨.polynomial 3, [48, 37, 46, 0, 12], ⟨36, true, (84027/500000)⟩⟩, ⟨.polynomial 4, [45, 37, 43, 40, 14], ⟨56, true, (14353/125000)⟩⟩, ⟨.polynomial 5, [45, 39, 44, 3, 16], ⟨16, true, (144961/1000000)⟩⟩, ⟨.polynomial 6, [45, 38, 43, 40, 17], ⟨68, true, (7883/50000)⟩⟩, ⟨.polynomial 7, [52, 36, 49, 38, 21], ⟨358, true, (11069/100000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (11069/100000)⟩, ⟨68, true, (7883/50000)⟩, ⟨16, true, (144961/1000000)⟩, ⟨56, true, (14353/125000)⟩, ⟨36, true, (84027/500000)⟩, ⟨56, true, (113717/1000000)⟩, ⟨17, true, (76591/250000)⟩, ⟨68, false, (17641/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [39, 31, 37, 35, 10], ⟨347, true, (27583/250000)⟩⟩, ⟨.polynomial 9, [36, 27, 1, 28, 13], ⟨578, true, (121837/1000000)⟩⟩, ⟨.polynomial 10, [5, 25, 44, 27, 9], ⟨567, true, (1906/15625)⟩⟩, ⟨.polynomial 11, [0, 53, 26, 56, 1, 7, 11], ⟨37, true, (23039/125000)⟩⟩, ⟨.polynomial 12, [43, 6, 34, 8, 40, 51, 19], ⟨56, true, (130847/1000000)⟩⟩, ⟨.polynomial 13, [47, 42, 28, 59, 6, 4, 19], ⟨78, true, (39391/250000)⟩⟩, ⟨.polynomial 14, [52, 6, 0, 45, 51, 41, 27], ⟨478, true, (2048/15625)⟩⟩, ⟨.polynomial 15, [49, 7, 30, 60, 8, 42, 18], ⟨78, true, (21467/125000)⟩⟩]
def state1 : List Endpoint := [⟨78, true, (21467/125000)⟩, ⟨478, true, (2048/15625)⟩, ⟨78, true, (39391/250000)⟩, ⟨56, true, (130847/1000000)⟩, ⟨37, true, (23039/125000)⟩, ⟨567, true, (1906/15625)⟩, ⟨578, true, (121837/1000000)⟩, ⟨347, true, (27583/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [55, 41, 50, 46, 54, 42, 28], ⟨467, true, (83807/500000)⟩⟩, ⟨.polynomial 17, [58, 40, 38, 5, 54, 44, 25], ⟨347, true, (56269/500000)⟩⟩, ⟨.polynomial 18, [64, 33, 47, 52, 60, 1, 28], ⟨367, true, (123299/1000000)⟩⟩, ⟨.polynomial 19, [50, 35, 41, 0, 47, 2, 26], ⟨567, true, (186811/1000000)⟩⟩, ⟨.polynomial 20, [66, 35, 2, 13, 58, 44, 21], ⟨37, true, (202011/1000000)⟩⟩, ⟨.polynomial 21, [60, 55, 4], ⟨47, true, (176807/500000)⟩⟩, ⟨.polynomial 22, [32, 6, 7], ⟨47, false, (450181/1000000)⟩⟩, ⟨.polynomial 23, [10, 57, 3], ⟨57, true, (205329/500000)⟩⟩]
def state2 : List Endpoint := [⟨57, true, (205329/500000)⟩, ⟨47, false, (450181/1000000)⟩, ⟨47, true, (176807/500000)⟩, ⟨37, true, (202011/1000000)⟩, ⟨567, true, (186811/1000000)⟩, ⟨367, true, (123299/1000000)⟩, ⟨347, true, (56269/500000)⟩, ⟨467, true, (83807/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def kept3 : List Endpoint := [⟨57, true, (205329/500000)⟩, ⟨47, false, (450181/1000000)⟩, ⟨47, true, (176807/500000)⟩, ⟨37, true, (202011/1000000)⟩, ⟨567, true, (186811/1000000)⟩, ⟨347, true, (56269/500000)⟩, ⟨467, true, (83807/500000)⟩, ⟨78, true, (21467/125000)⟩, ⟨478, true, (2048/15625)⟩, ⟨348, false, (6898311/50200000)⟩, ⟨58, false, (220/251)⟩, ⟨57, false, (3450279518951/6275000000000)⟩, ⟨48, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (2575721153/3150050000)⟩, ⟨678, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (149474310417/200000000000)⟩, ⟨48, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (574328847/3150050000)⟩, ⟨38, true, (7357261/62750000)⟩, ⟨35, true, (163501/200000)⟩]
theorem retainChecked3 : references state2 [0, 1, 2, 3, 4, 6, 7, 8, 9, 29, 32, 33, 34, 37, 38, 39, 45, 47, 51, 53, 55, 58, 60, 61, 63, 65, 66, 69] = some kept3 := by decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [6, 8, 15], ⟨468, true, (195843/500000)⟩⟩, ⟨.polynomial 25, [24, 10], ⟨34, true, (179847/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [16, 7, 4, 5, 16], ⟨37, false, (14061/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [16, 21, 3, 6, 26, 22, 19], ⟨478, true, (4899/31250)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 0,8, false⟩, [5, 10, 25, 28, 27, 11], ⟨68, true, (89423/500000)⟩⟩, ⟨.barycentric ⟨(0,7,4), 6, 3,7, true⟩, [6, 11, 26, 29, 2, 10], ⟨367, false, (91519/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [18, 5, 1, 30, 31, 28], ⟨56, true, (13561/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,8, false⟩, [19, 6, 2, 31, 19], ⟨468, false, (481143/1000000)⟩⟩]
def state3 : List Endpoint := [⟨468, false, (481143/1000000)⟩, ⟨56, true, (13561/100000)⟩, ⟨367, false, (91519/500000)⟩, ⟨68, true, (89423/500000)⟩, ⟨478, true, (4899/31250)⟩, ⟨37, false, (14061/40000)⟩, ⟨34, true, (179847/250000)⟩, ⟨468, true, (195843/500000)⟩] ++ kept3
theorem checked3 : replayWithCorners facts clauses kept3 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,8,4), 7, 0,3, false⟩, [20, 4, 15, 10, 6, 34], ⟨37, true, (219133/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 7, 0,8, true⟩, [21, 5, 16, 11, 21], ⟨78, false, (242607/1000000)⟩⟩, ⟨.barycentric ⟨(0,7,5), 6, 0,3, false⟩, [21, 14, 31, 3, 37, 1], ⟨36, true, (48079/250000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,3, false⟩, [3, 26, 7, 17, 9, 0, 37], ⟨37, true, (129047/500000)⟩⟩, ⟨.barycentric ⟨(4,6,8), 7, 0,8, false⟩, [4, 27, 8, 18, 35, 7], ⟨78, true, (38483/200000)⟩⟩, ⟨.polynomial 26, [1, 15, 18], ⟨34, true, (362123/500000)⟩⟩, ⟨.polynomial 27, [16, 1, 10], ⟨48, true, (702797/1000000)⟩⟩, ⟨.polynomial 27, [27, 2, 11], ⟨47, false, (201903/500000)⟩⟩]
def state4 : List Endpoint := [⟨47, false, (201903/500000)⟩, ⟨48, true, (702797/1000000)⟩, ⟨34, true, (362123/500000)⟩, ⟨78, true, (38483/200000)⟩, ⟨37, true, (129047/500000)⟩, ⟨36, true, (48079/250000)⟩, ⟨78, false, (242607/1000000)⟩, ⟨37, true, (219133/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [28, 18, 3], ⟨478, false, (2587/12500)⟩⟩, ⟨.polynomial 28, [3, 38, 5, 41, 1], ⟨36, true, (226241/1000000)⟩⟩, ⟨.polynomial 6, [42, 5, 3, 39, 2], ⟨68, true, (8247/40000)⟩⟩, ⟨.polynomial 29, [5, 37, 7, 39, 32], ⟨347, true, (113213/1000000)⟩⟩, ⟨.polynomial 30, [22, 35, 41, 16, 10], ⟨467, true, (195647/1000000)⟩⟩, ⟨.polynomial 31, [1, 36, 38, 0, 15], ⟨478, true, (156929/1000000)⟩⟩, ⟨.polynomial 32, [7, 39, 12, 31, 5], ⟨38, true, (6189/40000)⟩⟩, ⟨.polynomial 33, [2, 0, 38, 9, 1, 5, 15], ⟨37, true, (55339/200000)⟩⟩]
def state5 : List Endpoint := [⟨37, true, (55339/200000)⟩, ⟨38, true, (6189/40000)⟩, ⟨478, true, (156929/1000000)⟩, ⟨467, true, (195647/1000000)⟩, ⟨347, true, (113213/1000000)⟩, ⟨68, true, (8247/40000)⟩, ⟨36, true, (226241/1000000)⟩, ⟨478, false, (2587/12500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨37, true, (55339/200000)⟩, ⟨38, true, (6189/40000)⟩, ⟨478, true, (156929/1000000)⟩, ⟨467, true, (195647/1000000)⟩, ⟨68, true, (8247/40000)⟩, ⟨36, true, (226241/1000000)⟩, ⟨48, true, (702797/1000000)⟩, ⟨34, true, (362123/500000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨34, false, (2575721153/3150050000)⟩, ⟨678, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (574328847/3150050000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 5, 6, 9, 10, 34, 36, 38, 39, 40, 41, 42, 43, 45, 48, 49] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 17, [18, 13, 12, 0, 6, 14, 8], ⟨347, true, (123273/1000000)⟩⟩, ⟨.polynomial 18, [8, 12, 16, 17, 2, 4, 10], ⟨367, true, (70569/500000)⟩⟩, ⟨.polynomial 34, [19, 11, 6], ⟨468, false, (226907/500000)⟩⟩, ⟨.polynomial 35, [2, 1, 6], ⟨346, true, (230029/500000)⟩⟩, ⟨.polynomial 24, [1, 6, 15], ⟨467, false, (40777/200000)⟩⟩]
def state6 : List Endpoint := [⟨467, false, (40777/200000)⟩, ⟨346, true, (230029/500000)⟩, ⟨468, false, (226907/500000)⟩, ⟨367, true, (70569/500000)⟩, ⟨347, true, (123273/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨34, false, (2575721153/3150050000)⟩, ⟨346, true, (230029/500000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (226241/1000000)⟩, ⟨67, true, (93/1000)⟩, ⟨367, true, (70569/500000)⟩, ⟨467, false, (40777/200000)⟩]
def zeroTest : BaryTest := ⟨(0,3,4),6,6,7,true⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-726190592119/303026018000000) := by decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hs := signs_hold p hc hbox hAFP hAEP hBFP hBHP hBPS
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
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate6 (⟨34, false, (2575721153/3150050000)⟩) (by decide +kernel), hstate6 (⟨346, true, (230029/500000)⟩) (by decide +kernel), hstate6 (⟨46, true, (93/1000)⟩) (by decide +kernel), hstate6 (⟨36, true, (226241/1000000)⟩) (by decide +kernel), hstate6 (⟨67, true, (93/1000)⟩) (by decide +kernel), hstate6 (⟨367, true, (70569/500000)⟩) (by decide +kernel), hstate6 (⟨467, false, (40777/200000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₁₃] at hh


end Stage1

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 7 3)
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9))) : False := by
  have hbox := BoundsR.bounds_hold p hc
  have hbox := Stage0.phaseOne_box p hc hbox hAFP hAEP hBFP hBHP hBPS
  exact Stage1.excluded p hc hbox hAFP hAEP hBFP hBHP hBPS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.RE_HA.Rmmpmp
