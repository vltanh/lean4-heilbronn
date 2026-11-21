module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSH
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BCSHBoundsRpmmpm

/-! The scalar contradiction of the BC/SH route BoundsRpmmpmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmmpmpmp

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

open MixedSigns.BC_SH (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (2,6,8) false, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((3129591/62750000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((7702254093/552200000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((4248519/126002000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (2,4,7) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2413992940449/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((989534269/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (3,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((948042527/20000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (3,5,7) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((1542090649/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (4,1,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3237573026663/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-2407533115597/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (5,6,8) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((132720988849/50200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,7,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (6,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (2,6,8) false) :: tb10
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .hull 6, .central false, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central false, .hull 4, false, true⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht10 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb18 := (Bracket.fact (2,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (5709983551/11000000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨157, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨249, true, (131877839/393756250)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (387641662253077/3937562500000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (5709983551/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((5709983551/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (71380169/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((71380169/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,7) true (29616111/50200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 7 true
              [(1,[2, 9]), (-1,[1, 9])] ((29616111/50200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (2164052681/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((2164052681/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((189/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 1 true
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
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((41580/63001))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (3276800941/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((3276800941/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (59960793/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-59960793/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (817671491227/3451250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-817671491227/3451250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (114310121/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-114310121/251000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,9) true (131877839/393756250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-131877839/393756250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (387641662253077/3937562500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-387641662253077/3937562500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,0,3,6,8⟩
def clause : Clause := [[(1,[39, 689]), (-1,[69, 389]), (-1,[89, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,6,7,8⟩
def clause : Clause := [[(1,[69, 789]), (-1,[79, 689]), (-1,[89, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 4 5 1 9
def clause : Clause := [[(-1,[145, 679]), (-1,[159, 467]), (1,[149, 567]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,2,8,9⟩
def clause : Clause := [[(-1,[23, 389]), (1,[38, 239]), (-1,[39, 238])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 5 7 0 3 1 9
def clause : Clause := [[(-1,[13, 579]), (-1,[139, 57]), (-1,[19, 357]), (1,[39, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [22, 38], ⟨567, false, (55329/200000)⟩⟩, ⟨.polynomial 1, [23, 76, 68], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [22, 77, 61], ⟨369, false, (46733/100000)⟩⟩, ⟨.polynomial 3, [10, 57, 54], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 4, [11, 54, 36], ⟨247, false, (138099/200000)⟩⟩, ⟨.polynomial 5, [81, 65, 78, 72, 21], ⟨36, true, (104973/1000000)⟩⟩, ⟨.polynomial 6, [80, 70, 78, 72, 28], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 7, [62, 56, 61, 57, 2], ⟨126, true, (105997/1000000)⟩⟩]
def state0 : List Endpoint := [⟨126, true, (105997/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨36, true, (104973/1000000)⟩, ⟨247, false, (138099/200000)⟩, ⟨146, false, (138099/200000)⟩, ⟨369, false, (46733/100000)⟩, ⟨356, false, (100899/200000)⟩, ⟨567, false, (55329/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [81, 52, 80, 53, 31], ⟨389, true, (6599/62500)⟩⟩, ⟨.polynomial 9, [3, 48, 81, 50, 30], ⟨369, true, (17771/125000)⟩⟩, ⟨.polynomial 10, [53, 47, 52, 51, 8], ⟨138, true, (52609/500000)⟩⟩, ⟨.polynomial 11, [87, 45, 75, 58, 30], ⟨359, true, (22037/200000)⟩⟩, ⟨.polynomial 12, [77, 46, 76, 47, 31], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 13, [68, 40, 5, 45, 9], ⟨127, true, (26937/250000)⟩⟩, ⟨.polynomial 14, [8, 40, 73, 55, 11], ⟨16, true, (118191/1000000)⟩⟩, ⟨.polynomial 15, [88, 50, 80, 60, 32], ⟨358, true, (97873/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (97873/1000000)⟩, ⟨16, true, (118191/1000000)⟩, ⟨127, true, (26937/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨138, true, (52609/500000)⟩, ⟨369, true, (17771/125000)⟩, ⟨389, true, (6599/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [88, 45, 78, 4, 19], ⟨59, true, (10839/100000)⟩⟩, ⟨.polynomial 17, [89, 42, 10, 7, 31], ⟨379, true, (144141/1000000)⟩⟩, ⟨.polynomial 18, [77, 9, 76, 8, 38], ⟨689, true, (19081/125000)⟩⟩, ⟨.polynomial 19, [12, 0, 77, 44, 33], ⟨789, true, (14611/100000)⟩⟩, ⟨.polynomial 20, [66, 80, 53, 93, 61, 88, 35], ⟨346, true, (127183/1000000)⟩⟩, ⟨.polynomial 21, [64, 81, 52, 94, 62, 86, 36], ⟨356, true, (453/2500)⟩⟩, ⟨.polynomial 22, [63, 80, 48, 95, 61, 82, 37], ⟨369, true, (3133/20000)⟩⟩, ⟨.polynomial 23, [93, 12, 83, 69, 91, 64, 44], ⟨468, true, (59157/500000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (59157/500000)⟩, ⟨369, true, (3133/20000)⟩, ⟨356, true, (453/2500)⟩, ⟨346, true, (127183/1000000)⟩, ⟨789, true, (14611/100000)⟩, ⟨689, true, (19081/125000)⟩, ⟨379, true, (144141/1000000)⟩, ⟨59, true, (10839/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 13, 84, 67, 89, 65, 45], ⟨568, true, (41919/200000)⟩⟩, ⟨.polynomial 25, [79, 65, 74, 71, 78, 66, 36], ⟨467, true, (7287/62500)⟩⟩, ⟨.polynomial 26, [80, 65, 74, 72, 78, 67, 37], ⟨469, true, (75341/500000)⟩⟩, ⟨.polynomial 27, [101, 61, 9, 98, 20, 74, 47], ⟨457, true, (94019/1000000)⟩⟩, ⟨.polynomial 28, [104, 53, 16, 89, 11, 66, 48], ⟨567, true, (20223/200000)⟩⟩, ⟨.polynomial 29, [102, 54, 20, 90, 87, 67, 49], ⟨678, true, (6219/62500)⟩⟩, ⟨.polynomial 30, [66, 55, 59, 4, 64, 57, 29], ⟨149, true, (111977/1000000)⟩⟩, ⟨.polynomial 31, [107, 56, 97, 8, 105, 59, 45], ⟨357, true, (38231/200000)⟩⟩]
def state3 : List Endpoint := [⟨357, true, (38231/200000)⟩, ⟨149, true, (111977/1000000)⟩, ⟨678, true, (6219/62500)⟩, ⟨567, true, (20223/200000)⟩, ⟨457, true, (94019/1000000)⟩, ⟨469, true, (75341/500000)⟩, ⟨467, true, (7287/62500)⟩, ⟨568, true, (41919/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [26, 17, 73], ⟨13, true, (79041/250000)⟩⟩, ⟨.polynomial 33, [27, 94, 71], ⟨37, true, (290973/1000000)⟩⟩, ⟨.polynomial 34, [54, 27, 16], ⟨37, false, (11839/20000)⟩⟩, ⟨.polynomial 35, [104, 101, 7], ⟨45, true, (280019/1000000)⟩⟩, ⟨.polynomial 36, [106, 96, 12], ⟨48, true, (152157/500000)⟩⟩, ⟨.polynomial 37, [103, 98, 8], ⟨56, true, (57423/200000)⟩⟩, ⟨.polynomial 38, [54, 98, 13], ⟨56, false, (5739/10000)⟩⟩, ⟨.polynomial 39, [100, 99, 9], ⟨78, true, (4461/15625)⟩⟩]
def state4 : List Endpoint := [⟨78, true, (4461/15625)⟩, ⟨56, false, (5739/10000)⟩, ⟨56, true, (57423/200000)⟩, ⟨48, true, (152157/500000)⟩, ⟨45, true, (280019/1000000)⟩, ⟨37, false, (11839/20000)⟩, ⟨37, true, (290973/1000000)⟩, ⟨13, true, (79041/250000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [101, 33, 65], ⟨69, true, (289239/1000000)⟩⟩, ⟨.polynomial 41, [95, 90, 15], ⟨247, true, (4728/15625)⟩⟩, ⟨.polynomial 42, [96, 90, 15], ⟨249, true, (168341/500000)⟩⟩, ⟨.polynomial 43, [75, 17, 70], ⟨146, true, (4728/15625)⟩⟩, ⟨.polynomial 44, [74, 15, 71], ⟨156, true, (57423/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 23, 7, 39, 8, 90, 80], ⟨468, true, (27337/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [68, 14, 112, 12, 118, 29], ⟨79, true, (109619/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [12, 85, 108, 41, 105, 38, 27], ⟨689, true, (41043/200000)⟩⟩]
def state5 : List Endpoint := [⟨689, true, (41043/200000)⟩, ⟨79, true, (109619/1000000)⟩, ⟨468, true, (27337/200000)⟩, ⟨156, true, (57423/200000)⟩, ⟨146, true, (4728/15625)⟩, ⟨249, true, (168341/500000)⟩, ⟨247, true, (4728/15625)⟩, ⟨69, true, (289239/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨689, true, (41043/200000)⟩, ⟨79, true, (109619/1000000)⟩, ⟨468, true, (27337/200000)⟩, ⟨156, true, (57423/200000)⟩, ⟨146, true, (4728/15625)⟩, ⟨249, true, (168341/500000)⟩, ⟨247, true, (4728/15625)⟩, ⟨69, true, (289239/1000000)⟩, ⟨78, true, (4461/15625)⟩, ⟨56, false, (5739/10000)⟩, ⟨56, true, (57423/200000)⟩, ⟨45, true, (280019/1000000)⟩, ⟨37, true, (290973/1000000)⟩, ⟨13, true, (79041/250000)⟩, ⟨149, true, (111977/1000000)⟩, ⟨678, true, (6219/62500)⟩, ⟨567, true, (20223/200000)⟩, ⟨467, true, (7287/62500)⟩, ⟨369, true, (3133/20000)⟩, ⟨356, true, (453/2500)⟩, ⟨346, true, (127183/1000000)⟩, ⟨379, true, (144141/1000000)⟩, ⟨59, true, (10839/100000)⟩, ⟨358, true, (97873/1000000)⟩, ⟨127, true, (26937/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨389, true, (6599/62500)⟩, ⟨126, true, (105997/1000000)⟩, ⟨36, true, (104973/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (5709983551/11000000000)⟩, ⟨148, false, (189/251)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨249, false, (220/251)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨239, false, (189/251)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨14, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (387641662253077/3937562500000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 17, 18, 19, 22, 25, 26, 27, 30, 31, 32, 34, 35, 36, 39, 40, 42, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 80, 82, 83, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 102, 103, 104, 105, 108, 109, 110, 111, 113, 114, 117, 118, 120, 121, 124, 125, 126] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [50, 18, 7, 29, 80, 23, 25], ⟨568, true, (210157/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [51, 22, 2, 13, 12, 70, 61], ⟨457, true, (129101/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 5,8, true⟩, [52, 23, 3, 14, 82, 25, 27], ⟨578, true, (20309/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [52, 1, 84, 85, 57, 41], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [52, 63, 83, 86, 26, 64, 62], ⟨579, true, (949/10000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [52, 7, 81, 88, 53, 37], ⟨146, false, (659989/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [15, 22, 83, 87, 84, 64, 62], ⟨179, true, (123141/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [53, 6, 83, 17, 59, 30], ⟨356, false, (464319/1000000)⟩⟩]
def state6 : List Endpoint := [⟨356, false, (464319/1000000)⟩, ⟨179, true, (123141/1000000)⟩, ⟨146, false, (659989/1000000)⟩, ⟨579, true, (949/10000)⟩, ⟨247, false, (597/1000)⟩, ⟨578, true, (20309/100000)⟩, ⟨457, true, (129101/1000000)⟩, ⟨568, true, (210157/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [54, 7, 84, 18, 58, 34, 35], ⟨369, false, (85811/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,8, true⟩, [55, 6, 17, 90, 55], ⟨78, false, (116081/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [54, 65, 11, 87, 96, 29, 36], ⟨357, true, (11157/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [55, 66, 12, 88, 95, 29], ⟨379, true, (3717/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [2, 27, 88, 89, 100, 87, 86], ⟨236, true, (122803/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [56, 13, 20, 89, 98, 97], ⟨36, true, (106123/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [57, 14, 21, 90, 60, 36], ⟨56, false, (566779/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [56, 79, 43, 2, 20, 81, 29], ⟨469, true, (81853/500000)⟩⟩]
def state7 : List Endpoint := [⟨469, true, (81853/500000)⟩, ⟨56, false, (566779/1000000)⟩, ⟨36, true, (106123/1000000)⟩, ⟨236, true, (122803/1000000)⟩, ⟨379, true, (3717/25000)⟩, ⟨357, true, (11157/50000)⟩, ⟨78, false, (116081/200000)⟩, ⟨369, false, (85811/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [56, 78, 87, 3, 103, 29, 95], ⟨16, true, (64089/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [54, 21, 45, 89, 52, 48], ⟨169, false, (502411/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [14, 35, 89, 90, 91, 42], ⟨126, true, (24979/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 3,8, false⟩, [55, 3, 89, 91, 93, 86, 46], ⟨368, true, (18867/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [14, 77, 37, 79, 93, 1], ⟨127, true, (115391/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [3, 76, 14, 78, 89, 41, 87], ⟨347, true, (41651/200000)⟩⟩, ⟨.polynomial 0, [84, 38], ⟨35, true, (140193/200000)⟩⟩, ⟨.polynomial 45, [39, 38], ⟨58, true, (707469/1000000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (707469/1000000)⟩, ⟨35, true, (140193/200000)⟩, ⟨347, true, (41651/200000)⟩, ⟨127, true, (115391/1000000)⟩, ⟨368, true, (18867/200000)⟩, ⟨126, true, (24979/200000)⟩, ⟨169, false, (502411/1000000)⟩, ⟨16, true, (64089/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨58, true, (707469/1000000)⟩, ⟨35, true, (140193/200000)⟩, ⟨347, true, (41651/200000)⟩, ⟨127, true, (115391/1000000)⟩, ⟨368, true, (18867/200000)⟩, ⟨126, true, (24979/200000)⟩, ⟨16, true, (64089/500000)⟩, ⟨56, false, (566779/1000000)⟩, ⟨36, true, (106123/1000000)⟩, ⟨236, true, (122803/1000000)⟩, ⟨379, true, (3717/25000)⟩, ⟨357, true, (11157/50000)⟩, ⟨369, false, (85811/200000)⟩, ⟨356, false, (464319/1000000)⟩, ⟨179, true, (123141/1000000)⟩, ⟨579, true, (949/10000)⟩, ⟨247, false, (597/1000)⟩, ⟨689, true, (41043/200000)⟩, ⟨79, true, (109619/1000000)⟩, ⟨468, true, (27337/200000)⟩, ⟨156, true, (57423/200000)⟩, ⟨146, true, (4728/15625)⟩, ⟨247, true, (4728/15625)⟩, ⟨56, true, (57423/200000)⟩, ⟨678, true, (6219/62500)⟩, ⟨59, true, (10839/100000)⟩, ⟨358, true, (97873/1000000)⟩, ⟨389, true, (6599/62500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (5709983551/11000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨124, false, (220/251)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (387641662253077/3937562500000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 15, 16, 17, 19, 20, 24, 25, 26, 27, 28, 30, 34, 39, 46, 47, 51, 54, 55, 57, 58, 59, 61, 63, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 105, 107, 108, 109, 112] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [24, 47], ⟨89, true, (349677/500000)⟩⟩, ⟨.polynomial 47, [46, 70, 12], ⟨37, false, (112071/200000)⟩⟩, ⟨.polynomial 48, [10, 8, 57], ⟨13, true, (327301/1000000)⟩⟩, ⟨.polynomial 49, [11, 70, 56], ⟨37, true, (292123/1000000)⟩⟩, ⟨.polynomial 50, [74, 70, 23], ⟨48, true, (64537/200000)⟩⟩, ⟨.polynomial 51, [72, 23, 52], ⟨69, true, (295619/1000000)⟩⟩, ⟨.polynomial 52, [15, 68, 59], ⟨237, true, (308803/1000000)⟩⟩, ⟨.polynomial 3, [40, 70, 12], ⟨146, false, (3293/5000)⟩⟩]
def state9 : List Endpoint := [⟨146, false, (3293/5000)⟩, ⟨237, true, (308803/1000000)⟩, ⟨69, true, (295619/1000000)⟩, ⟨48, true, (64537/200000)⟩, ⟨37, true, (292123/1000000)⟩, ⟨13, true, (327301/1000000)⟩, ⟨37, false, (112071/200000)⟩, ⟨89, true, (349677/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 53, [62, 18, 22], ⟨139, true, (364821/1000000)⟩⟩, ⟨.polynomial 54, [57, 23, 56], ⟨169, true, (309141/1000000)⟩⟩, ⟨.polynomial 6, [6, 35, 81, 79, 55], ⟨79, true, (109761/1000000)⟩⟩, ⟨.polynomial 55, [83, 5, 82, 77, 48], ⟨36, true, (2671/25000)⟩⟩, ⟨.polynomial 7, [76, 74, 75, 15, 28], ⟨126, true, (63043/500000)⟩⟩, ⟨.polynomial 56, [86, 40, 84, 78, 47], ⟨38, true, (49377/500000)⟩⟩, ⟨.polynomial 8, [0, 71, 85, 72, 60], ⟨389, true, (105671/1000000)⟩⟩, ⟨.polynomial 9, [3, 6, 86, 70, 59], ⟨369, true, (3137/20000)⟩⟩]
def state10 : List Endpoint := [⟨369, true, (3137/20000)⟩, ⟨389, true, (105671/1000000)⟩, ⟨38, true, (49377/500000)⟩, ⟨126, true, (63043/500000)⟩, ⟨36, true, (2671/25000)⟩, ⟨79, true, (109761/1000000)⟩, ⟨169, true, (309141/1000000)⟩, ⟨139, true, (364821/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 10, [72, 20, 42, 71, 29], ⟨138, true, (1823/15625)⟩⟩, ⟨.polynomial 11, [18, 68, 42, 77, 59], ⟨359, true, (113879/1000000)⟩⟩, ⟨.polynomial 12, [18, 69, 43, 70, 60], ⟨589, true, (109963/1000000)⟩⟩, ⟨.polynomial 13, [83, 67, 6, 69, 11], ⟨127, true, (115803/1000000)⟩⟩, ⟨.polynomial 14, [8, 10, 14, 75, 32], ⟨16, true, (2204/15625)⟩⟩, ⟨.polynomial 15, [7, 73, 21, 79, 62], ⟨358, true, (49787/500000)⟩⟩, ⟨.polynomial 57, [17, 3, 21, 74, 62], ⟨489, true, (114687/1000000)⟩⟩, ⟨.polynomial 58, [91, 4, 22, 72, 51], ⟨59, true, (109081/1000000)⟩⟩]
def state11 : List Endpoint := [⟨59, true, (109081/1000000)⟩, ⟨489, true, (114687/1000000)⟩, ⟨358, true, (49787/500000)⟩, ⟨16, true, (2204/15625)⟩, ⟨127, true, (115803/1000000)⟩, ⟨589, true, (109963/1000000)⟩, ⟨359, true, (113879/1000000)⟩, ⟨138, true, (1823/15625)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 59, [77, 0, 71, 25, 8, 93, 31], ⟨379, true, (158653/1000000)⟩⟩, ⟨.polynomial 60, [49, 1, 42, 94, 72, 25, 32], ⟨789, true, (42227/250000)⟩⟩, ⟨.polynomial 20, [85, 92, 47, 12, 81, 21, 65], ⟨346, true, (67893/500000)⟩⟩, ⟨.polynomial 21, [83, 93, 47, 13, 82, 27, 66], ⟨356, true, (92021/500000)⟩⟩, ⟨.polynomial 22, [83, 27, 18, 14, 19, 94, 67], ⟨369, true, (171977/1000000)⟩⟩, ⟨.polynomial 24, [52, 12, 95, 85, 29, 84, 73], ⟨568, true, (21777/100000)⟩⟩, ⟨.polynomial 61, [77, 27, 19, 85, 24, 84, 60], ⟨67, true, (1543/15625)⟩⟩, ⟨.polynomial 25, [94, 85, 93, 90, 53, 86, 66], ⟨467, true, (119917/1000000)⟩⟩]
def state12 : List Endpoint := [⟨467, true, (119917/1000000)⟩, ⟨67, true, (1543/15625)⟩, ⟨568, true, (21777/100000)⟩, ⟨369, true, (171977/1000000)⟩, ⟨356, true, (92021/500000)⟩, ⟨346, true, (67893/500000)⟩, ⟨789, true, (42227/250000)⟩, ⟨379, true, (158653/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 62, [29, 47, 23, 101, 100, 43, 75], ⟨157, true, (51077/500000)⟩⟩, ⟨.polynomial 28, [34, 80, 15, 2, 9, 86, 76], ⟨567, true, (103153/1000000)⟩⟩, ⟨.polynomial 29, [20, 81, 19, 3, 33, 87, 77], ⟨678, true, (20173/200000)⟩⟩, ⟨.polynomial 33, [23, 4, 88], ⟨37, true, (9331/31250)⟩⟩, ⟨.polynomial 37, [105, 5, 2], ⟨56, true, (58981/200000)⟩⟩, ⟨.polynomial 38, [77, 103, 7], ⟨56, false, (22629/40000)⟩⟩, ⟨.polynomial 40, [7, 27, 85], ⟨69, true, (301513/1000000)⟩⟩, ⟨.polynomial 63, [72, 102, 26], ⟨146, false, (657409/1000000)⟩⟩]
def state13 : List Endpoint := [⟨146, false, (657409/1000000)⟩, ⟨69, true, (301513/1000000)⟩, ⟨56, false, (22629/40000)⟩, ⟨56, true, (58981/200000)⟩, ⟨37, true, (9331/31250)⟩, ⟨678, true, (20173/200000)⟩, ⟨567, true, (103153/1000000)⟩, ⟨157, true, (51077/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨146, false, (657409/1000000)⟩, ⟨69, true, (301513/1000000)⟩, ⟨56, false, (22629/40000)⟩, ⟨56, true, (58981/200000)⟩, ⟨37, true, (9331/31250)⟩, ⟨678, true, (20173/200000)⟩, ⟨567, true, (103153/1000000)⟩, ⟨157, true, (51077/500000)⟩, ⟨467, true, (119917/1000000)⟩, ⟨67, true, (1543/15625)⟩, ⟨369, true, (171977/1000000)⟩, ⟨356, true, (92021/500000)⟩, ⟨346, true, (67893/500000)⟩, ⟨789, true, (42227/250000)⟩, ⟨379, true, (158653/1000000)⟩, ⟨59, true, (109081/1000000)⟩, ⟨489, true, (114687/1000000)⟩, ⟨358, true, (49787/500000)⟩, ⟨16, true, (2204/15625)⟩, ⟨127, true, (115803/1000000)⟩, ⟨589, true, (109963/1000000)⟩, ⟨359, true, (113879/1000000)⟩, ⟨389, true, (105671/1000000)⟩, ⟨38, true, (49377/500000)⟩, ⟨126, true, (63043/500000)⟩, ⟨36, true, (2671/25000)⟩, ⟨169, true, (309141/1000000)⟩, ⟨237, true, (308803/1000000)⟩, ⟨48, true, (64537/200000)⟩, ⟨37, false, (112071/200000)⟩, ⟨89, true, (349677/500000)⟩, ⟨58, true, (707469/1000000)⟩, ⟨35, true, (140193/200000)⟩, ⟨347, true, (41651/200000)⟩, ⟨357, true, (11157/50000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (5709983551/11000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 28, 30, 33, 35, 38, 39, 40, 41, 42, 51, 56, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 41, [69, 68, 8], ⟨247, true, (305917/1000000)⟩⟩, ⟨.polynomial 43, [57, 9, 55], ⟨146, true, (305917/1000000)⟩⟩, ⟨.polynomial 44, [9, 8, 56], ⟨156, true, (298307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [54, 37, 77, 7, 26, 50], ⟨78, false, (137469/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [55, 38, 78, 8, 80, 19], ⟨79, true, (27699/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [34, 64, 14, 30, 35, 27, 18], ⟨689, true, (216259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [56, 16, 7, 31, 34, 70, 22], ⟨468, true, (71411/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [57, 17, 8, 32, 38, 24, 27], ⟨568, true, (56363/250000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (56363/250000)⟩, ⟨468, true, (71411/500000)⟩, ⟨689, true, (216259/1000000)⟩, ⟨79, true, (27699/250000)⟩, ⟨78, false, (137469/250000)⟩, ⟨156, true, (298307/1000000)⟩, ⟨146, true, (305917/1000000)⟩, ⟨247, true, (305917/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 14, 17, 82, 81, 63, 34], ⟨179, true, (128531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [56, 1, 81, 12, 59, 30, 31], ⟨369, false, (105059/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [55, 63, 5, 19, 42, 21, 31], ⟨357, true, (28421/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 16, 83, 20, 88, 38, 82], ⟨236, true, (64749/500000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [56, 6, 13, 84, 35, 88], ⟨36, true, (107607/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [57, 7, 14, 85, 60, 28], ⟨56, false, (277831/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [55, 12, 38, 83, 54, 51], ⟨169, false, (62659/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [50, 23, 83, 84, 85, 34], ⟨126, true, (2523/20000)⟩⟩]
def state15 : List Endpoint := [⟨126, true, (2523/20000)⟩, ⟨169, false, (62659/125000)⟩, ⟨56, false, (277831/500000)⟩, ⟨36, true, (107607/1000000)⟩, ⟨236, true, (64749/500000)⟩, ⟨357, true, (28421/125000)⟩, ⟨369, false, (105059/250000)⟩, ⟨179, true, (128531/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [55, 72, 76, 49, 37, 73, 71], ⟨579, true, (19043/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [17, 71, 25, 73, 87, 1], ⟨127, true, (58011/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [3, 71, 9, 72, 83, 30, 81], ⟨347, true, (4277/20000)⟩⟩, ⟨.polynomial 0, [78, 25], ⟨35, true, (703003/1000000)⟩⟩, ⟨.polynomial 45, [26, 25], ⟨58, true, (177717/250000)⟩⟩, ⟨.polynomial 46, [26, 74], ⟨89, true, (140143/200000)⟩⟩, ⟨.polynomial 47, [73, 96, 11], ⟨37, false, (556127/1000000)⟩⟩, ⟨.polynomial 48, [10, 41, 84], ⟨13, true, (341663/1000000)⟩⟩]
def state16 : List Endpoint := [⟨13, true, (341663/1000000)⟩, ⟨37, false, (556127/1000000)⟩, ⟨89, true, (140143/200000)⟩, ⟨58, true, (177717/250000)⟩, ⟨35, true, (703003/1000000)⟩, ⟨347, true, (4277/20000)⟩, ⟨127, true, (58011/500000)⟩, ⟨579, true, (19043/200000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 49, [11, 33, 83], ⟨37, true, (299359/1000000)⟩⟩, ⟨.polynomial 50, [100, 97, 18], ⟨48, true, (164411/500000)⟩⟩, ⟨.polynomial 51, [35, 21, 79], ⟨69, true, (75637/250000)⟩⟩, ⟨.polynomial 52, [15, 95, 86], ⟨237, true, (157749/500000)⟩⟩, ⟨.polynomial 53, [88, 42, 19], ⟨139, true, (47523/125000)⟩⟩, ⟨.polynomial 54, [83, 20, 82], ⟨169, true, (314531/1000000)⟩⟩, ⟨.polynomial 5, [10, 102, 53, 33, 77], ⟨36, true, (53909/500000)⟩⟩, ⟨.polynomial 6, [6, 46, 107, 105, 82], ⟨79, true, (27723/250000)⟩⟩]
def state17 : List Endpoint := [⟨79, true, (27723/250000)⟩, ⟨36, true, (53909/500000)⟩, ⟨169, true, (314531/1000000)⟩, ⟨139, true, (47523/125000)⟩, ⟨237, true, (157749/500000)⟩, ⟨69, true, (75637/250000)⟩, ⟨48, true, (164411/500000)⟩, ⟨37, true, (299359/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨79, true, (27723/250000)⟩, ⟨36, true, (53909/500000)⟩, ⟨169, true, (314531/1000000)⟩, ⟨139, true, (47523/125000)⟩, ⟨237, true, (157749/500000)⟩, ⟨69, true, (75637/250000)⟩, ⟨48, true, (164411/500000)⟩, ⟨13, true, (341663/1000000)⟩, ⟨37, false, (556127/1000000)⟩, ⟨89, true, (140143/200000)⟩, ⟨58, true, (177717/250000)⟩, ⟨35, true, (703003/1000000)⟩, ⟨347, true, (4277/20000)⟩, ⟨127, true, (58011/500000)⟩, ⟨579, true, (19043/200000)⟩, ⟨56, false, (277831/500000)⟩, ⟨357, true, (28421/125000)⟩, ⟨369, false, (105059/250000)⟩, ⟨689, true, (216259/1000000)⟩, ⟨156, true, (298307/1000000)⟩, ⟨146, true, (305917/1000000)⟩, ⟨247, true, (305917/1000000)⟩, ⟨678, true, (20173/200000)⟩, ⟨369, true, (171977/1000000)⟩, ⟨59, true, (109081/1000000)⟩, ⟨358, true, (49787/500000)⟩, ⟨247, false, (597/1000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (5709983551/11000000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨129, false, (71380169/125500000)⟩, ⟨124, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 22, 26, 29, 30, 31, 37, 42, 47, 49, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 7, [61, 59, 60, 13, 26], ⟨126, true, (15773/125000)⟩⟩, ⟨.polynomial 64, [69, 26, 12, 63, 35], ⟨38, true, (24781/250000)⟩⟩, ⟨.polynomial 8, [0, 56, 69, 57, 45], ⟨389, true, (6611/62500)⟩⟩, ⟨.polynomial 11, [14, 51, 27, 60, 43], ⟨359, true, (114277/1000000)⟩⟩, ⟨.polynomial 12, [14, 52, 28, 53, 44], ⟨589, true, (55257/500000)⟩⟩, ⟨.polynomial 14, [6, 7, 10, 57, 22], ⟨16, true, (36913/250000)⟩⟩, ⟨.polynomial 15, [4, 55, 16, 61, 45], ⟨358, true, (2501/25000)⟩⟩, ⟨.polynomial 57, [13, 2, 16, 56, 45], ⟨489, true, (115809/1000000)⟩⟩]
def state18 : List Endpoint := [⟨489, true, (115809/1000000)⟩, ⟨358, true, (2501/25000)⟩, ⟨16, true, (36913/250000)⟩, ⟨589, true, (55257/500000)⟩, ⟨359, true, (114277/1000000)⟩, ⟨389, true, (6611/62500)⟩, ⟨38, true, (24781/250000)⟩, ⟨126, true, (15773/125000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 58, [72, 3, 17, 54, 35], ⟨59, true, (109339/1000000)⟩⟩, ⟨.polynomial 59, [59, 0, 53, 20, 32, 74, 24], ⟨379, true, (164743/1000000)⟩⟩, ⟨.polynomial 60, [32, 1, 28, 75, 54, 20, 25], ⟨789, true, (87509/500000)⟩⟩, ⟨.polynomial 20, [67, 74, 31, 9, 63, 17, 48], ⟨346, true, (137131/1000000)⟩⟩, ⟨.polynomial 21, [65, 75, 31, 10, 64, 22, 49], ⟨356, true, (46519/250000)⟩⟩, ⟨.polynomial 22, [65, 22, 15, 11, 16, 76, 50], ⟨369, true, (21863/125000)⟩⟩, ⟨.polynomial 61, [58, 21, 14, 66, 19, 65, 43], ⟨67, true, (50887/500000)⟩⟩, ⟨.polynomial 25, [75, 66, 74, 71, 36, 67, 48], ⟨467, true, (24077/200000)⟩⟩]
def state19 : List Endpoint := [⟨467, true, (24077/200000)⟩, ⟨67, true, (50887/500000)⟩, ⟨369, true, (21863/125000)⟩, ⟨356, true, (46519/250000)⟩, ⟨346, true, (137131/1000000)⟩, ⟨789, true, (87509/500000)⟩, ⟨379, true, (164743/1000000)⟩, ⟨59, true, (109339/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 62, [23, 30, 19, 81, 80, 32, 57], ⟨157, true, (106077/1000000)⟩⟩, ⟨.polynomial 28, [28, 61, 13, 2, 8, 67, 58], ⟨567, true, (51933/500000)⟩⟩, ⟨.polynomial 29, [16, 62, 15, 3, 27, 68, 59], ⟨678, true, (2029/20000)⟩⟩, ⟨.polynomial 33, [20, 4, 69], ⟨37, true, (4728/15625)⟩⟩, ⟨.polynomial 37, [85, 5, 2], ⟨56, true, (3733/12500)⟩⟩, ⟨.polynomial 40, [6, 21, 65], ⟨69, true, (152833/500000)⟩⟩, ⟨.polynomial 41, [82, 81, 6], ⟨247, true, (61277/200000)⟩⟩, ⟨.polynomial 43, [70, 7, 68], ⟨146, true, (61277/200000)⟩⟩]
def state20 : List Endpoint := [⟨146, true, (61277/200000)⟩, ⟨247, true, (61277/200000)⟩, ⟨69, true, (152833/500000)⟩, ⟨56, true, (3733/12500)⟩, ⟨37, true, (4728/15625)⟩, ⟨678, true, (2029/20000)⟩, ⟨567, true, (51933/500000)⟩, ⟨157, true, (106077/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [7, 6, 69], ⟨156, true, (302943/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [67, 41, 90, 5, 23, 63], ⟨78, false, (545609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [68, 42, 91, 6, 93, 17], ⟨79, true, (111383/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [35, 77, 12, 28, 36, 24, 16], ⟨689, true, (21869/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [69, 14, 6, 29, 34, 83, 20], ⟨468, true, (145071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [70, 15, 7, 30, 39, 22, 24], ⟨568, true, (228673/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [45, 12, 15, 95, 94, 76, 32], ⟨179, true, (130077/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [69, 1, 94, 10, 42, 29], ⟨36, true, (21673/200000)⟩⟩]
def state21 : List Endpoint := [⟨36, true, (21673/200000)⟩, ⟨179, true, (130077/1000000)⟩, ⟨568, true, (228673/1000000)⟩, ⟨468, true, (145071/1000000)⟩, ⟨689, true, (21869/100000)⟩, ⟨79, true, (111383/1000000)⟩, ⟨78, false, (545609/1000000)⟩, ⟨156, true, (302943/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [70, 2, 95, 11, 73, 28, 29], ⟨369, false, (416131/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [69, 77, 6, 18, 44, 20, 29], ⟨357, true, (4569/20000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 15, 97, 19, 102, 38, 96], ⟨236, true, (5237/40000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [70, 7, 13, 98, 73, 26], ⟨56, false, (553203/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 1,9, false⟩, [68, 12, 35, 96, 67, 64], ⟨169, false, (250633/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [67, 84, 88, 49, 33, 85, 83], ⟨579, true, (95257/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [1, 82, 7, 83, 94, 26, 92], ⟨347, true, (26837/125000)⟩⟩, ⟨.polynomial 0, [89, 21], ⟨35, true, (175929/250000)⟩⟩]
def state22 : List Endpoint := [⟨35, true, (175929/250000)⟩, ⟨347, true, (26837/125000)⟩, ⟨579, true, (95257/1000000)⟩, ⟨169, false, (250633/500000)⟩, ⟨56, false, (553203/1000000)⟩, ⟨236, true, (5237/40000)⟩, ⟨357, true, (4569/20000)⟩, ⟨369, false, (416131/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨35, true, (175929/250000)⟩, ⟨347, true, (26837/125000)⟩, ⟨579, true, (95257/1000000)⟩, ⟨169, false, (250633/500000)⟩, ⟨56, false, (553203/1000000)⟩, ⟨236, true, (5237/40000)⟩, ⟨357, true, (4569/20000)⟩, ⟨369, false, (416131/1000000)⟩, ⟨36, true, (21673/200000)⟩, ⟨179, true, (130077/1000000)⟩, ⟨468, true, (145071/1000000)⟩, ⟨689, true, (21869/100000)⟩, ⟨79, true, (111383/1000000)⟩, ⟨156, true, (302943/1000000)⟩, ⟨146, true, (61277/200000)⟩, ⟨247, true, (61277/200000)⟩, ⟨56, true, (3733/12500)⟩, ⟨678, true, (2029/20000)⟩, ⟨567, true, (51933/500000)⟩, ⟨67, true, (50887/500000)⟩, ⟨369, true, (21863/125000)⟩, ⟨379, true, (164743/1000000)⟩, ⟨59, true, (109339/1000000)⟩, ⟨358, true, (2501/25000)⟩, ⟨16, true, (36913/250000)⟩, ⟨38, true, (24781/250000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 21, 22, 25, 26, 30, 31, 33, 34, 38, 67, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [18, 17], ⟨58, true, (356083/500000)⟩⟩, ⟨.polynomial 46, [18, 41], ⟨89, true, (7013/10000)⟩⟩, ⟨.polynomial 47, [40, 63, 8], ⟨37, false, (111009/200000)⟩⟩, ⟨.polynomial 48, [11, 27, 51], ⟨13, true, (349017/1000000)⟩⟩, ⟨.polynomial 49, [12, 23, 50], ⟨37, true, (303139/1000000)⟩⟩, ⟨.polynomial 50, [67, 64, 15], ⟨48, true, (331071/1000000)⟩⟩, ⟨.polynomial 51, [25, 18, 46], ⟨69, true, (306157/1000000)⟩⟩, ⟨.polynomial 52, [12, 62, 53], ⟨237, true, (12677/40000)⟩⟩]
def state23 : List Endpoint := [⟨237, true, (12677/40000)⟩, ⟨69, true, (306157/1000000)⟩, ⟨48, true, (331071/1000000)⟩, ⟨37, true, (303139/1000000)⟩, ⟨13, true, (349017/1000000)⟩, ⟨37, false, (111009/200000)⟩, ⟨89, true, (7013/10000)⟩, ⟨58, true, (356083/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 53, [55, 29, 17], ⟨139, true, (19391/50000)⟩⟩, ⟨.polynomial 54, [50, 18, 49], ⟨169, true, (316077/1000000)⟩⟩, ⟨.polynomial 5, [10, 69, 35, 26, 44], ⟨36, true, (108441/1000000)⟩⟩, ⟨.polynomial 6, [6, 33, 74, 72, 49], ⟨79, true, (111451/1000000)⟩⟩, ⟨.polynomial 64, [76, 35, 12, 70, 42], ⟨38, true, (9927/100000)⟩⟩, ⟨.polynomial 8, [0, 63, 76, 64, 52], ⟨389, true, (52909/500000)⟩⟩, ⟨.polynomial 11, [14, 58, 36, 67, 50], ⟨359, true, (114419/1000000)⟩⟩, ⟨.polynomial 12, [14, 59, 37, 60, 51], ⟨589, true, (27681/250000)⟩⟩]
def state24 : List Endpoint := [⟨589, true, (27681/250000)⟩, ⟨359, true, (114419/1000000)⟩, ⟨389, true, (52909/500000)⟩, ⟨38, true, (9927/100000)⟩, ⟨79, true, (111451/1000000)⟩, ⟨36, true, (108441/1000000)⟩, ⟨169, true, (316077/1000000)⟩, ⟨139, true, (19391/50000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 14, [5, 6, 9, 64, 23], ⟨16, true, (150789/1000000)⟩⟩, ⟨.polynomial 15, [4, 62, 16, 68, 52], ⟨358, true, (50109/500000)⟩⟩, ⟨.polynomial 57, [12, 2, 16, 63, 52], ⟨489, true, (116233/1000000)⟩⟩, ⟨.polynomial 58, [79, 3, 17, 61, 45], ⟨59, true, (54723/500000)⟩⟩, ⟨.polynomial 59, [66, 0, 60, 20, 40, 81, 24], ⟨379, true, (33221/200000)⟩⟩, ⟨.polynomial 60, [38, 1, 32, 82, 61, 20, 25], ⟨789, true, (88279/500000)⟩⟩, ⟨.polynomial 20, [74, 81, 36, 9, 70, 16, 55], ⟨346, true, (137529/1000000)⟩⟩, ⟨.polynomial 21, [72, 82, 36, 10, 71, 22, 56], ⟨356, true, (37381/200000)⟩⟩]
def state25 : List Endpoint := [⟨356, true, (37381/200000)⟩, ⟨346, true, (137529/1000000)⟩, ⟨789, true, (88279/500000)⟩, ⟨379, true, (33221/200000)⟩, ⟨59, true, (54723/500000)⟩, ⟨489, true, (116233/1000000)⟩, ⟨358, true, (50109/500000)⟩, ⟨16, true, (150789/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 22, [72, 22, 14, 11, 15, 83, 57], ⟨369, true, (22023/125000)⟩⟩, ⟨.polynomial 61, [65, 21, 13, 73, 18, 72, 52], ⟨67, true, (103327/1000000)⟩⟩, ⟨.polynomial 25, [82, 73, 81, 78, 41, 74, 55], ⟨467, true, (120451/1000000)⟩⟩, ⟨.polynomial 62, [23, 29, 18, 88, 87, 33, 64], ⟨157, true, (53947/500000)⟩⟩, ⟨.polynomial 28, [28, 68, 13, 2, 8, 74, 65], ⟨567, true, (52093/500000)⟩⟩, ⟨.polynomial 29, [16, 69, 15, 3, 27, 75, 66], ⟨678, true, (25433/250000)⟩⟩, ⟨.polynomial 33, [19, 4, 76], ⟨37, true, (4762/15625)⟩⟩, ⟨.polynomial 37, [92, 5, 2], ⟨56, true, (300513/1000000)⟩⟩]
def state26 : List Endpoint := [⟨56, true, (300513/1000000)⟩, ⟨37, true, (4762/15625)⟩, ⟨678, true, (25433/250000)⟩, ⟨567, true, (52093/500000)⟩, ⟨157, true, (53947/500000)⟩, ⟨467, true, (120451/1000000)⟩, ⟨67, true, (103327/1000000)⟩, ⟨369, true, (22023/125000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 40, [6, 20, 72], ⟨69, true, (153889/500000)⟩⟩, ⟨.polynomial 41, [89, 88, 6], ⟨247, true, (306451/1000000)⟩⟩, ⟨.polynomial 43, [77, 7, 75], ⟨146, true, (306451/1000000)⟩⟩, ⟨.polynomial 44, [7, 6, 76], ⟨156, true, (7627/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [74, 42, 97, 5, 23, 70], ⟨78, false, (8508/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [75, 43, 98, 6, 100, 17], ⟨79, true, (27923/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [35, 84, 12, 27, 36, 24, 16], ⟨689, true, (109707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [76, 14, 6, 28, 33, 90, 20], ⟨468, true, (5839/40000)⟩⟩]
def state27 : List Endpoint := [⟨468, true, (5839/40000)⟩, ⟨689, true, (109707/500000)⟩, ⟨79, true, (27923/250000)⟩, ⟨78, false, (8508/15625)⟩, ⟨156, true, (7627/25000)⟩, ⟨146, true, (306451/1000000)⟩, ⟨247, true, (306451/1000000)⟩, ⟨69, true, (153889/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨468, true, (5839/40000)⟩, ⟨689, true, (109707/500000)⟩, ⟨79, true, (27923/250000)⟩, ⟨78, false, (8508/15625)⟩, ⟨156, true, (7627/25000)⟩, ⟨146, true, (306451/1000000)⟩, ⟨247, true, (306451/1000000)⟩, ⟨69, true, (153889/500000)⟩, ⟨56, true, (300513/1000000)⟩, ⟨678, true, (25433/250000)⟩, ⟨567, true, (52093/500000)⟩, ⟨67, true, (103327/1000000)⟩, ⟨369, true, (22023/125000)⟩, ⟨356, true, (37381/200000)⟩, ⟨346, true, (137529/1000000)⟩, ⟨379, true, (33221/200000)⟩, ⟨59, true, (54723/500000)⟩, ⟨358, true, (50109/500000)⟩, ⟨16, true, (150789/1000000)⟩, ⟨589, true, (27681/250000)⟩, ⟨359, true, (114419/1000000)⟩, ⟨389, true, (52909/500000)⟩, ⟨38, true, (9927/100000)⟩, ⟨36, true, (108441/1000000)⟩, ⟨169, true, (316077/1000000)⟩, ⟨237, true, (12677/40000)⟩, ⟨58, true, (356083/500000)⟩, ⟨35, true, (175929/250000)⟩, ⟨347, true, (26837/125000)⟩, ⟨169, false, (250633/500000)⟩, ⟨56, false, (553203/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 29, 30, 32, 39, 40, 41, 43, 44, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [42, 12, 7, 23, 26, 17, 19], ⟨568, true, (230029/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [31, 11, 12, 67, 66, 48, 25], ⟨179, true, (130501/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [41, 1, 66, 10, 29, 24], ⟨36, true, (54351/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [42, 2, 67, 11, 45, 23, 24], ⟨369, false, (207041/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [41, 49, 6, 15, 31, 17, 24], ⟨357, true, (57217/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 14, 69, 16, 74, 30, 68], ⟨236, true, (26249/200000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [42, 7, 13, 70, 45, 22], ⟨56, false, (138117/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [40, 55, 59, 35, 27, 56, 54], ⟨579, true, (11909/125000)⟩⟩]
def state28 : List Endpoint := [⟨579, true, (11909/125000)⟩, ⟨56, false, (138117/250000)⟩, ⟨236, true, (26249/200000)⟩, ⟨357, true, (57217/250000)⟩, ⟨369, false, (207041/500000)⟩, ⟨36, true, (54351/500000)⟩, ⟨179, true, (130501/1000000)⟩, ⟨568, true, (230029/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [37, 53, 6, 54, 65, 22, 63], ⟨347, true, (214947/1000000)⟩⟩, ⟨.polynomial 0, [60, 19], ⟨35, true, (176009/250000)⟩⟩, ⟨.polynomial 45, [20, 19], ⟨58, true, (11137/15625)⟩⟩, ⟨.polynomial 46, [20, 56], ⟨89, true, (350791/500000)⟩⟩, ⟨.polynomial 47, [55, 78, 7], ⟨37, false, (554627/1000000)⟩⟩, ⟨.polynomial 48, [10, 31, 66], ⟨13, true, (352491/1000000)⟩⟩, ⟨.polynomial 49, [11, 25, 65], ⟨37, true, (305029/1000000)⟩⟩, ⟨.polynomial 50, [82, 79, 15], ⟨48, true, (13279/40000)⟩⟩]
def state29 : List Endpoint := [⟨48, true, (13279/40000)⟩, ⟨37, true, (305029/1000000)⟩, ⟨13, true, (352491/1000000)⟩, ⟨37, false, (554627/1000000)⟩, ⟨89, true, (350791/500000)⟩, ⟨58, true, (11137/15625)⟩, ⟨35, true, (176009/250000)⟩, ⟨347, true, (214947/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 51, [27, 18, 61], ⟨69, true, (308019/1000000)⟩⟩, ⟨.polynomial 52, [11, 77, 68], ⟨237, true, (63449/200000)⟩⟩, ⟨.polynomial 53, [70, 33, 16], ⟨139, true, (194803/500000)⟩⟩, ⟨.polynomial 54, [65, 17, 64], ⟨169, true, (316501/1000000)⟩⟩, ⟨.polynomial 5, [10, 84, 42, 28, 59], ⟨36, true, (1699/15625)⟩⟩, ⟨.polynomial 6, [6, 37, 89, 87, 64], ⟨79, true, (27931/250000)⟩⟩, ⟨.polynomial 64, [91, 39, 12, 85, 57], ⟨38, true, (99331/1000000)⟩⟩, ⟨.polynomial 8, [0, 78, 91, 79, 67], ⟨389, true, (21167/200000)⟩⟩]
def state30 : List Endpoint := [⟨389, true, (21167/200000)⟩, ⟨38, true, (99331/1000000)⟩, ⟨79, true, (27931/250000)⟩, ⟨36, true, (1699/15625)⟩, ⟨169, true, (316501/1000000)⟩, ⟨139, true, (194803/500000)⟩, ⟨237, true, (63449/200000)⟩, ⟨69, true, (308019/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 11, [14, 73, 40, 82, 65], ⟨359, true, (57241/500000)⟩⟩, ⟨.polynomial 12, [14, 74, 41, 75, 66], ⟨589, true, (5541/50000)⟩⟩, ⟨.polynomial 14, [5, 6, 9, 79, 22], ⟨16, true, (15229/100000)⟩⟩, ⟨.polynomial 15, [4, 77, 16, 83, 67], ⟨358, true, (1003/10000)⟩⟩, ⟨.polynomial 57, [12, 2, 16, 78, 67], ⟨489, true, (58207/500000)⟩⟩, ⟨.polynomial 58, [94, 3, 17, 76, 60], ⟨59, true, (109497/1000000)⟩⟩, ⟨.polynomial 59, [81, 0, 75, 20, 42, 96, 23], ⟨379, true, (41651/250000)⟩⟩, ⟨.polynomial 60, [40, 1, 32, 97, 76, 20, 24], ⟨789, true, (88541/500000)⟩⟩]
def state31 : List Endpoint := [⟨789, true, (88541/500000)⟩, ⟨379, true, (41651/250000)⟩, ⟨59, true, (109497/1000000)⟩, ⟨489, true, (58207/500000)⟩, ⟨358, true, (1003/10000)⟩, ⟨16, true, (15229/100000)⟩, ⟨589, true, (5541/50000)⟩, ⟨359, true, (57241/500000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨789, true, (88541/500000)⟩, ⟨379, true, (41651/250000)⟩, ⟨59, true, (109497/1000000)⟩, ⟨489, true, (58207/500000)⟩, ⟨358, true, (1003/10000)⟩, ⟨16, true, (15229/100000)⟩, ⟨589, true, (5541/50000)⟩, ⟨359, true, (57241/500000)⟩, ⟨389, true, (21167/200000)⟩, ⟨38, true, (99331/1000000)⟩, ⟨79, true, (27931/250000)⟩, ⟨36, true, (1699/15625)⟩, ⟨169, true, (316501/1000000)⟩, ⟨139, true, (194803/500000)⟩, ⟨237, true, (63449/200000)⟩, ⟨69, true, (308019/1000000)⟩, ⟨48, true, (13279/40000)⟩, ⟨13, true, (352491/1000000)⟩, ⟨37, false, (554627/1000000)⟩, ⟨89, true, (350791/500000)⟩, ⟨58, true, (11137/15625)⟩, ⟨35, true, (176009/250000)⟩, ⟨347, true, (214947/1000000)⟩, ⟨579, true, (11909/125000)⟩, ⟨56, false, (138117/250000)⟩, ⟨357, true, (57217/250000)⟩, ⟨156, true, (7627/25000)⟩, ⟨146, true, (306451/1000000)⟩, ⟨247, true, (306451/1000000)⟩, ⟨169, false, (250633/500000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 36, 37, 38, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 20, [56, 63, 27, 9, 52, 16, 37], ⟨346, true, (5507/40000)⟩⟩, ⟨.polynomial 21, [54, 64, 27, 10, 53, 21, 38], ⟨356, true, (93643/500000)⟩⟩, ⟨.polynomial 22, [54, 21, 14, 11, 15, 65, 39], ⟨369, true, (176521/1000000)⟩⟩, ⟨.polynomial 61, [47, 20, 13, 55, 18, 54, 34], ⟨67, true, (104083/1000000)⟩⟩, ⟨.polynomial 25, [64, 55, 63, 60, 32, 56, 37], ⟨467, true, (6023/50000)⟩⟩, ⟨.polynomial 62, [22, 28, 18, 70, 69, 30, 46], ⟨157, true, (108539/1000000)⟩⟩, ⟨.polynomial 28, [27, 50, 13, 2, 8, 56, 47], ⟨567, true, (52169/500000)⟩⟩, ⟨.polynomial 29, [16, 51, 15, 3, 26, 57, 48], ⟨678, true, (101867/1000000)⟩⟩]
def state32 : List Endpoint := [⟨678, true, (101867/1000000)⟩, ⟨567, true, (52169/500000)⟩, ⟨157, true, (108539/1000000)⟩, ⟨467, true, (6023/50000)⟩, ⟨67, true, (104083/1000000)⟩, ⟨369, true, (176521/1000000)⟩, ⟨356, true, (93643/500000)⟩, ⟨346, true, (5507/40000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 33, [19, 4, 58], ⟨37, true, (305819/1000000)⟩⟩, ⟨.polynomial 37, [74, 5, 2], ⟨56, true, (301421/1000000)⟩⟩, ⟨.polynomial 40, [6, 20, 54], ⟨69, true, (308807/1000000)⟩⟩, ⟨.polynomial 43, [58, 6, 56], ⟨146, true, (15323/50000)⟩⟩, ⟨.polynomial 44, [6, 5, 57], ⟨156, true, (305877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [55, 38, 78, 4, 22, 51], ⟨78, false, (544087/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [56, 39, 79, 5, 81, 16], ⟨79, true, (111841/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [33, 65, 11, 26, 34, 23, 15], ⟨689, true, (109849/500000)⟩⟩]
def state33 : List Endpoint := [⟨689, true, (109849/500000)⟩, ⟨79, true, (111841/1000000)⟩, ⟨78, false, (544087/1000000)⟩, ⟨156, true, (305877/1000000)⟩, ⟨146, true, (15323/50000)⟩, ⟨69, true, (308807/1000000)⟩, ⟨56, true, (301421/1000000)⟩, ⟨37, true, (305819/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [57, 13, 5, 27, 32, 71, 19], ⟨468, true, (36573/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [58, 14, 6, 28, 37, 21, 23], ⟨568, true, (28809/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [42, 11, 14, 83, 82, 64, 30], ⟨179, true, (130623/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [57, 1, 82, 9, 40, 28], ⟨36, true, (5443/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [58, 2, 83, 10, 61, 27, 28], ⟨369, false, (41309/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [57, 65, 6, 17, 42, 19, 28], ⟨357, true, (229059/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 14, 85, 18, 90, 36, 84], ⟨236, true, (131329/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [58, 7, 12, 86, 61, 25], ⟨56, false, (276089/500000)⟩⟩]
def state34 : List Endpoint := [⟨56, false, (276089/500000)⟩, ⟨236, true, (131329/1000000)⟩, ⟨357, true, (229059/1000000)⟩, ⟨369, false, (41309/100000)⟩, ⟨36, true, (5443/50000)⟩, ⟨179, true, (130623/1000000)⟩, ⟨568, true, (28809/125000)⟩, ⟨468, true, (36573/250000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [56, 71, 75, 46, 31, 72, 70], ⟨579, true, (95279/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [54, 69, 6, 70, 81, 24, 79], ⟨347, true, (215039/1000000)⟩⟩, ⟨.polynomial 0, [76, 19], ⟨35, true, (176047/250000)⟩⟩, ⟨.polynomial 45, [20, 19], ⟨58, true, (142611/200000)⟩⟩, ⟨.polynomial 46, [20, 72], ⟨89, true, (701717/1000000)⟩⟩, ⟨.polynomial 47, [71, 94, 7], ⟨37, false, (138609/250000)⟩⟩, ⟨.polynomial 48, [10, 35, 82], ⟨13, true, (7083/20000)⟩⟩, ⟨.polynomial 49, [11, 27, 81], ⟨37, true, (305943/1000000)⟩⟩]
def state35 : List Endpoint := [⟨37, true, (305943/1000000)⟩, ⟨13, true, (7083/20000)⟩, ⟨37, false, (138609/250000)⟩, ⟨89, true, (701717/1000000)⟩, ⟨58, true, (142611/200000)⟩, ⟨35, true, (176047/250000)⟩, ⟨347, true, (215039/1000000)⟩, ⟨579, true, (95279/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨37, true, (305943/1000000)⟩, ⟨13, true, (7083/20000)⟩, ⟨37, false, (138609/250000)⟩, ⟨89, true, (701717/1000000)⟩, ⟨58, true, (142611/200000)⟩, ⟨35, true, (176047/250000)⟩, ⟨347, true, (215039/1000000)⟩, ⟨579, true, (95279/1000000)⟩, ⟨56, false, (276089/500000)⟩, ⟨236, true, (131329/1000000)⟩, ⟨357, true, (229059/1000000)⟩, ⟨369, false, (41309/100000)⟩, ⟨179, true, (130623/1000000)⟩, ⟨468, true, (36573/250000)⟩, ⟨689, true, (109849/500000)⟩, ⟨79, true, (111841/1000000)⟩, ⟨156, true, (305877/1000000)⟩, ⟨146, true, (15323/50000)⟩, ⟨56, true, (301421/1000000)⟩, ⟨678, true, (101867/1000000)⟩, ⟨67, true, (104083/1000000)⟩, ⟨369, true, (176521/1000000)⟩, ⟨379, true, (41651/250000)⟩, ⟨59, true, (109497/1000000)⟩, ⟨358, true, (1003/10000)⟩, ⟨38, true, (99331/1000000)⟩, ⟨169, false, (250633/500000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 19, 20, 22, 24, 28, 29, 33, 34, 36, 41, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 50, [61, 58, 13], ⟨48, true, (83073/250000)⟩⟩, ⟨.polynomial 51, [21, 16, 41], ⟨69, true, (77231/250000)⟩⟩, ⟨.polynomial 52, [11, 57, 48], ⟨237, true, (317329/1000000)⟩⟩, ⟨.polynomial 53, [50, 25, 15], ⟨139, true, (390227/1000000)⟩⟩, ⟨.polynomial 54, [45, 16, 44], ⟨169, true, (316623/1000000)⟩⟩, ⟨.polynomial 5, [10, 63, 30, 23, 39], ⟨36, true, (27219/250000)⟩⟩, ⟨.polynomial 6, [6, 29, 68, 66, 44], ⟨79, true, (6991/62500)⟩⟩, ⟨.polynomial 64, [70, 31, 12, 64, 37], ⟨38, true, (621/6250)⟩⟩]
def state36 : List Endpoint := [⟨38, true, (621/6250)⟩, ⟨79, true, (6991/62500)⟩, ⟨36, true, (27219/250000)⟩, ⟨169, true, (316623/1000000)⟩, ⟨139, true, (390227/1000000)⟩, ⟨237, true, (317329/1000000)⟩, ⟨69, true, (77231/250000)⟩, ⟨48, true, (83073/250000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 8, [0, 58, 70, 59, 47], ⟨389, true, (26461/250000)⟩⟩, ⟨.polynomial 11, [14, 53, 32, 62, 45], ⟨359, true, (114511/1000000)⟩⟩, ⟨.polynomial 12, [14, 54, 33, 55, 46], ⟨589, true, (22173/200000)⟩⟩, ⟨.polynomial 14, [5, 6, 9, 59, 22], ⟨16, true, (152999/1000000)⟩⟩, ⟨.polynomial 15, [4, 57, 16, 63, 47], ⟨358, true, (100339/1000000)⟩⟩, ⟨.polynomial 57, [12, 2, 16, 58, 47], ⟨489, true, (23297/200000)⟩⟩, ⟨.polynomial 58, [73, 3, 17, 56, 41], ⟨59, true, (109521/1000000)⟩⟩, ⟨.polynomial 59, [61, 0, 55, 20, 36, 75, 23], ⟨379, true, (83389/500000)⟩⟩]
def state37 : List Endpoint := [⟨379, true, (83389/500000)⟩, ⟨59, true, (109521/1000000)⟩, ⟨489, true, (23297/200000)⟩, ⟨358, true, (100339/1000000)⟩, ⟨16, true, (152999/1000000)⟩, ⟨589, true, (22173/200000)⟩, ⟨359, true, (114511/1000000)⟩, ⟨389, true, (26461/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 60, [35, 1, 30, 76, 56, 20, 24], ⟨789, true, (88651/500000)⟩⟩, ⟨.polynomial 20, [69, 75, 34, 9, 65, 16, 50], ⟨346, true, (137727/1000000)⟩⟩, ⟨.polynomial 21, [67, 76, 34, 10, 66, 22, 51], ⟨356, true, (93719/500000)⟩⟩, ⟨.polynomial 22, [67, 22, 14, 11, 15, 77, 52], ⟨369, true, (176643/1000000)⟩⟩, ⟨.polynomial 61, [60, 21, 13, 68, 18, 67, 48], ⟨67, true, (104447/1000000)⟩⟩, ⟨.polynomial 62, [22, 28, 17, 81, 80, 31, 58], ⟨157, true, (5441/50000)⟩⟩, ⟨.polynomial 28, [27, 62, 12, 1, 7, 68, 59], ⟨567, true, (104411/1000000)⟩⟩, ⟨.polynomial 29, [15, 63, 14, 2, 26, 69, 60], ⟨678, true, (25483/250000)⟩⟩]
def state38 : List Endpoint := [⟨678, true, (25483/250000)⟩, ⟨567, true, (104411/1000000)⟩, ⟨157, true, (5441/50000)⟩, ⟨67, true, (104447/1000000)⟩, ⟨369, true, (176643/1000000)⟩, ⟨356, true, (93719/500000)⟩, ⟨346, true, (137727/1000000)⟩, ⟨789, true, (88651/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 33, [18, 3, 70], ⟨37, true, (306323/1000000)⟩⟩, ⟨.polynomial 37, [85, 4, 2], ⟨56, true, (150929/500000)⟩⟩, ⟨.polynomial 40, [5, 19, 66], ⟨69, true, (309303/1000000)⟩⟩, ⟨.polynomial 44, [5, 4, 68], ⟨156, true, (306231/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [66, 38, 88, 3, 20, 62], ⟨78, false, (543893/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [67, 39, 89, 4, 91, 14], ⟨79, true, (13989/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [32, 76, 9, 24, 33, 21, 13], ⟨689, true, (109913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [68, 11, 4, 25, 30, 82, 17], ⟨468, true, (146407/1000000)⟩⟩]
def state39 : List Endpoint := [⟨468, true, (146407/1000000)⟩, ⟨689, true, (109913/500000)⟩, ⟨79, true, (13989/125000)⟩, ⟨78, false, (543893/1000000)⟩, ⟨156, true, (306231/1000000)⟩, ⟨69, true, (309303/1000000)⟩, ⟨56, true, (150929/500000)⟩, ⟨37, true, (306323/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [69, 12, 5, 26, 36, 19, 21], ⟨568, true, (115327/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [41, 10, 12, 93, 92, 75, 28], ⟨179, true, (130663/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [68, 1, 92, 8, 39, 26], ⟨36, true, (13617/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [69, 2, 93, 9, 72, 25, 26], ⟨369, false, (412613/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [68, 76, 6, 15, 41, 17, 26], ⟨357, true, (229143/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 13, 95, 16, 100, 34, 94], ⟨236, true, (131357/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [69, 7, 11, 96, 72, 23], ⟨56, false, (34503/62500)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [68, 82, 86, 45, 29, 83, 81], ⟨579, true, (47641/500000)⟩⟩]
def state40 : List Endpoint := [⟨579, true, (47641/500000)⟩, ⟨56, false, (34503/62500)⟩, ⟨236, true, (131357/1000000)⟩, ⟨357, true, (229143/1000000)⟩, ⟨369, false, (412613/1000000)⟩, ⟨36, true, (13617/125000)⟩, ⟨179, true, (130663/1000000)⟩, ⟨568, true, (115327/500000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨579, true, (47641/500000)⟩, ⟨56, false, (34503/62500)⟩, ⟨236, true, (131357/1000000)⟩, ⟨357, true, (229143/1000000)⟩, ⟨369, false, (412613/1000000)⟩, ⟨36, true, (13617/125000)⟩, ⟨179, true, (130663/1000000)⟩, ⟨468, true, (146407/1000000)⟩, ⟨689, true, (109913/500000)⟩, ⟨79, true, (13989/125000)⟩, ⟨156, true, (306231/1000000)⟩, ⟨56, true, (150929/500000)⟩, ⟨678, true, (25483/250000)⟩, ⟨567, true, (104411/1000000)⟩, ⟨67, true, (104447/1000000)⟩, ⟨369, true, (176643/1000000)⟩, ⟨346, true, (137727/1000000)⟩, ⟨379, true, (83389/500000)⟩, ⟨59, true, (109521/1000000)⟩, ⟨358, true, (100339/1000000)⟩, ⟨16, true, (152999/1000000)⟩, ⟨38, true, (621/6250)⟩, ⟨169, false, (250633/500000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 19, 20, 22, 24, 25, 27, 28, 32, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(1,6,9), 7, 3,4, false⟩, [22, 36, 6, 37, 48, 16, 46], ⟨347, true, (215071/1000000)⟩⟩, ⟨.polynomial 0, [43, 14], ⟨35, true, (704261/1000000)⟩⟩, ⟨.polynomial 45, [15, 14], ⟨58, true, (713193/1000000)⟩⟩, ⟨.polynomial 46, [15, 39], ⟨89, true, (350891/500000)⟩⟩, ⟨.polynomial 47, [38, 60, 7], ⟨37, false, (34647/62500)⟩⟩, ⟨.polynomial 48, [10, 25, 49], ⟨13, true, (70987/200000)⟩⟩, ⟨.polynomial 49, [11, 20, 48], ⟨37, true, (306383/1000000)⟩⟩, ⟨.polynomial 50, [64, 61, 14], ⟨48, true, (332407/1000000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (332407/1000000)⟩, ⟨37, true, (306383/1000000)⟩, ⟨13, true, (70987/200000)⟩, ⟨37, false, (34647/62500)⟩, ⟨89, true, (350891/500000)⟩, ⟨58, true, (713193/1000000)⟩, ⟨35, true, (704261/1000000)⟩, ⟨347, true, (215071/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 51, [22, 17, 44], ⟨69, true, (309359/1000000)⟩⟩, ⟨.polynomial 52, [11, 60, 51], ⟨237, true, (317357/1000000)⟩⟩, ⟨.polynomial 53, [53, 27, 16], ⟨139, true, (390441/1000000)⟩⟩, ⟨.polynomial 54, [48, 17, 47], ⟨169, true, (316663/1000000)⟩⟩, ⟨.polynomial 5, [10, 66, 33, 23, 42], ⟨36, true, (6809/62500)⟩⟩, ⟨.polynomial 6, [6, 31, 71, 69, 47], ⟨79, true, (1399/12500)⟩⟩, ⟨.polynomial 64, [73, 33, 12, 67, 40], ⟨38, true, (49687/500000)⟩⟩, ⟨.polynomial 8, [0, 61, 73, 62, 50], ⟨389, true, (13231/125000)⟩⟩]
def state42 : List Endpoint := [⟨389, true, (13231/125000)⟩, ⟨38, true, (49687/500000)⟩, ⟨79, true, (1399/12500)⟩, ⟨36, true, (6809/62500)⟩, ⟨169, true, (316663/1000000)⟩, ⟨139, true, (390441/1000000)⟩, ⟨237, true, (317357/1000000)⟩, ⟨69, true, (309359/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 11, [14, 56, 34, 65, 48], ⟨359, true, (4581/40000)⟩⟩, ⟨.polynomial 12, [14, 57, 35, 58, 49], ⟨589, true, (110887/1000000)⟩⟩, ⟨.polynomial 14, [5, 6, 9, 62, 22], ⟨16, true, (153337/1000000)⟩⟩, ⟨.polynomial 15, [4, 60, 16, 66, 50], ⟨358, true, (50179/500000)⟩⟩, ⟨.polynomial 57, [12, 2, 16, 61, 50], ⟨489, true, (23303/200000)⟩⟩, ⟨.polynomial 58, [76, 3, 17, 59, 44], ⟨59, true, (109533/1000000)⟩⟩, ⟨.polynomial 59, [64, 0, 58, 20, 37, 78, 23], ⟨379, true, (41713/250000)⟩⟩, ⟨.polynomial 60, [35, 1, 31, 79, 59, 20, 24], ⟨789, true, (44351/250000)⟩⟩]
def state43 : List Endpoint := [⟨789, true, (44351/250000)⟩, ⟨379, true, (41713/250000)⟩, ⟨59, true, (109533/1000000)⟩, ⟨489, true, (23303/200000)⟩, ⟨358, true, (50179/500000)⟩, ⟨16, true, (153337/1000000)⟩, ⟨589, true, (110887/1000000)⟩, ⟨359, true, (4581/40000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 21, [69, 78, 34, 9, 68, 21, 53], ⟨356, true, (46877/250000)⟩⟩, ⟨.polynomial 22, [69, 21, 13, 10, 14, 79, 54], ⟨369, true, (176689/1000000)⟩⟩, ⟨.polynomial 61, [62, 20, 12, 70, 17, 69, 50], ⟨67, true, (5231/50000)⟩⟩, ⟨.polynomial 62, [21, 27, 16, 83, 82, 30, 60], ⟨157, true, (6809/62500)⟩⟩, ⟨.polynomial 28, [26, 64, 11, 1, 6, 70, 61], ⟨567, true, (20889/200000)⟩⟩, ⟨.polynomial 29, [14, 65, 13, 2, 25, 71, 62], ⟨678, true, (101963/1000000)⟩⟩, ⟨.polynomial 33, [17, 3, 72], ⟨37, true, (76641/250000)⟩⟩, ⟨.polynomial 37, [87, 4, 2], ⟨56, true, (60413/200000)⟩⟩]
def state44 : List Endpoint := [⟨56, true, (60413/200000)⟩, ⟨37, true, (76641/250000)⟩, ⟨678, true, (101963/1000000)⟩, ⟨567, true, (20889/200000)⟩, ⟨157, true, (6809/62500)⟩, ⟨67, true, (5231/50000)⟩, ⟨369, true, (176689/1000000)⟩, ⟨356, true, (46877/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 40, [5, 18, 68], ⟨69, true, (15477/50000)⟩⟩, ⟨.polynomial 44, [5, 4, 70], ⟨156, true, (306389/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [68, 37, 90, 3, 19, 64], ⟨78, false, (543807/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [69, 38, 91, 4, 93, 13], ⟨79, true, (55973/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [31, 78, 9, 23, 32, 20, 12], ⟨689, true, (109943/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [70, 11, 4, 24, 29, 84, 16], ⟨468, true, (2929/20000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [71, 12, 5, 25, 35, 18, 20], ⟨568, true, (230733/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [40, 10, 12, 95, 94, 77, 27], ⟨179, true, (130679/1000000)⟩⟩]
def state45 : List Endpoint := [⟨179, true, (130679/1000000)⟩, ⟨568, true, (230733/1000000)⟩, ⟨468, true, (2929/20000)⟩, ⟨689, true, (109943/500000)⟩, ⟨79, true, (55973/500000)⟩, ⟨78, false, (543807/1000000)⟩, ⟨156, true, (306389/1000000)⟩, ⟨69, true, (15477/50000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨179, true, (130679/1000000)⟩, ⟨568, true, (230733/1000000)⟩, ⟨468, true, (2929/20000)⟩, ⟨689, true, (109943/500000)⟩, ⟨79, true, (55973/500000)⟩, ⟨78, false, (543807/1000000)⟩, ⟨156, true, (306389/1000000)⟩, ⟨69, true, (15477/50000)⟩, ⟨56, true, (60413/200000)⟩, ⟨678, true, (101963/1000000)⟩, ⟨567, true, (20889/200000)⟩, ⟨67, true, (5231/50000)⟩, ⟨369, true, (176689/1000000)⟩, ⟨356, true, (46877/250000)⟩, ⟨379, true, (41713/250000)⟩, ⟨59, true, (109533/1000000)⟩, ⟨358, true, (50179/500000)⟩, ⟨16, true, (153337/1000000)⟩, ⟨359, true, (4581/40000)⟩, ⟨389, true, (13231/125000)⟩, ⟨38, true, (49687/500000)⟩, ⟨237, true, (317357/1000000)⟩, ⟨35, true, (704261/1000000)⟩, ⟨347, true, (215071/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23, 24, 25, 30, 38, 39, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [31, 1, 54, 8, 22, 20], ⟨36, true, (27243/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [32, 2, 55, 9, 35, 19, 20], ⟨369, false, (206193/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [31, 39, 6, 13, 24, 15, 20], ⟨357, true, (229183/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 12, 57, 14, 62, 24, 56], ⟨236, true, (16421/125000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [32, 7, 11, 58, 35, 19], ⟨56, false, (551987/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [31, 45, 49, 28, 23, 46, 44], ⟨579, true, (95283/1000000)⟩⟩, ⟨.polynomial 0, [49, 16], ⟨35, true, (140859/200000)⟩⟩, ⟨.polynomial 45, [17, 16], ⟨58, true, (356629/500000)⟩⟩]
def state46 : List Endpoint := [⟨58, true, (356629/500000)⟩, ⟨35, true, (140859/200000)⟩, ⟨579, true, (95283/1000000)⟩, ⟨56, false, (551987/1000000)⟩, ⟨236, true, (16421/125000)⟩, ⟨357, true, (229183/1000000)⟩, ⟨369, false, (206193/500000)⟩, ⟨36, true, (27243/250000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 46, [17, 45], ⟨89, true, (701813/1000000)⟩⟩, ⟨.polynomial 47, [44, 65, 6], ⟨37, false, (69289/125000)⟩⟩, ⟨.polynomial 48, [9, 27, 55], ⟨13, true, (355309/1000000)⟩⟩, ⟨.polynomial 49, [10, 22, 54], ⟨37, true, (9581/31250)⟩⟩, ⟨.polynomial 50, [69, 66, 14], ⟨48, true, (6649/20000)⟩⟩, ⟨.polynomial 51, [24, 17, 50], ⟨69, true, (154783/500000)⟩⟩, ⟨.polynomial 52, [10, 65, 57], ⟨237, true, (39671/125000)⟩⟩, ⟨.polynomial 53, [59, 29, 15], ⟨139, true, (390531/1000000)⟩⟩]
def state47 : List Endpoint := [⟨139, true, (390531/1000000)⟩, ⟨237, true, (39671/125000)⟩, ⟨69, true, (154783/500000)⟩, ⟨48, true, (6649/20000)⟩, ⟨37, true, (9581/31250)⟩, ⟨13, true, (355309/1000000)⟩, ⟨37, false, (69289/125000)⟩, ⟨89, true, (701813/1000000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 54, [54, 16, 53], ⟨169, true, (316679/1000000)⟩⟩, ⟨.polynomial 5, [10, 71, 37, 25, 48], ⟨36, true, (6811/62500)⟩⟩, ⟨.polynomial 6, [6, 33, 76, 74, 53], ⟨79, true, (2239/20000)⟩⟩, ⟨.polynomial 64, [78, 35, 12, 72, 46], ⟨38, true, (99381/1000000)⟩⟩, ⟨.polynomial 8, [0, 67, 78, 68, 56], ⟨389, true, (2117/20000)⟩⟩, ⟨.polynomial 11, [14, 62, 36, 70, 54], ⟨359, true, (28633/250000)⟩⟩, ⟨.polynomial 12, [14, 63, 37, 64, 55], ⟨589, true, (110897/1000000)⟩⟩, ⟨.polynomial 14, [5, 6, 9, 68, 21], ⟨16, true, (153497/1000000)⟩⟩]
def state48 : List Endpoint := [⟨16, true, (153497/1000000)⟩, ⟨589, true, (110897/1000000)⟩, ⟨359, true, (28633/250000)⟩, ⟨389, true, (2117/20000)⟩, ⟨38, true, (99381/1000000)⟩, ⟨79, true, (2239/20000)⟩, ⟨36, true, (6811/62500)⟩, ⟨169, true, (316679/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 15, [4, 66, 16, 72, 56], ⟨358, true, (100367/1000000)⟩⟩, ⟨.polynomial 57, [12, 2, 16, 67, 56], ⟨489, true, (7283/62500)⟩⟩, ⟨.polynomial 58, [81, 3, 17, 65, 50], ⟨59, true, (109539/1000000)⟩⟩, ⟨.polynomial 59, [70, 0, 64, 20, 39, 83, 22], ⟨379, true, (33377/200000)⟩⟩, ⟨.polynomial 60, [37, 1, 31, 84, 65, 20, 23], ⟨789, true, (44363/250000)⟩⟩, ⟨.polynomial 21, [75, 83, 35, 9, 74, 21, 59], ⟨356, true, (187539/1000000)⟩⟩, ⟨.polynomial 22, [75, 21, 13, 10, 14, 84, 60], ⟨369, true, (176709/1000000)⟩⟩, ⟨.polynomial 61, [68, 20, 12, 76, 17, 75, 56], ⟨67, true, (52351/500000)⟩⟩]
def state49 : List Endpoint := [⟨67, true, (52351/500000)⟩, ⟨369, true, (176709/1000000)⟩, ⟨356, true, (187539/1000000)⟩, ⟨789, true, (44363/250000)⟩, ⟨379, true, (33377/200000)⟩, ⟨59, true, (109539/1000000)⟩, ⟨489, true, (7283/62500)⟩, ⟨358, true, (100367/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 62, [21, 26, 16, 88, 87, 29, 66], ⟨157, true, (109001/1000000)⟩⟩, ⟨.polynomial 28, [26, 70, 11, 1, 6, 76, 67], ⟨567, true, (52231/500000)⟩⟩, ⟨.polynomial 29, [14, 71, 13, 2, 25, 77, 68], ⟨678, true, (50989/500000)⟩⟩, ⟨.polynomial 33, [17, 3, 78], ⟨37, true, (153339/500000)⟩⟩, ⟨.polynomial 37, [92, 4, 2], ⟨56, true, (75541/250000)⟩⟩, ⟨.polynomial 40, [5, 18, 74], ⟨69, true, (77413/250000)⟩⟩, ⟨.polynomial 44, [5, 4, 76], ⟨156, true, (306463/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [74, 36, 95, 3, 19, 70], ⟨78, false, (543767/1000000)⟩⟩]
def state50 : List Endpoint := [⟨78, false, (543767/1000000)⟩, ⟨156, true, (306463/1000000)⟩, ⟨69, true, (77413/250000)⟩, ⟨56, true, (75541/250000)⟩, ⟨37, true, (153339/500000)⟩, ⟨678, true, (50989/500000)⟩, ⟨567, true, (52231/500000)⟩, ⟨157, true, (109001/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨78, false, (543767/1000000)⟩, ⟨156, true, (306463/1000000)⟩, ⟨69, true, (77413/250000)⟩, ⟨56, true, (75541/250000)⟩, ⟨37, true, (153339/500000)⟩, ⟨678, true, (50989/500000)⟩, ⟨567, true, (52231/500000)⟩, ⟨67, true, (52351/500000)⟩, ⟨369, true, (176709/1000000)⟩, ⟨356, true, (187539/1000000)⟩, ⟨789, true, (44363/250000)⟩, ⟨379, true, (33377/200000)⟩, ⟨59, true, (109539/1000000)⟩, ⟨489, true, (7283/62500)⟩, ⟨358, true, (100367/1000000)⟩, ⟨16, true, (153497/1000000)⟩, ⟨589, true, (110897/1000000)⟩, ⟨359, true, (28633/250000)⟩, ⟨389, true, (2117/20000)⟩, ⟨38, true, (99381/1000000)⟩, ⟨36, true, (6811/62500)⟩, ⟨169, true, (316679/1000000)⟩, ⟨237, true, (39671/125000)⟩, ⟨48, true, (6649/20000)⟩, ⟨37, false, (69289/125000)⟩, ⟨89, true, (701813/1000000)⟩, ⟨58, true, (356629/500000)⟩, ⟨35, true, (140859/200000)⟩, ⟨56, false, (551987/1000000)⟩, ⟨357, true, (229183/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 30, 31, 32, 33, 35, 37, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [40, 29, 60, 4, 62, 12], ⟨79, true, (111963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [25, 48, 8, 21, 26, 19, 11], ⟨689, true, (109957/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [41, 10, 4, 22, 25, 54, 15], ⟨468, true, (146467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [42, 11, 5, 23, 29, 17, 19], ⟨568, true, (230769/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [32, 10, 11, 64, 63, 48, 25], ⟨179, true, (26137/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [41, 1, 63, 8, 32, 24], ⟨36, true, (108989/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [42, 2, 64, 9, 45, 23, 24], ⟨369, false, (206139/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [41, 49, 6, 14, 34, 16, 24], ⟨357, true, (114601/500000)⟩⟩]
def state51 : List Endpoint := [⟨357, true, (114601/500000)⟩, ⟨369, false, (206139/500000)⟩, ⟨36, true, (108989/1000000)⟩, ⟨179, true, (26137/200000)⟩, ⟨568, true, (230769/1000000)⟩, ⟨468, true, (146467/1000000)⟩, ⟨689, true, (109957/500000)⟩, ⟨79, true, (111963/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [8, 13, 66, 15, 71, 30, 65], ⟨236, true, (131373/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,9), 6, 0,5, false⟩, [42, 7, 11, 67, 45, 21], ⟨56, false, (275979/500000)⟩⟩, ⟨.polynomial 0, [57, 16], ⟨35, true, (88039/125000)⟩⟩, ⟨.polynomial 45, [17, 16], ⟨58, true, (71329/100000)⟩⟩, ⟨.polynomial 46, [17, 54], ⟨89, true, (175457/250000)⟩⟩, ⟨.polynomial 48, [7, 28, 62], ⟨13, true, (177743/500000)⟩⟩, ⟨.polynomial 49, [8, 21, 61], ⟨37, true, (306691/1000000)⟩⟩, ⟨.polynomial 50, [76, 73, 12], ⟨48, true, (332467/1000000)⟩⟩]
def state52 : List Endpoint := [⟨48, true, (332467/1000000)⟩, ⟨37, true, (306691/1000000)⟩, ⟨13, true, (177743/500000)⟩, ⟨89, true, (175457/250000)⟩, ⟨58, true, (71329/100000)⟩, ⟨35, true, (88039/125000)⟩, ⟨56, false, (275979/500000)⟩, ⟨236, true, (131373/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 51, [23, 15, 58], ⟨69, true, (61933/200000)⟩⟩, ⟨.polynomial 52, [8, 72, 64], ⟨237, true, (317373/1000000)⟩⟩, ⟨.polynomial 53, [66, 29, 13], ⟨139, true, (39057/100000)⟩⟩, ⟨.polynomial 54, [62, 14, 61], ⟨169, true, (63337/200000)⟩⟩, ⟨.polynomial 5, [9, 78, 39, 23, 56], ⟨36, true, (108991/1000000)⟩⟩, ⟨.polynomial 6, [6, 33, 83, 81, 61], ⟨79, true, (27991/250000)⟩⟩, ⟨.polynomial 64, [85, 36, 11, 79, 54], ⟨38, true, (12423/125000)⟩⟩, ⟨.polynomial 11, [12, 68, 35, 76, 61], ⟨359, true, (22907/200000)⟩⟩]
def state53 : List Endpoint := [⟨359, true, (22907/200000)⟩, ⟨38, true, (12423/125000)⟩, ⟨79, true, (27991/250000)⟩, ⟨36, true, (108991/1000000)⟩, ⟨169, true, (63337/200000)⟩, ⟨139, true, (39057/100000)⟩, ⟨237, true, (317373/1000000)⟩, ⟨69, true, (61933/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨359, true, (22907/200000)⟩, ⟨38, true, (12423/125000)⟩, ⟨79, true, (27991/250000)⟩, ⟨36, true, (108991/1000000)⟩, ⟨169, true, (63337/200000)⟩, ⟨139, true, (39057/100000)⟩, ⟨237, true, (317373/1000000)⟩, ⟨69, true, (61933/200000)⟩, ⟨48, true, (332467/1000000)⟩, ⟨13, true, (177743/500000)⟩, ⟨89, true, (175457/250000)⟩, ⟨58, true, (71329/100000)⟩, ⟨35, true, (88039/125000)⟩, ⟨56, false, (275979/500000)⟩, ⟨357, true, (114601/500000)⟩, ⟨369, false, (206139/500000)⟩, ⟨156, true, (306463/1000000)⟩, ⟨369, true, (176709/1000000)⟩, ⟨59, true, (109539/1000000)⟩, ⟨389, true, (2117/20000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (189/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 16, 17, 25, 32, 36, 42, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 12, [11, 34, 18, 35, 27], ⟨589, true, (110903/1000000)⟩⟩, ⟨.polynomial 14, [4, 5, 8, 39, 16], ⟨16, true, (38393/250000)⟩⟩, ⟨.polynomial 15, [3, 37, 13, 43, 28], ⟨358, true, (100371/1000000)⟩⟩, ⟨.polynomial 57, [11, 2, 13, 38, 28], ⟨489, true, (58267/500000)⟩⟩, ⟨.polynomial 58, [51, 3, 14, 37, 24], ⟨59, true, (54771/500000)⟩⟩, ⟨.polynomial 59, [41, 0, 36, 17, 22, 53, 18], ⟨379, true, (166901/1000000)⟩⟩, ⟨.polynomial 21, [45, 52, 22, 7, 44, 17, 30], ⟨356, true, (93777/500000)⟩⟩, ⟨.polynomial 22, [45, 17, 11, 8, 12, 53, 31], ⟨369, true, (176717/1000000)⟩⟩]
def state54 : List Endpoint := [⟨369, true, (176717/1000000)⟩, ⟨356, true, (93777/500000)⟩, ⟨379, true, (166901/1000000)⟩, ⟨59, true, (54771/500000)⟩, ⟨489, true, (58267/500000)⟩, ⟨358, true, (100371/1000000)⟩, ⟨16, true, (38393/250000)⟩, ⟨589, true, (110903/1000000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 61, [39, 17, 10, 46, 15, 45, 29], ⟨67, true, (104741/1000000)⟩⟩, ⟨.polynomial 28, [21, 40, 9, 0, 4, 45, 37], ⟨567, true, (10447/100000)⟩⟩, ⟨.polynomial 29, [11, 41, 29, 1, 20, 46, 38], ⟨678, true, (20397/200000)⟩⟩, ⟨.polynomial 33, [14, 2, 47], ⟨37, true, (76683/250000)⟩⟩, ⟨.polynomial 37, [60, 3, 2], ⟨56, true, (302211/1000000)⟩⟩, ⟨.polynomial 40, [4, 15, 44], ⟨69, true, (61941/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [43, 28, 62, 2, 15, 39], ⟨78, false, (543747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [44, 29, 63, 3, 65, 10], ⟨79, true, (111971/1000000)⟩⟩]
def state55 : List Endpoint := [⟨79, true, (111971/1000000)⟩, ⟨78, false, (543747/1000000)⟩, ⟨69, true, (61941/200000)⟩, ⟨56, true, (302211/1000000)⟩, ⟨37, true, (76683/250000)⟩, ⟨678, true, (20397/200000)⟩, ⟨567, true, (10447/100000)⟩, ⟨67, true, (104741/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 4,8, true⟩, [44, 8, 2, 19, 24, 57, 12], ⟨468, true, (73237/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 5,8, true⟩, [45, 9, 3, 20, 28, 14, 16], ⟨568, true, (46157/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [31, 8, 9, 66, 65, 51, 22], ⟨179, true, (2042/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [44, 1, 65, 6, 31, 20], ⟨36, true, (108997/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [45, 2, 66, 7, 48, 20, 39], ⟨369, false, (412227/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [44, 52, 5, 12, 33, 14, 21], ⟨357, true, (229211/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 11, 68, 13, 73, 28, 67], ⟨236, true, (1051/8000)⟩⟩, ⟨.polynomial 0, [59, 13], ⟨35, true, (2201/3125)⟩⟩]
def state56 : List Endpoint := [⟨35, true, (2201/3125)⟩, ⟨236, true, (1051/8000)⟩, ⟨357, true, (229211/1000000)⟩, ⟨369, false, (412227/1000000)⟩, ⟨36, true, (108997/1000000)⟩, ⟨179, true, (2042/15625)⟩, ⟨568, true, (46157/200000)⟩, ⟨468, true, (73237/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 45, [14, 13], ⟨58, true, (142661/200000)⟩⟩, ⟨.polynomial 46, [14, 56], ⟨89, true, (140367/200000)⟩⟩, ⟨.polynomial 48, [6, 24, 64], ⟨13, true, (355569/1000000)⟩⟩, ⟨.polynomial 50, [76, 73, 10], ⟨48, true, (166237/500000)⟩⟩, ⟨.polynomial 51, [19, 12, 59], ⟨69, true, (19357/62500)⟩⟩, ⟨.polynomial 52, [6, 72, 65], ⟨237, true, (2539/8000)⟩⟩, ⟨.polynomial 53, [67, 24, 11], ⟨139, true, (390589/1000000)⟩⟩, ⟨.polynomial 54, [63, 12, 62], ⟨169, true, (19793/62500)⟩⟩]
def state57 : List Endpoint := [⟨169, true, (19793/62500)⟩, ⟨139, true, (390589/1000000)⟩, ⟨237, true, (2539/8000)⟩, ⟨69, true, (19357/62500)⟩, ⟨48, true, (166237/500000)⟩, ⟨13, true, (355569/1000000)⟩, ⟨89, true, (140367/200000)⟩, ⟨58, true, (142661/200000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨169, true, (19793/62500)⟩, ⟨139, true, (390589/1000000)⟩, ⟨237, true, (2539/8000)⟩, ⟨69, true, (19357/62500)⟩, ⟨48, true, (166237/500000)⟩, ⟨13, true, (355569/1000000)⟩, ⟨89, true, (140367/200000)⟩, ⟨58, true, (142661/200000)⟩, ⟨35, true, (2201/3125)⟩, ⟨236, true, (1051/8000)⟩, ⟨357, true, (229211/1000000)⟩, ⟨369, false, (412227/1000000)⟩, ⟨79, true, (111971/1000000)⟩, ⟨56, true, (302211/1000000)⟩, ⟨59, true, (54771/500000)⟩, ⟨358, true, (100371/1000000)⟩, ⟨38, true, (12423/125000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨18, false, (189/251)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 19, 27, 29, 33, 52, 53, 54, 56, 57, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76, 77, 78, 79, 80, 82, 83] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 5, [8, 38, 16, 13, 21], ⟨36, true, (54499/500000)⟩⟩, ⟨.polynomial 64, [43, 16, 9, 38, 20], ⟨38, true, (19877/200000)⟩⟩, ⟨.polynomial 8, [0, 35, 43, 36, 27], ⟨389, true, (105851/1000000)⟩⟩, ⟨.polynomial 12, [10, 31, 17, 32, 25], ⟨589, true, (22181/200000)⟩⟩, ⟨.polynomial 14, [3, 4, 7, 36, 15], ⟨16, true, (19201/125000)⟩⟩, ⟨.polynomial 58, [44, 1, 11, 32, 22], ⟨59, true, (109543/1000000)⟩⟩, ⟨.polynomial 22, [38, 12, 6, 4, 7, 44, 26], ⟨369, true, (176721/1000000)⟩⟩, ⟨.polynomial 61, [33, 12, 19, 39, 10, 38, 25], ⟨67, true, (2619/25000)⟩⟩]
def state58 : List Endpoint := [⟨67, true, (2619/25000)⟩, ⟨369, true, (176721/1000000)⟩, ⟨59, true, (109543/1000000)⟩, ⟨16, true, (19201/125000)⟩, ⟨589, true, (22181/200000)⟩, ⟨389, true, (105851/1000000)⟩, ⟨38, true, (19877/200000)⟩, ⟨36, true, (54499/500000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 29, [6, 34, 5, 0, 14, 38, 31], ⟨678, true, (101989/1000000)⟩⟩, ⟨.polynomial 32, [8, 4, 41], ⟨13, true, (177803/500000)⟩⟩, ⟨.polynomial 33, [9, 2, 40], ⟨37, true, (153379/500000)⟩⟩, ⟨.polynomial 39, [3, 49, 2], ⟨78, true, (299749/1000000)⟩⟩, ⟨.polynomial 40, [4, 24, 38], ⟨69, true, (309731/1000000)⟩⟩, ⟨.polynomial 65, [22, 48, 6], ⟨239, true, (50137/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [38, 24, 54, 3, 12, 35], ⟨78, false, (271869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [39, 25, 55, 4, 56, 9], ⟨79, true, (55987/500000)⟩⟩]
def state59 : List Endpoint := [⟨79, true, (55987/500000)⟩, ⟨78, false, (271869/500000)⟩, ⟨239, true, (50137/125000)⟩, ⟨69, true, (309731/1000000)⟩, ⟨78, true, (299749/1000000)⟩, ⟨37, true, (153379/500000)⟩, ⟨13, true, (177803/500000)⟩, ⟨678, true, (101989/1000000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨79, true, (55987/500000)⟩, ⟨78, false, (271869/500000)⟩, ⟨239, true, (50137/125000)⟩, ⟨69, true, (309731/1000000)⟩, ⟨78, true, (299749/1000000)⟩, ⟨13, true, (177803/500000)⟩, ⟨678, true, (101989/1000000)⟩, ⟨67, true, (2619/25000)⟩, ⟨169, true, (19793/62500)⟩, ⟨237, true, (2539/8000)⟩, ⟨48, true, (166237/500000)⟩, ⟨58, true, (142661/200000)⟩, ⟨679, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 3, 4, 6, 7, 8, 16, 18, 20, 23, 42, 48, 52, 53, 54, 56, 58] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [1, 6, 16, 7, 18, 9, 15], ⟨236, true, (8211/62500)⟩⟩]
def state60 : List Endpoint := [⟨236, true, (8211/62500)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-177803/500000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-166237/500000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-142661/200000),[])]
def factor3 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-50137/125000),[])]
def factor4 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-8211/62500),[])]
def factor5 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-2539/8000),[])]
def factor7 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12]), ((-309731/1000000),[])]
def factor10 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-299749/1000000),[])]
def factor11 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-55987/500000),[])]
def factor12 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor13 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation14
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation14
def factor14 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
def factor15 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-19793/62500),[])]
def factor17 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨13, true, (177803/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((177803/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (166237/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((166237/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (142661/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((142661/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (50137/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((50137/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (8211/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((8211/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (2539/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((2539/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨69, true, (309731/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,9) true hs (by decide) (by decide +kernel)
    change (((309731/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (299749/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((299749/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (55987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((55987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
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
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (19793/62500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((19793/62500):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((31/251),(23539/50000)), ((62607/500000),(471419/1000000)), ((355343/500000),(220/251)), ((453521/1000000),(108279/125000)), ((453521/1000000),(220/251)), ((531241/1000000),(108279/125000)), ((167241/500000),(110777/200000)), ((43301/200000),(218171/500000)), ((198067/1000000),(56361/125000)), ((115879/250000),(156699/200000)), ((857557/1000000),1), ((31/251),(483333/1000000)), ((181261/1000000),(31657/55000)), ((52137/62500),1)]

def box0 : Box := [((31/251),(23539/50000)), ((31/251),(471419/1000000)), ((355343/500000),(220/251)), ((453521/1000000),(220/251)), ((111239/250000),(220/251)), ((529671/1000000),(220/251)), ((2229/8000),(297959/500000)), ((21809/125000),(98353/200000)), ((31/251),(54989/100000)), ((77583/200000),(156699/200000)), ((857557/1000000),1), ((31/251),(24513/50000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,false,(23539/50000)⟩, ⟨1,3,true,(453521/1000000)⟩, ⟨1,11,false,(544021/1000000)⟩, ⟨2,11,false,(24513/50000)⟩, ⟨3,1,false,(475399/1000000)⟩, ⟨4,7,true,(21809/125000)⟩, ⟨5,6,false,(297959/500000)⟩, ⟨6,1,false,(471419/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((31/251),(23539/50000)), ((31/251),(471419/1000000)), ((355343/500000),(220/251)), ((453521/1000000),(220/251)), ((453521/1000000),(220/251)), ((529671/1000000),(220/251)), ((77177/250000),(297959/500000)), ((43301/200000),(98353/200000)), ((159893/1000000),(478257/1000000)), ((115879/250000),(156699/200000)), ((857557/1000000),1), ((31/251),(24513/50000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup1 : List Cut := [⟨6,9,true,(421487/1000000)⟩, ⟨7,8,false,(478257/1000000)⟩, ⟨8,7,true,(43301/200000)⟩, ⟨9,6,true,(77177/250000)⟩, ⟨10,9,true,(211627/500000)⟩, ⟨11,8,true,(159893/1000000)⟩, ⟨12,9,true,(115879/250000)⟩, ⟨13,4,true,(453521/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((31/251),(23539/50000)), ((31/251),(471419/1000000)), ((355343/500000),(220/251)), ((453521/1000000),(220/251)), ((453521/1000000),(220/251)), ((531241/1000000),(220/251)), ((320877/1000000),(110777/200000)), ((43301/200000),(449513/1000000)), ((163699/1000000),(56361/125000)), ((115879/250000),(156699/200000)), ((857557/1000000),1), ((31/251),(483333/1000000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup2 : List Cut := [⟨14,6,true,(320877/1000000)⟩, ⟨2,11,false,(483333/1000000)⟩, ⟨15,5,true,(531241/1000000)⟩, ⟨16,7,false,(466357/1000000)⟩, ⟨5,6,false,(110777/200000)⟩, ⟨5,7,false,(449513/1000000)⟩, ⟨7,8,false,(56361/125000)⟩, ⟨17,8,true,(163699/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((31/251),(23539/50000)), ((31/251),(471419/1000000)), ((355343/500000),(220/251)), ((453521/1000000),(108279/125000)), ((453521/1000000),(220/251)), ((531241/1000000),(108279/125000)), ((10439/31250),(110777/200000)), ((43301/200000),(218171/500000)), ((198067/1000000),(56361/125000)), ((115879/250000),(156699/200000)), ((857557/1000000),1), ((31/251),(483333/1000000)), ((181261/1000000),(31657/55000)), ((52137/62500),1)]
def cutGroup3 : List Cut := [⟨11,8,true,(87831/500000)⟩, ⟨14,6,true,(10439/31250)⟩, ⟨16,7,false,(22257/50000)⟩, ⟨16,12,true,(181261/1000000)⟩, ⟨5,7,false,(218171/500000)⟩, ⟨11,8,true,(198067/1000000)⟩, ⟨18,3,false,(108279/125000)⟩, ⟨19,5,false,(108279/125000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def cutGroup4 : List Cut := [⟨20,1,true,(62607/500000)⟩, ⟨14,6,true,(167241/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    terminalBox.Holds (coords a h b c e f X) := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := refineBox_sound hbox hf cutCheck0
  have hbox := refineBox_sound hbox hf cutCheck1
  have hbox := refineBox_sound hbox hf cutCheck2
  have hbox := refineBox_sound hbox hf cutCheck3
  have hbox := refineBox_sound hbox hf cutCheck4
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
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
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  exact coordinate_bounds p hbox hs hstate60


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) false, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-1090333077363/12550000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9948047834449/172562500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,6,9) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1615499633/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,4,7) true) := by
    apply Bracket.fact_intro (2,4,7) true
    have hl := p.domain.abs_clearance (a := 2) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-15421008401/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,4,7) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((12158729807/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,6,8) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-5695090930401/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4458910957/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (3,5,6) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,7) true) := by
    apply Bracket.fact_intro (3,5,7) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-2332420333/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,7) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-259255289/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,1,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-11077683063/68750000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((30565784317/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,7,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-4385273630711/31375000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (5,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-88836198391/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,7,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-66604334487/15687500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (6,8,1) true) :: tb14
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht14 (by rfl)
  have hf17 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb18 := (Bracket.fact (2,9,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  exact ht18

def seeds : List Endpoint := [⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨146, false, (649727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (108279/125000)⟩, ⟨247, false, (652350091657/1000000000000)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10209155138397/15687500000000)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1295153819447/2510000000000)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨14, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (256333319/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨23, false, (2219389750577/6275000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨678, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (279/1000)⟩, ⟨469, true, (11077683063/68750000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (16721/125000)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7852166832669/31375000000000)⟩, ⟨134, true, (116243091/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨89, true, (347/500)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (312916762083223/3150050000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,8,9) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.2.2
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (4,1,9) false (88256647/171875000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((88256647/171875000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (649727/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((649727/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,4,1) true (108279/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((108279/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,7) true (652350091657/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 true
              [(1,[9]), (-1,[1, 9]), (-1,[3, 8]), (1,[1, 3])] ((652350091657/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (108279/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((108279/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,3,1) true (10209155138397/15687500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((10209155138397/15687500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (94285643/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((94285643/125500000))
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
    cap_seed hs (0,6,9) true (23524713777189/50200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((23524713777189/50200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (23303029/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((23303029/31375000))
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
    cap_seed hs (0,5,6) false (1295153819447/2510000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((1295153819447/2510000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (23303029/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((23303029/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (23303029/31375000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((23303029/31375000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,3,9) true (2908323117/3465055000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((2908323117/3465055000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (256333319/393756250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((256333319/393756250))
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
    cap_seed hs (0,3,4) true (10258261/12550000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((10258261/12550000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (164300896597/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((164300896597/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (2219389750577/6275000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((2219389750577/6275000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (6,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (11077683063/68750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-11077683063/68750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (16721/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-16721/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (12198036193/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-12198036193/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (3306265771453/13805000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-3306265771453/13805000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (7852166832669/31375000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-7852166832669/31375000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (116243091/251000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-116243091/251000000))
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
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,8,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (312916762083223/3150050000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-312916762083223/3150050000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,7,9⟩
def clause : Clause := [[(1,[35, 79]), (-1,[37, 59]), (-1,[39, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (-1,[246, 127]), (1,[247, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,8,9⟩
def clause : Clause := [[(1,[34, 389]), (-1,[38, 349]), (-1,[39, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 3 6 8 9
def clause : Clause := [[(-1,[368, 59]), (1,[689, 35]), (-1,[389, 56]), (-1,[369, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 6 7 8 9
def clause : Clause := [[(-1,[678, 59]), (1,[789, 56]), (-1,[689, 57]), (-1,[679, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 3 1 6 9
def clause : Clause := [[(-1,[136, 89]), (-1,[169, 38]), (1,[369, 18]), (-1,[139, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 6 8 9
def clause : Clause := [[(-1,[68, 139]), (1,[689, 13]), (-1,[89, 136]), (-1,[69, 138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 5 7 0 1 6 9
def clause : Clause := [[(-1,[16, 579]), (-1,[169, 57]), (1,[69, 157]), (-1,[19, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 6 7 0 3 8 9
def clause : Clause := [[(-1,[38, 679]), (-1,[389, 67]), (-1,[89, 367]), (1,[39, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 6 9 0 4 5 7
def clause : Clause := [[(-1,[45, 679]), (1,[457, 69]), (-1,[57, 469]), (-1,[47, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 9 0 5 7 8
def clause : Clause := [[(-1,[57, 689]), (1,[578, 69]), (-1,[78, 569]), (-1,[58, 679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (5,1,6,7)
def clause : Clause := [[(1,[156]), (-1,[567]), (-1,[157]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C38

namespace C39
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,5)]), (1,[(8,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C39

namespace C40
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,8,9)]), (1,[(8,6,7)]), (1,[(9,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.plucker ⟨0,3,6,8,9⟩
def clause : Clause := [[(1,[36, 89]), (-1,[38, 69]), (-1,[39, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.plucker ⟨8,0,4,5,9⟩
def clause : Clause := [[(-1,[48, 589]), (1,[58, 489]), (-1,[89, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,5,7,8,9⟩
def clause : Clause := [[(-1,[57, 89]), (1,[58, 79]), (-1,[59, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    signed_clause hs C38.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C38.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C39.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 8) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C39.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C40.terms (by
      have hS := p.triangle_spread (i := 0) (j := 3) (k := 6) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 8) (c := 9) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 8)|+|sarea (W 6) (W 7) (W 9)| ≤ sarea (W 0) (W 8) (W 9) at hS
      have hb : sarea (W 6) (W 7) (W 8) < 0 := Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 9) < 0 := Bracket.read_sound (b := (6,7,9)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 8) (W 6) (W 7),sarea_cycle (W 9) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [20, 75, 67], ⟨356, false, (100899/200000)⟩⟩, ⟨.polynomial 1, [19, 76, 60], ⟨369, false, (46733/100000)⟩⟩, ⟨.polynomial 2, [78, 62, 75, 69, 15], ⟨36, true, (13157/125000)⟩⟩, ⟨.polynomial 3, [77, 67, 75, 69, 23], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [58, 54, 57, 55, 9], ⟨126, true, (22439/200000)⟩⟩, ⟨.polynomial 5, [81, 50, 78, 53, 26], ⟨358, true, (9397/100000)⟩⟩, ⟨.polynomial 6, [79, 50, 78, 51, 27], ⟨389, true, (54033/500000)⟩⟩, ⟨.polynomial 7, [4, 47, 79, 49, 26], ⟨369, true, (144253/1000000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (144253/1000000)⟩, ⟨389, true, (54033/500000)⟩, ⟨358, true, (9397/100000)⟩, ⟨126, true, (22439/200000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨36, true, (13157/125000)⟩, ⟨369, false, (46733/100000)⟩, ⟨356, false, (100899/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [51, 46, 2, 50, 7], ⟨138, true, (107267/1000000)⟩⟩, ⟨.polynomial 9, [85, 44, 73, 57, 26], ⟨359, true, (22037/200000)⟩⟩, ⟨.polynomial 10, [75, 45, 74, 46, 27], ⟨589, true, (106073/1000000)⟩⟩, ⟨.polynomial 11, [65, 38, 6, 45, 13], ⟨127, true, (28849/250000)⟩⟩, ⟨.polynomial 12, [9, 38, 71, 54, 10], ⟨16, true, (2959/25000)⟩⟩, ⟨.polynomial 13, [86, 49, 78, 58, 28], ⟨358, true, (99337/1000000)⟩⟩, ⟨.polynomial 14, [86, 45, 76, 4, 17], ⟨59, true, (10839/100000)⟩⟩, ⟨.polynomial 15, [54, 0, 39, 91, 7, 81, 29], ⟨379, true, (21327/125000)⟩⟩]
def state1 : List Endpoint := [⟨379, true, (21327/125000)⟩, ⟨59, true, (10839/100000)⟩, ⟨358, true, (99337/1000000)⟩, ⟨16, true, (2959/25000)⟩, ⟨127, true, (28849/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨138, true, (107267/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [54, 1, 9, 83, 8, 81, 36], ⟨689, true, (160117/1000000)⟩⟩, ⟨.polynomial 17, [42, 2, 0, 83, 41, 82, 31], ⟨789, true, (6939/40000)⟩⟩, ⟨.polynomial 18, [61, 78, 50, 91, 60, 83, 30], ⟨356, true, (46327/250000)⟩⟩, ⟨.polynomial 19, [61, 76, 45, 92, 59, 79, 31], ⟨369, true, (39787/250000)⟩⟩, ⟨.polynomial 20, [90, 11, 80, 67, 88, 62, 39], ⟨468, true, (121341/1000000)⟩⟩, ⟨.polynomial 21, [81, 61, 78, 63, 80, 12, 40], ⟨689, true, (184973/1000000)⟩⟩, ⟨.polynomial 22, [75, 63, 72, 69, 74, 64, 30], ⟨467, true, (59671/500000)⟩⟩, ⟨.polynomial 23, [10, 51, 49, 89, 85, 53, 34], ⟨157, true, (48657/500000)⟩⟩]
def state2 : List Endpoint := [⟨157, true, (48657/500000)⟩, ⟨467, true, (59671/500000)⟩, ⟨689, true, (184973/1000000)⟩, ⟨468, true, (121341/1000000)⟩, ⟨369, true, (39787/250000)⟩, ⟨356, true, (46327/250000)⟩, ⟨789, true, (6939/40000)⟩, ⟨689, true, (160117/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [100, 48, 14, 85, 9, 63, 42], ⟨567, true, (20223/200000)⟩⟩, ⟨.polynomial 25, [98, 49, 18, 86, 82, 64, 43], ⟨678, true, (99877/1000000)⟩⟩, ⟨.polynomial 26, [102, 50, 92, 6, 100, 55, 37], ⟨357, true, (5617/25000)⟩⟩, ⟨.polynomial 27, [98, 51, 93, 60, 96, 56, 38], ⟨457, true, (52901/500000)⟩⟩, ⟨.polynomial 28, [94, 6, 86, 57, 93, 52, 39], ⟨578, true, (45961/200000)⟩⟩, ⟨.polynomial 29, [49, 95, 2], ⟨37, false, (111763/200000)⟩⟩, ⟨.polynomial 30, [27, 17, 72], ⟨13, true, (39577/125000)⟩⟩, ⟨.polynomial 31, [28, 92, 70], ⟨37, true, (36407/125000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (36407/125000)⟩, ⟨13, true, (39577/125000)⟩, ⟨37, false, (111763/200000)⟩, ⟨578, true, (45961/200000)⟩, ⟨457, true, (52901/500000)⟩, ⟨357, true, (5617/25000)⟩, ⟨678, true, (99877/1000000)⟩, ⟨567, true, (20223/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [101, 98, 4], ⟨45, true, (145901/500000)⟩⟩, ⟨.polynomial 33, [103, 93, 12], ⟨48, true, (307341/1000000)⟩⟩, ⟨.polynomial 34, [100, 95, 9], ⟨56, true, (57423/200000)⟩⟩, ⟨.polynomial 35, [96, 31, 59], ⟨69, true, (289239/1000000)⟩⟩, ⟨.polynomial 36, [89, 86, 13], ⟨247, true, (152671/500000)⟩⟩, ⟨.polynomial 37, [13, 12, 64], ⟨156, true, (291429/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [58, 11, 104, 6, 111, 51], ⟨78, false, (274137/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [59, 12, 105, 7, 111, 24], ⟨79, true, (54827/500000)⟩⟩]
def state4 : List Endpoint := [⟨79, true, (54827/500000)⟩, ⟨78, false, (274137/500000)⟩, ⟨156, true, (291429/1000000)⟩, ⟨247, true, (152671/500000)⟩, ⟨69, true, (289239/1000000)⟩, ⟨56, true, (57423/200000)⟩, ⟨48, true, (307341/1000000)⟩, ⟨45, true, (145901/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [60, 13, 106, 8, 63, 49], ⟨237, false, (35603/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [61, 14, 107, 9, 7, 86, 77], ⟨478, true, (18493/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [61, 84, 29, 39, 9, 90, 79], ⟨456, true, (149207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [13, 82, 104, 40, 9, 88, 1], ⟨468, true, (6951/50000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [14, 83, 105, 41, 109, 30, 15], ⟨568, true, (222877/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 8,9, false⟩, [15, 84, 106, 42, 102, 38, 27], ⟨689, true, (217899/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [64, 30, 6, 14, 13, 94, 81], ⟨457, true, (137397/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [64, 0, 113, 116, 69, 54], ⟨247, false, (59047/100000)⟩⟩]
def state5 : List Endpoint := [⟨247, false, (59047/100000)⟩, ⟨457, true, (137397/1000000)⟩, ⟨689, true, (217899/1000000)⟩, ⟨568, true, (222877/1000000)⟩, ⟨468, true, (6951/50000)⟩, ⟨456, true, (149207/1000000)⟩, ⟨478, true, (18493/125000)⟩, ⟨237, false, (35603/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨247, false, (59047/100000)⟩, ⟨689, true, (217899/1000000)⟩, ⟨568, true, (222877/1000000)⟩, ⟨468, true, (6951/50000)⟩, ⟨456, true, (149207/1000000)⟩, ⟨237, false, (35603/62500)⟩, ⟨79, true, (54827/500000)⟩, ⟨78, false, (274137/500000)⟩, ⟨156, true, (291429/1000000)⟩, ⟨247, true, (152671/500000)⟩, ⟨69, true, (289239/1000000)⟩, ⟨56, true, (57423/200000)⟩, ⟨45, true, (145901/500000)⟩, ⟨13, true, (39577/125000)⟩, ⟨678, true, (99877/1000000)⟩, ⟨567, true, (20223/200000)⟩, ⟨467, true, (59671/500000)⟩, ⟨369, true, (39787/250000)⟩, ⟨356, true, (46327/250000)⟩, ⟨59, true, (10839/100000)⟩, ⟨127, true, (28849/250000)⟩, ⟨589, true, (106073/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨389, true, (54033/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨146, false, (649727/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (108279/125000)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10209155138397/15687500000000)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨89, false, (220/251)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1295153819447/2510000000000)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨14, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (256333319/393756250)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7852166832669/31375000000000)⟩, ⟨134, true, (116243091/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (312916762083223/3150050000000000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 17, 22, 23, 25, 28, 29, 33, 36, 37, 38, 41, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 75, 79, 82, 83, 84, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 101, 102, 103, 104, 108, 109, 110, 111, 113, 114, 117, 118, 120, 121, 124, 125, 126] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 5,9, false⟩, [39, 50, 71, 74, 19, 51, 49], ⟨579, true, (94927/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [38, 16, 70, 74, 71, 50, 48], ⟨179, true, (126523/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [38, 4, 70, 13, 43, 24, 25], ⟨369, false, (214121/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [37, 49, 9, 72, 81, 21, 25], ⟨357, true, (30453/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [38, 50, 10, 73, 80, 21], ⟨379, true, (174967/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [39, 51, 11, 74, 17, 9, 56], ⟨457, true, (29121/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [40, 52, 12, 75, 78, 8, 27], ⟨578, true, (250081/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [14, 21, 75, 76, 87, 74, 73], ⟨236, true, (124549/1000000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (124549/1000000)⟩, ⟨578, true, (250081/1000000)⟩, ⟨457, true, (29121/200000)⟩, ⟨379, true, (174967/1000000)⟩, ⟨357, true, (30453/125000)⟩, ⟨369, false, (214121/500000)⟩, ⟨179, true, (126523/1000000)⟩, ⟨579, true, (94927/1000000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,9), 6, 0,3, false⟩, [41, 9, 18, 76, 85, 84], ⟨36, true, (106417/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [14, 62, 72, 1, 88, 22, 80], ⟨16, true, (129507/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [10, 26, 73, 74, 75, 30], ⟨126, true, (127481/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [37, 59, 27, 61, 76, 0], ⟨127, true, (7349/62500)⟩⟩, ⟨.polynomial 38, [65, 27], ⟨35, true, (140193/200000)⟩⟩, ⟨.polynomial 39, [28, 27], ⟨58, true, (353921/500000)⟩⟩, ⟨.polynomial 40, [28, 60], ⟨89, true, (699727/1000000)⟩⟩, ⟨.polynomial 41, [58, 88, 11], ⟨37, false, (539871/1000000)⟩⟩]
def state7 : List Endpoint := [⟨37, false, (539871/1000000)⟩, ⟨89, true, (699727/1000000)⟩, ⟨58, true, (353921/500000)⟩, ⟨35, true, (140193/200000)⟩, ⟨127, true, (7349/62500)⟩, ⟨126, true, (127481/1000000)⟩, ⟨16, true, (129507/1000000)⟩, ⟨36, true, (106417/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [7, 6, 71], ⟨13, true, (82231/250000)⟩⟩, ⟨.polynomial 43, [8, 86, 70], ⟨37, true, (292417/1000000)⟩⟩, ⟨.polynomial 44, [92, 91, 12], ⟨45, true, (66321/200000)⟩⟩, ⟨.polynomial 45, [94, 87, 22], ⟨48, true, (16251/50000)⟩⟩, ⟨.polynomial 46, [89, 26, 66], ⟨69, true, (147827/500000)⟩⟩, ⟨.polynomial 47, [13, 84, 74], ⟨237, true, (310549/1000000)⟩⟩, ⟨.polynomial 48, [51, 86, 11], ⟨146, false, (645751/1000000)⟩⟩, ⟨.polynomial 49, [77, 18, 21], ⟨139, true, (39449/100000)⟩⟩]
def state8 : List Endpoint := [⟨139, true, (39449/100000)⟩, ⟨146, false, (645751/1000000)⟩, ⟨237, true, (310549/1000000)⟩, ⟨69, true, (147827/500000)⟩, ⟨48, true, (16251/50000)⟩, ⟨45, true, (66321/200000)⟩, ⟨37, true, (292417/1000000)⟩, ⟨13, true, (82231/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 50, [72, 22, 70], ⟨169, true, (312523/1000000)⟩⟩, ⟨.polynomial 3, [7, 44, 101, 98, 68], ⟨79, true, (109797/1000000)⟩⟩, ⟨.polynomial 51, [103, 5, 102, 94, 59], ⟨36, true, (13393/125000)⟩⟩, ⟨.polynomial 4, [92, 90, 91, 15, 27], ⟨126, true, (5113/40000)⟩⟩, ⟨.polynomial 7, [1, 4, 104, 83, 70], ⟨369, true, (16407/100000)⟩⟩, ⟨.polynomial 10, [15, 80, 48, 81, 69], ⟨589, true, (110013/1000000)⟩⟩, ⟨.polynomial 11, [95, 78, 2, 80, 7], ⟨127, true, (118357/1000000)⟩⟩, ⟨.polynomial 12, [4, 6, 10, 86, 28], ⟨16, true, (142397/1000000)⟩⟩]
def state9 : List Endpoint := [⟨16, true, (142397/1000000)⟩, ⟨127, true, (118357/1000000)⟩, ⟨589, true, (110013/1000000)⟩, ⟨369, true, (16407/100000)⟩, ⟨126, true, (5113/40000)⟩, ⟨36, true, (13393/125000)⟩, ⟨79, true, (109797/1000000)⟩, ⟨169, true, (312523/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨16, true, (142397/1000000)⟩, ⟨127, true, (118357/1000000)⟩, ⟨589, true, (110013/1000000)⟩, ⟨369, true, (16407/100000)⟩, ⟨126, true, (5113/40000)⟩, ⟨36, true, (13393/125000)⟩, ⟨79, true, (109797/1000000)⟩, ⟨169, true, (312523/1000000)⟩, ⟨139, true, (39449/100000)⟩, ⟨237, true, (310549/1000000)⟩, ⟨69, true, (147827/500000)⟩, ⟨48, true, (16251/50000)⟩, ⟨45, true, (66321/200000)⟩, ⟨13, true, (82231/250000)⟩, ⟨37, false, (539871/1000000)⟩, ⟨89, true, (699727/1000000)⟩, ⟨58, true, (353921/500000)⟩, ⟨35, true, (140193/200000)⟩, ⟨578, true, (250081/1000000)⟩, ⟨457, true, (29121/200000)⟩, ⟨357, true, (30453/125000)⟩, ⟨579, true, (94927/1000000)⟩, ⟨156, true, (291429/1000000)⟩, ⟨247, true, (152671/500000)⟩, ⟨567, true, (20223/200000)⟩, ⟨389, true, (54033/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (108279/125000)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10209155138397/15687500000000)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1295153819447/2510000000000)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7852166832669/31375000000000)⟩, ⟨134, true, (116243091/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (312916762083223/3150050000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 25, 26, 28, 31, 40, 41, 47, 55, 56, 57, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 72, 73, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 102, 105, 106, 107, 108, 109, 111, 112] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 13, [70, 49, 16, 55, 38], ⟨358, true, (10107/100000)⟩⟩, ⟨.polynomial 52, [12, 3, 16, 50, 37], ⟨489, true, (115039/1000000)⟩⟩, ⟨.polynomial 53, [71, 46, 8, 5, 36], ⟨379, true, (176169/1000000)⟩⟩, ⟨.polynomial 54, [68, 5, 18, 49, 29], ⟨59, true, (54569/500000)⟩⟩, ⟨.polynomial 55, [58, 50, 12, 52, 31], ⟨359, true, (114823/1000000)⟩⟩, ⟨.polynomial 18, [58, 69, 27, 75, 57, 21, 40], ⟨356, true, (5897/31250)⟩⟩, ⟨.polynomial 19, [58, 21, 13, 76, 14, 70, 41], ⟨369, true, (17881/100000)⟩⟩, ⟨.polynomial 56, [51, 20, 13, 59, 17, 58, 35], ⟨67, true, (4949/50000)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (4949/50000)⟩, ⟨369, true, (17881/100000)⟩, ⟨356, true, (5897/31250)⟩, ⟨359, true, (114823/1000000)⟩, ⟨59, true, (54569/500000)⟩, ⟨379, true, (176169/1000000)⟩, ⟨489, true, (115039/1000000)⟩, ⟨358, true, (10107/100000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 22, [69, 59, 68, 65, 31, 60, 40], ⟨467, true, (123107/1000000)⟩⟩, ⟨.polynomial 23, [9, 30, 16, 75, 74, 33, 43], ⟨157, true, (110933/1000000)⟩⟩, ⟨.polynomial 24, [27, 54, 5, 2, 6, 60, 50], ⟨567, true, (51651/500000)⟩⟩, ⟨.polynomial 25, [81, 55, 36, 3, 26, 61, 51], ⟨678, true, (50641/500000)⟩⟩, ⟨.polynomial 31, [17, 4, 62], ⟨37, true, (74781/250000)⟩⟩, ⟨.polynomial 34, [79, 5, 2], ⟨56, true, (147641/500000)⟩⟩, ⟨.polynomial 57, [44, 75, 18], ⟨146, false, (645407/1000000)⟩⟩, ⟨.polynomial 36, [76, 75, 6], ⟨247, true, (309107/1000000)⟩⟩]
def state11 : List Endpoint := [⟨247, true, (309107/1000000)⟩, ⟨146, false, (645407/1000000)⟩, ⟨56, true, (147641/500000)⟩, ⟨37, true, (74781/250000)⟩, ⟨678, true, (50641/500000)⟩, ⟨567, true, (51651/500000)⟩, ⟨157, true, (110933/1000000)⟩, ⟨467, true, (123107/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 37, [6, 5, 61], ⟨156, true, (61447/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [58, 37, 83, 4, 87, 53], ⟨78, false, (52933/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [59, 38, 84, 5, 87, 14], ⟨79, true, (55441/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [60, 39, 85, 6, 30, 74, 68], ⟨478, true, (15749/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [34, 70, 12, 25, 32, 78, 39], ⟨456, true, (163739/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [35, 71, 13, 26, 32, 76, 1], ⟨468, true, (145767/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [36, 72, 14, 27, 38, 21, 40], ⟨568, true, (235167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [63, 20, 4, 10, 35, 81, 71], ⟨457, true, (147111/1000000)⟩⟩]
def state12 : List Endpoint := [⟨457, true, (147111/1000000)⟩, ⟨568, true, (235167/1000000)⟩, ⟨468, true, (145767/1000000)⟩, ⟨456, true, (163739/1000000)⟩, ⟨478, true, (15749/100000)⟩, ⟨79, true, (55441/500000)⟩, ⟨78, false, (52933/100000)⟩, ⟨156, true, (61447/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [63, 0, 90, 91, 67, 55], ⟨247, false, (73751/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [62, 14, 17, 91, 90, 71, 32], ⟨179, true, (26513/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [62, 3, 90, 12, 43, 96], ⟨36, true, (107841/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [63, 4, 91, 13, 67, 22, 52], ⟨369, false, (209461/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [62, 72, 9, 20, 45, 22, 23], ⟨357, true, (248627/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [63, 73, 10, 21, 98, 22], ⟨379, true, (45009/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [64, 74, 11, 22, 42, 9, 78], ⟨457, true, (15709/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [65, 75, 12, 23, 42, 9, 29], ⟨478, true, (163981/1000000)⟩⟩]
def state13 : List Endpoint := [⟨478, true, (163981/1000000)⟩, ⟨457, true, (15709/100000)⟩, ⟨379, true, (45009/250000)⟩, ⟨357, true, (248627/1000000)⟩, ⟨369, false, (209461/500000)⟩, ⟨36, true, (107841/1000000)⟩, ⟨179, true, (26513/200000)⟩, ⟨247, false, (73751/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [66, 76, 13, 24, 48, 9, 34], ⟨578, true, (64567/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [15, 21, 97, 25, 105, 42, 96], ⟨236, true, (65611/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [9, 25, 94, 95, 96, 35], ⟨126, true, (128047/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [64, 82, 86, 91, 30, 83, 81], ⟨579, true, (47671/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [21, 81, 27, 83, 98, 1], ⟨127, true, (29613/250000)⟩⟩, ⟨.polynomial 38, [87, 26], ⟨35, true, (43947/62500)⟩⟩, ⟨.polynomial 39, [27, 26], ⟨58, true, (355717/500000)⟩⟩, ⟨.polynomial 40, [27, 83], ⟨89, true, (175283/250000)⟩⟩]
def state14 : List Endpoint := [⟨89, true, (175283/250000)⟩, ⟨58, true, (355717/500000)⟩, ⟨35, true, (43947/62500)⟩, ⟨127, true, (29613/250000)⟩, ⟨579, true, (47671/500000)⟩, ⟨126, true, (128047/1000000)⟩, ⟨236, true, (65611/500000)⟩, ⟨578, true, (64567/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨89, true, (175283/250000)⟩, ⟨58, true, (355717/500000)⟩, ⟨35, true, (43947/62500)⟩, ⟨127, true, (29613/250000)⟩, ⟨579, true, (47671/500000)⟩, ⟨126, true, (128047/1000000)⟩, ⟨236, true, (65611/500000)⟩, ⟨578, true, (64567/250000)⟩, ⟨478, true, (163981/1000000)⟩, ⟨457, true, (15709/100000)⟩, ⟨379, true, (45009/250000)⟩, ⟨357, true, (248627/1000000)⟩, ⟨369, false, (209461/500000)⟩, ⟨36, true, (107841/1000000)⟩, ⟨179, true, (26513/200000)⟩, ⟨247, false, (73751/125000)⟩, ⟨468, true, (145767/1000000)⟩, ⟨79, true, (55441/500000)⟩, ⟨156, true, (61447/200000)⟩, ⟨247, true, (309107/1000000)⟩, ⟨56, true, (147641/500000)⟩, ⟨567, true, (51651/500000)⟩, ⟨67, true, (4949/50000)⟩, ⟨59, true, (54569/500000)⟩, ⟨358, true, (10107/100000)⟩, ⟨16, true, (142397/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (108279/125000)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10209155138397/15687500000000)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1295153819447/2510000000000)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7852166832669/31375000000000)⟩, ⟨134, true, (116243091/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (312916762083223/3150050000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 18, 21, 23, 24, 26, 29, 32, 36, 39, 40, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 41, [41, 66, 11], ⟨37, false, (133717/250000)⟩⟩, ⟨.polynomial 42, [14, 26, 53], ⟨13, true, (171619/500000)⟩⟩, ⟨.polynomial 43, [15, 24, 52], ⟨37, true, (299821/1000000)⟩⟩, ⟨.polynomial 44, [70, 69, 12], ⟨45, true, (34309/100000)⟩⟩, ⟨.polynomial 45, [72, 68, 20], ⟨48, true, (331767/1000000)⟩⟩, ⟨.polynomial 46, [27, 22, 49], ⟨69, true, (151431/500000)⟩⟩, ⟨.polynomial 47, [12, 66, 56], ⟨237, true, (158611/500000)⟩⟩, ⟨.polynomial 48, [37, 68, 12], ⟨146, false, (129037/200000)⟩⟩]
def state15 : List Endpoint := [⟨146, false, (129037/200000)⟩, ⟨237, true, (158611/500000)⟩, ⟨69, true, (151431/500000)⟩, ⟨48, true, (331767/1000000)⟩, ⟨45, true, (34309/100000)⟩, ⟨37, true, (299821/1000000)⟩, ⟨13, true, (171619/500000)⟩, ⟨37, false, (133717/250000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 49, [59, 18, 22], ⟨139, true, (405601/1000000)⟩⟩, ⟨.polynomial 50, [54, 23, 53], ⟨169, true, (63713/200000)⟩⟩, ⟨.polynomial 2, [12, 74, 80, 30, 46], ⟨36, true, (108073/1000000)⟩⟩, ⟨.polynomial 3, [8, 34, 80, 77, 52], ⟨79, true, (110969/1000000)⟩⟩, ⟨.polynomial 4, [74, 72, 73, 15, 27], ⟨126, true, (64031/500000)⟩⟩, ⟨.polynomial 58, [85, 37, 15, 76, 46], ⟨38, true, (99553/1000000)⟩⟩, ⟨.polynomial 6, [0, 68, 83, 69, 56], ⟨389, true, (10813/100000)⟩⟩, ⟨.polynomial 10, [16, 63, 38, 64, 54], ⟨589, true, (55299/500000)⟩⟩]
def state16 : List Endpoint := [⟨589, true, (55299/500000)⟩, ⟨389, true, (10813/100000)⟩, ⟨38, true, (99553/1000000)⟩, ⟨126, true, (64031/500000)⟩, ⟨79, true, (110969/1000000)⟩, ⟨36, true, (108073/1000000)⟩, ⟨169, true, (63713/200000)⟩, ⟨139, true, (405601/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 11, [78, 61, 3, 63, 8], ⟨127, true, (23699/200000)⟩⟩, ⟨.polynomial 12, [6, 7, 11, 69, 29], ⟨16, true, (149417/1000000)⟩⟩, ⟨.polynomial 13, [4, 67, 19, 73, 56], ⟨358, true, (101547/1000000)⟩⟩, ⟨.polynomial 52, [14, 3, 19, 68, 55], ⟨489, true, (3633/31250)⟩⟩, ⟨.polynomial 54, [85, 4, 20, 66, 46], ⟨59, true, (109407/1000000)⟩⟩, ⟨.polynomial 55, [75, 67, 12, 69, 48], ⟨359, true, (23367/200000)⟩⟩, ⟨.polynomial 18, [75, 86, 40, 8, 74, 23, 57], ⟨356, true, (191357/1000000)⟩⟩, ⟨.polynomial 19, [75, 23, 13, 9, 14, 87, 58], ⟨369, true, (90639/500000)⟩⟩]
def state17 : List Endpoint := [⟨369, true, (90639/500000)⟩, ⟨356, true, (191357/1000000)⟩, ⟨359, true, (23367/200000)⟩, ⟨59, true, (109407/1000000)⟩, ⟨489, true, (3633/31250)⟩, ⟨358, true, (101547/1000000)⟩, ⟨16, true, (149417/1000000)⟩, ⟨127, true, (23699/200000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 56, [68, 22, 12, 76, 18, 75, 52], ⟨67, true, (102039/1000000)⟩⟩, ⟨.polynomial 22, [86, 76, 85, 82, 44, 77, 57], ⟨467, true, (24729/200000)⟩⟩, ⟨.polynomial 23, [8, 30, 16, 92, 91, 47, 60], ⟨157, true, (2853/25000)⟩⟩, ⟨.polynomial 24, [29, 71, 5, 2, 6, 77, 67], ⟨567, true, (104237/1000000)⟩⟩, ⟨.polynomial 25, [14, 72, 13, 3, 28, 78, 68], ⟨678, true, (101863/1000000)⟩⟩, ⟨.polynomial 31, [18, 4, 79], ⟨37, true, (37889/125000)⟩⟩, ⟨.polynomial 34, [96, 5, 2], ⟨56, true, (74819/250000)⟩⟩, ⟨.polynomial 57, [61, 92, 18], ⟨146, false, (64517/100000)⟩⟩]
def state18 : List Endpoint := [⟨146, false, (64517/100000)⟩, ⟨56, true, (74819/250000)⟩, ⟨37, true, (37889/125000)⟩, ⟨678, true, (101863/1000000)⟩, ⟨567, true, (104237/1000000)⟩, ⟨157, true, (2853/25000)⟩, ⟨467, true, (24729/200000)⟩, ⟨67, true, (102039/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 36, [93, 92, 6], ⟨247, true, (61929/200000)⟩⟩, ⟨.polynomial 37, [6, 5, 78], ⟨156, true, (311357/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [75, 45, 100, 4, 20, 70], ⟨78, false, (32769/62500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [76, 46, 101, 5, 104, 14], ⟨79, true, (6967/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [35, 86, 11, 25, 32, 94, 45], ⟨456, true, (168471/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [36, 87, 12, 26, 32, 92, 45], ⟨468, true, (148857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [37, 88, 13, 27, 39, 19, 45], ⟨568, true, (239257/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [78, 48, 105, 106, 82, 70], ⟨247, false, (294767/500000)⟩⟩]
def state19 : List Endpoint := [⟨247, false, (294767/500000)⟩, ⟨568, true, (239257/1000000)⟩, ⟨468, true, (148857/1000000)⟩, ⟨456, true, (168471/1000000)⟩, ⟨79, true, (6967/62500)⟩, ⟨78, false, (32769/62500)⟩, ⟨156, true, (311357/1000000)⟩, ⟨247, true, (61929/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨247, false, (294767/500000)⟩, ⟨568, true, (239257/1000000)⟩, ⟨468, true, (148857/1000000)⟩, ⟨456, true, (168471/1000000)⟩, ⟨79, true, (6967/62500)⟩, ⟨78, false, (32769/62500)⟩, ⟨156, true, (311357/1000000)⟩, ⟨247, true, (61929/200000)⟩, ⟨146, false, (64517/100000)⟩, ⟨56, true, (74819/250000)⟩, ⟨678, true, (101863/1000000)⟩, ⟨567, true, (104237/1000000)⟩, ⟨467, true, (24729/200000)⟩, ⟨67, true, (102039/1000000)⟩, ⟨369, true, (90639/500000)⟩, ⟨356, true, (191357/1000000)⟩, ⟨359, true, (23367/200000)⟩, ⟨59, true, (109407/1000000)⟩, ⟨489, true, (3633/31250)⟩, ⟨358, true, (101547/1000000)⟩, ⟨16, true, (149417/1000000)⟩, ⟨127, true, (23699/200000)⟩, ⟨589, true, (55299/500000)⟩, ⟨389, true, (10813/100000)⟩, ⟨38, true, (99553/1000000)⟩, ⟨169, true, (63713/200000)⟩, ⟨237, true, (158611/500000)⟩, ⟨48, true, (331767/1000000)⟩, ⟨45, true, (34309/100000)⟩, ⟨58, true, (355717/500000)⟩, ⟨35, true, (43947/62500)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (108279/125000)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10209155138397/15687500000000)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1295153819447/2510000000000)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7852166832669/31375000000000)⟩, ⟨134, true, (116243091/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 33, 35, 36, 41, 42, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [42, 11, 13, 71, 70, 51, 25], ⟨179, true, (66827/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [42, 2, 70, 10, 31, 25], ⟨36, true, (108599/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [43, 3, 71, 11, 47, 18, 25], ⟨369, false, (41437/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [42, 52, 7, 16, 33, 18, 19], ⟨357, true, (250919/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [43, 53, 8, 17, 78, 18], ⟨379, true, (11303/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [44, 54, 9, 18, 33, 8, 58], ⟨457, true, (20073/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [45, 55, 10, 19, 33, 8, 24], ⟨478, true, (8339/50000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [46, 56, 11, 20, 36, 8, 29], ⟨578, true, (260441/1000000)⟩⟩]
def state20 : List Endpoint := [⟨578, true, (260441/1000000)⟩, ⟨478, true, (8339/50000)⟩, ⟨457, true, (20073/125000)⟩, ⟨379, true, (11303/62500)⟩, ⟨357, true, (250919/1000000)⟩, ⟨369, false, (41437/100000)⟩, ⟨36, true, (108599/1000000)⟩, ⟨179, true, (66827/500000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 18, 77, 21, 84, 34, 76], ⟨236, true, (33193/250000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [9, 21, 74, 75, 76, 30], ⟨126, true, (32043/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [44, 62, 66, 71, 26, 63, 61], ⟨579, true, (47779/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [19, 61, 23, 63, 78, 1], ⟨127, true, (59257/500000)⟩⟩, ⟨.polynomial 38, [67, 23], ⟨35, true, (704087/1000000)⟩⟩, ⟨.polynomial 39, [24, 23], ⟨58, true, (14259/20000)⟩⟩, ⟨.polynomial 40, [24, 63], ⟨89, true, (701713/1000000)⟩⟩, ⟨.polynomial 41, [61, 86, 11], ⟨37, false, (16643/31250)⟩⟩]
def state21 : List Endpoint := [⟨37, false, (16643/31250)⟩, ⟨89, true, (701713/1000000)⟩, ⟨58, true, (14259/20000)⟩, ⟨35, true, (704087/1000000)⟩, ⟨127, true, (59257/500000)⟩, ⟨579, true, (47779/500000)⟩, ⟨126, true, (32043/250000)⟩, ⟨236, true, (33193/250000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 42, [14, 36, 73], ⟨13, true, (43877/125000)⟩⟩, ⟨.polynomial 43, [15, 30, 72], ⟨37, true, (151819/500000)⟩⟩, ⟨.polynomial 44, [90, 89, 12], ⟨45, true, (43323/125000)⟩⟩, ⟨.polynomial 45, [92, 88, 21], ⟨48, true, (334857/1000000)⟩⟩, ⟨.polynomial 46, [33, 24, 69], ⟨69, true, (306511/1000000)⟩⟩, ⟨.polynomial 47, [12, 86, 76], ⟨237, true, (79693/250000)⟩⟩, ⟨.polynomial 48, [57, 88, 12], ⟨146, false, (32253/50000)⟩⟩, ⟨.polynomial 49, [79, 18, 22], ⟨139, true, (203751/500000)⟩⟩]
def state22 : List Endpoint := [⟨139, true, (203751/500000)⟩, ⟨146, false, (32253/50000)⟩, ⟨237, true, (79693/250000)⟩, ⟨69, true, (306511/1000000)⟩, ⟨48, true, (334857/1000000)⟩, ⟨45, true, (43323/125000)⟩, ⟨37, true, (151819/500000)⟩, ⟨13, true, (43877/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 50, [74, 23, 73], ⟨169, true, (159827/500000)⟩⟩, ⟨.polynomial 2, [12, 94, 49, 34, 66], ⟨36, true, (54349/500000)⟩⟩, ⟨.polynomial 3, [8, 43, 100, 97, 72], ⟨79, true, (111537/1000000)⟩⟩, ⟨.polynomial 4, [94, 92, 93, 15, 27], ⟨126, true, (5127/40000)⟩⟩, ⟨.polynomial 58, [104, 47, 15, 96, 66], ⟨38, true, (6233/62500)⟩⟩, ⟨.polynomial 6, [0, 88, 103, 89, 76], ⟨389, true, (108181/1000000)⟩⟩, ⟨.polynomial 10, [16, 83, 47, 84, 74], ⟨589, true, (110839/1000000)⟩⟩, ⟨.polynomial 11, [98, 81, 3, 83, 8], ⟨127, true, (23707/200000)⟩⟩]
def state23 : List Endpoint := [⟨127, true, (23707/200000)⟩, ⟨589, true, (110839/1000000)⟩, ⟨389, true, (108181/1000000)⟩, ⟨38, true, (6233/62500)⟩, ⟨126, true, (5127/40000)⟩, ⟨79, true, (111537/1000000)⟩, ⟨36, true, (54349/500000)⟩, ⟨169, true, (159827/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨127, true, (23707/200000)⟩, ⟨589, true, (110839/1000000)⟩, ⟨389, true, (108181/1000000)⟩, ⟨38, true, (6233/62500)⟩, ⟨126, true, (5127/40000)⟩, ⟨79, true, (111537/1000000)⟩, ⟨36, true, (54349/500000)⟩, ⟨169, true, (159827/500000)⟩, ⟨139, true, (203751/500000)⟩, ⟨237, true, (79693/250000)⟩, ⟨69, true, (306511/1000000)⟩, ⟨48, true, (334857/1000000)⟩, ⟨45, true, (43323/125000)⟩, ⟨13, true, (43877/125000)⟩, ⟨37, false, (16643/31250)⟩, ⟨89, true, (701713/1000000)⟩, ⟨58, true, (14259/20000)⟩, ⟨35, true, (704087/1000000)⟩, ⟨579, true, (47779/500000)⟩, ⟨578, true, (260441/1000000)⟩, ⟨478, true, (8339/50000)⟩, ⟨457, true, (20073/125000)⟩, ⟨357, true, (250919/1000000)⟩, ⟨369, false, (41437/100000)⟩, ⟨156, true, (311357/1000000)⟩, ⟨247, true, (61929/200000)⟩, ⟨567, true, (104237/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (108279/125000)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10209155138397/15687500000000)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1295153819447/2510000000000)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7852166832669/31375000000000)⟩, ⟨134, true, (116243091/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 21, 24, 25, 26, 28, 29, 38, 39, 43, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 12, [6, 7, 10, 53, 23], ⟨16, true, (38161/250000)⟩⟩, ⟨.polynomial 13, [4, 51, 17, 57, 40], ⟨358, true, (50879/500000)⟩⟩, ⟨.polynomial 52, [13, 3, 17, 52, 39], ⟨489, true, (73/625)⟩⟩, ⟨.polynomial 54, [69, 4, 18, 50, 30], ⟨59, true, (109517/1000000)⟩⟩, ⟨.polynomial 55, [59, 51, 12, 53, 32], ⟨359, true, (117179/1000000)⟩⟩, ⟨.polynomial 18, [59, 70, 29, 8, 58, 21, 41], ⟨356, true, (192173/1000000)⟩⟩, ⟨.polynomial 19, [59, 21, 13, 9, 14, 71, 42], ⟨369, true, (18181/100000)⟩⟩, ⟨.polynomial 56, [52, 20, 12, 60, 17, 59, 36], ⟨67, true, (12957/125000)⟩⟩]
def state24 : List Endpoint := [⟨67, true, (12957/125000)⟩, ⟨369, true, (18181/100000)⟩, ⟨356, true, (192173/1000000)⟩, ⟨359, true, (117179/1000000)⟩, ⟨59, true, (109517/1000000)⟩, ⟨489, true, (73/625)⟩, ⟨358, true, (50879/500000)⟩, ⟨16, true, (38161/250000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 22, [70, 60, 69, 66, 33, 61, 41], ⟨467, true, (123721/1000000)⟩⟩, ⟨.polynomial 23, [8, 27, 16, 76, 75, 35, 44], ⟨157, true, (115249/1000000)⟩⟩, ⟨.polynomial 24, [27, 55, 5, 2, 6, 61, 51], ⟨567, true, (5231/50000)⟩⟩, ⟨.polynomial 25, [14, 56, 13, 3, 26, 62, 52], ⟨678, true, (51081/500000)⟩⟩, ⟨.polynomial 31, [18, 4, 63], ⟨37, true, (152677/500000)⟩⟩, ⟨.polynomial 34, [80, 5, 2], ⟨56, true, (75319/250000)⟩⟩, ⟨.polynomial 59, [6, 79, 2], ⟨78, true, (149409/500000)⟩⟩, ⟨.polynomial 57, [46, 77, 19], ⟨146, false, (645057/1000000)⟩⟩]
def state25 : List Endpoint := [⟨146, false, (645057/1000000)⟩, ⟨78, true, (149409/500000)⟩, ⟨56, true, (75319/250000)⟩, ⟨37, true, (152677/500000)⟩, ⟨678, true, (51081/500000)⟩, ⟨567, true, (5231/50000)⟩, ⟨157, true, (115249/1000000)⟩, ⟨467, true, (123721/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 36, [78, 77, 7], ⟨247, true, (309721/1000000)⟩⟩, ⟨.polynomial 37, [7, 6, 63], ⟨156, true, (312869/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [60, 40, 85, 5, 21, 55], ⟨78, false, (260997/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [33, 70, 11, 25, 31, 78, 40], ⟨456, true, (42507/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [34, 71, 12, 26, 31, 76, 40], ⟨468, true, (37573/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [35, 72, 13, 27, 37, 19, 40], ⟨568, true, (240873/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [62, 43, 89, 90, 66, 54], ⟨247, false, (73671/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [61, 12, 15, 90, 89, 70, 30], ⟨179, true, (2677/20000)⟩⟩]
def state26 : List Endpoint := [⟨179, true, (2677/20000)⟩, ⟨247, false, (73671/125000)⟩, ⟨568, true, (240873/1000000)⟩, ⟨468, true, (37573/250000)⟩, ⟨456, true, (42507/250000)⟩, ⟨78, false, (260997/500000)⟩, ⟨156, true, (312869/1000000)⟩, ⟨247, true, (309721/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [61, 2, 89, 10, 41, 27], ⟨36, true, (54493/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [62, 3, 90, 11, 66, 20, 27], ⟨369, false, (206077/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [63, 45, 11, 93, 22, 41], ⟨79, true, (111791/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [62, 72, 0, 19, 44, 21, 22], ⟨357, true, (251543/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [63, 73, 1, 20, 98, 21], ⟨379, true, (181099/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [64, 74, 2, 21, 41, 9, 78], ⟨457, true, (1617/10000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [65, 75, 3, 22, 41, 9, 27], ⟨478, true, (2626/15625)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [66, 76, 4, 23, 47, 9, 32], ⟨578, true, (261351/1000000)⟩⟩]
def state27 : List Endpoint := [⟨578, true, (261351/1000000)⟩, ⟨478, true, (2626/15625)⟩, ⟨457, true, (1617/10000)⟩, ⟨379, true, (181099/1000000)⟩, ⟨357, true, (251543/1000000)⟩, ⟨79, true, (111791/1000000)⟩, ⟨369, false, (206077/500000)⟩, ⟨36, true, (54493/500000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨578, true, (261351/1000000)⟩, ⟨478, true, (2626/15625)⟩, ⟨457, true, (1617/10000)⟩, ⟨379, true, (181099/1000000)⟩, ⟨357, true, (251543/1000000)⟩, ⟨79, true, (111791/1000000)⟩, ⟨369, false, (206077/500000)⟩, ⟨36, true, (54493/500000)⟩, ⟨179, true, (2677/20000)⟩, ⟨247, false, (73671/125000)⟩, ⟨468, true, (37573/250000)⟩, ⟨78, false, (260997/500000)⟩, ⟨156, true, (312869/1000000)⟩, ⟨247, true, (309721/1000000)⟩, ⟨146, false, (645057/1000000)⟩, ⟨56, true, (75319/250000)⟩, ⟨678, true, (51081/500000)⟩, ⟨567, true, (5231/50000)⟩, ⟨467, true, (123721/1000000)⟩, ⟨67, true, (12957/125000)⟩, ⟨359, true, (117179/1000000)⟩, ⟨59, true, (109517/1000000)⟩, ⟨358, true, (50879/500000)⟩, ⟨16, true, (38161/250000)⟩, ⟨127, true, (23707/200000)⟩, ⟨38, true, (6233/62500)⟩, ⟨237, true, (79693/250000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (108279/125000)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10209155138397/15687500000000)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1295153819447/2510000000000)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7852166832669/31375000000000)⟩, ⟨134, true, (116243091/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 18, 20, 21, 23, 24, 27, 28, 30, 31, 32, 35, 41, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [11, 16, 65, 19, 72, 26, 64], ⟨236, true, (16653/125000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [10, 19, 62, 63, 64, 25], ⟨126, true, (64107/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [32, 50, 54, 59, 22, 51, 49], ⟨579, true, (19119/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [17, 49, 21, 51, 66, 1], ⟨127, true, (118541/1000000)⟩⟩, ⟨.polynomial 38, [55, 21], ⟨35, true, (70447/100000)⟩⟩, ⟨.polynomial 39, [22, 21], ⟨58, true, (22301/31250)⟩⟩, ⟨.polynomial 40, [22, 51], ⟨89, true, (175503/250000)⟩⟩, ⟨.polynomial 41, [49, 74, 11], ⟨37, false, (33247/62500)⟩⟩]
def state28 : List Endpoint := [⟨37, false, (33247/62500)⟩, ⟨89, true, (175503/250000)⟩, ⟨58, true, (22301/31250)⟩, ⟨35, true, (70447/100000)⟩, ⟨127, true, (118541/1000000)⟩, ⟨579, true, (19119/200000)⟩, ⟨126, true, (64107/500000)⟩, ⟨236, true, (16653/125000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 42, [15, 31, 61], ⟨13, true, (35463/100000)⟩⟩, ⟨.polynomial 43, [16, 28, 60], ⟨37, true, (152821/500000)⟩⟩, ⟨.polynomial 44, [78, 77, 12], ⟨45, true, (3477/10000)⟩⟩, ⟨.polynomial 45, [80, 76, 21], ⟨48, true, (84073/250000)⟩⟩, ⟨.polynomial 46, [31, 17, 57], ⟨69, true, (308447/1000000)⟩⟩, ⟨.polynomial 47, [12, 74, 64], ⟨237, true, (39903/125000)⟩⟩, ⟨.polynomial 48, [45, 76, 12], ⟨146, false, (322509/500000)⟩⟩, ⟨.polynomial 49, [67, 18, 23], ⟨139, true, (407949/1000000)⟩⟩]
def state29 : List Endpoint := [⟨139, true, (407949/1000000)⟩, ⟨146, false, (322509/500000)⟩, ⟨237, true, (39903/125000)⟩, ⟨69, true, (308447/1000000)⟩, ⟨48, true, (84073/250000)⟩, ⟨45, true, (3477/10000)⟩, ⟨37, true, (152821/500000)⟩, ⟨13, true, (35463/100000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 50, [62, 24, 61], ⟨169, true, (6397/20000)⟩⟩, ⟨.polynomial 2, [12, 82, 42, 32, 54], ⟨36, true, (54513/500000)⟩⟩, ⟨.polynomial 3, [8, 39, 88, 85, 60], ⟨79, true, (55913/500000)⟩⟩, ⟨.polynomial 4, [82, 80, 81, 15, 28], ⟨126, true, (25643/200000)⟩⟩, ⟨.polynomial 58, [92, 42, 15, 84, 54], ⟨38, true, (99801/1000000)⟩⟩, ⟨.polynomial 6, [0, 76, 91, 77, 64], ⟨389, true, (54101/500000)⟩⟩, ⟨.polynomial 10, [16, 71, 43, 72, 62], ⟨589, true, (55473/500000)⟩⟩, ⟨.polynomial 11, [86, 69, 3, 71, 8], ⟨127, true, (29637/250000)⟩⟩]
def state30 : List Endpoint := [⟨127, true, (29637/250000)⟩, ⟨589, true, (55473/500000)⟩, ⟨389, true, (54101/500000)⟩, ⟨38, true, (99801/1000000)⟩, ⟨126, true, (25643/200000)⟩, ⟨79, true, (55913/500000)⟩, ⟨36, true, (54513/500000)⟩, ⟨169, true, (6397/20000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 12, [6, 7, 11, 77, 30], ⟨16, true, (4819/31250)⟩⟩, ⟨.polynomial 13, [4, 75, 19, 81, 64], ⟨358, true, (101853/1000000)⟩⟩, ⟨.polynomial 52, [14, 3, 19, 76, 63], ⟨489, true, (58527/500000)⟩⟩, ⟨.polynomial 54, [93, 4, 20, 74, 54], ⟨59, true, (27393/250000)⟩⟩, ⟨.polynomial 55, [83, 75, 12, 77, 56], ⟨359, true, (5863/50000)⟩⟩, ⟨.polynomial 18, [83, 94, 41, 8, 82, 23, 65], ⟨356, true, (48123/250000)⟩⟩, ⟨.polynomial 19, [83, 23, 13, 9, 14, 95, 66], ⟨369, true, (181961/1000000)⟩⟩, ⟨.polynomial 56, [76, 22, 12, 84, 18, 83, 60], ⟨67, true, (104443/1000000)⟩⟩]
def state31 : List Endpoint := [⟨67, true, (104443/1000000)⟩, ⟨369, true, (181961/1000000)⟩, ⟨356, true, (48123/250000)⟩, ⟨359, true, (5863/50000)⟩, ⟨59, true, (27393/250000)⟩, ⟨489, true, (58527/500000)⟩, ⟨358, true, (101853/1000000)⟩, ⟨16, true, (4819/31250)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 22, [94, 84, 93, 90, 45, 85, 65], ⟨467, true, (30933/250000)⟩⟩, ⟨.polynomial 23, [8, 30, 16, 100, 99, 50, 68], ⟨157, true, (23139/200000)⟩⟩, ⟨.polynomial 24, [29, 79, 5, 2, 6, 85, 75], ⟨567, true, (104789/1000000)⟩⟩, ⟨.polynomial 25, [14, 80, 13, 3, 28, 86, 76], ⟨678, true, (102307/1000000)⟩⟩, ⟨.polynomial 31, [18, 4, 87], ⟨37, true, (306469/1000000)⟩⟩, ⟨.polynomial 34, [104, 5, 2], ⟨56, true, (37779/125000)⟩⟩, ⟨.polynomial 59, [6, 103, 2], ⟨78, true, (1199/4000)⟩⟩, ⟨.polynomial 36, [101, 100, 6], ⟨247, true, (77433/250000)⟩⟩]
def state32 : List Endpoint := [⟨247, true, (77433/250000)⟩, ⟨78, true, (1199/4000)⟩, ⟨56, true, (37779/125000)⟩, ⟨37, true, (306469/1000000)⟩, ⟨678, true, (102307/1000000)⟩, ⟨567, true, (104789/1000000)⟩, ⟨157, true, (23139/200000)⟩, ⟨467, true, (30933/250000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨247, true, (77433/250000)⟩, ⟨78, true, (1199/4000)⟩, ⟨56, true, (37779/125000)⟩, ⟨37, true, (306469/1000000)⟩, ⟨678, true, (102307/1000000)⟩, ⟨567, true, (104789/1000000)⟩, ⟨157, true, (23139/200000)⟩, ⟨467, true, (30933/250000)⟩, ⟨67, true, (104443/1000000)⟩, ⟨369, true, (181961/1000000)⟩, ⟨356, true, (48123/250000)⟩, ⟨359, true, (5863/50000)⟩, ⟨59, true, (27393/250000)⟩, ⟨489, true, (58527/500000)⟩, ⟨358, true, (101853/1000000)⟩, ⟨16, true, (4819/31250)⟩, ⟨127, true, (29637/250000)⟩, ⟨589, true, (55473/500000)⟩, ⟨389, true, (54101/500000)⟩, ⟨38, true, (99801/1000000)⟩, ⟨36, true, (54513/500000)⟩, ⟨169, true, (6397/20000)⟩, ⟨237, true, (39903/125000)⟩, ⟨48, true, (84073/250000)⟩, ⟨45, true, (3477/10000)⟩, ⟨37, false, (33247/62500)⟩, ⟨89, true, (175503/250000)⟩, ⟨58, true, (22301/31250)⟩, ⟨35, true, (70447/100000)⟩, ⟨578, true, (261351/1000000)⟩, ⟨478, true, (2626/15625)⟩, ⟨457, true, (1617/10000)⟩, ⟨357, true, (251543/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (108279/125000)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10209155138397/15687500000000)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1295153819447/2510000000000)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7852166832669/31375000000000)⟩, ⟨134, true, (116243091/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 28, 29, 32, 33, 34, 35, 40, 41, 42, 44, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 37, [6, 5, 52], ⟨156, true, (78371/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [49, 33, 74, 4, 20, 44], ⟨78, false, (260681/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [27, 59, 10, 22, 26, 67, 33], ⟨456, true, (170529/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [28, 60, 11, 23, 26, 65, 33], ⟨468, true, (75459/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [29, 61, 12, 24, 31, 18, 33], ⟨568, true, (120749/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [51, 36, 78, 79, 55, 43], ⟨247, false, (117863/200000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [50, 11, 14, 79, 78, 59, 27], ⟨179, true, (26777/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [50, 2, 78, 9, 35, 26], ⟨36, true, (2729/25000)⟩⟩]
def state33 : List Endpoint := [⟨36, true, (2729/25000)⟩, ⟨179, true, (26777/200000)⟩, ⟨247, false, (117863/200000)⟩, ⟨568, true, (120749/500000)⟩, ⟨468, true, (75459/500000)⟩, ⟨456, true, (170529/1000000)⟩, ⟨78, false, (260681/500000)⟩, ⟨156, true, (78371/250000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [51, 3, 79, 10, 55, 19, 26], ⟨369, false, (12847/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [52, 38, 10, 82, 21, 35], ⟨79, true, (55979/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [51, 61, 0, 18, 38, 20, 21], ⟨357, true, (31471/125000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [52, 62, 1, 19, 87, 20], ⟨379, true, (453/2500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [53, 63, 2, 20, 36, 9, 67], ⟨457, true, (40517/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [54, 64, 3, 21, 36, 9, 26], ⟨478, true, (168653/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [55, 65, 4, 22, 41, 9, 31], ⟨578, true, (130871/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 19, 86, 23, 93, 37, 85], ⟨236, true, (133353/1000000)⟩⟩]
def state34 : List Endpoint := [⟨236, true, (133353/1000000)⟩, ⟨578, true, (130871/500000)⟩, ⟨478, true, (168653/1000000)⟩, ⟨457, true, (40517/250000)⟩, ⟨379, true, (453/2500)⟩, ⟨357, true, (31471/125000)⟩, ⟨79, true, (55979/500000)⟩, ⟨369, false, (12847/31250)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [10, 23, 83, 84, 85, 32], ⟨126, true, (32057/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 71, 75, 80, 28, 72, 70], ⟨579, true, (23901/250000)⟩⟩, ⟨.polynomial 38, [75, 23], ⟨35, true, (704639/1000000)⟩⟩, ⟨.polynomial 39, [24, 23], ⟨58, true, (356973/500000)⟩⟩, ⟨.polynomial 40, [24, 71], ⟨89, true, (702157/1000000)⟩⟩, ⟨.polynomial 41, [69, 94, 10], ⟨37, false, (531727/1000000)⟩⟩, ⟨.polynomial 42, [14, 37, 81], ⟨13, true, (22273/62500)⟩⟩, ⟨.polynomial 44, [97, 96, 10], ⟨45, true, (87017/250000)⟩⟩]
def state35 : List Endpoint := [⟨45, true, (87017/250000)⟩, ⟨13, true, (22273/62500)⟩, ⟨37, false, (531727/1000000)⟩, ⟨89, true, (702157/1000000)⟩, ⟨58, true, (356973/500000)⟩, ⟨35, true, (704639/1000000)⟩, ⟨579, true, (23901/250000)⟩, ⟨126, true, (32057/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 45, [99, 95, 20], ⟨48, true, (168459/500000)⟩⟩, ⟨.polynomial 46, [33, 15, 76], ⟨69, true, (309401/1000000)⟩⟩, ⟨.polynomial 47, [10, 93, 83], ⟨237, true, (319353/1000000)⟩⟩, ⟨.polynomial 48, [64, 95, 10], ⟨146, false, (161251/250000)⟩⟩, ⟨.polynomial 49, [86, 16, 21], ⟨139, true, (81617/200000)⟩⟩, ⟨.polynomial 50, [81, 22, 80], ⟨169, true, (63977/200000)⟩⟩, ⟨.polynomial 2, [11, 101, 49, 32, 73], ⟨36, true, (54589/500000)⟩⟩, ⟨.polynomial 60, [104, 10, 43, 32, 74], ⟨79, true, (55987/500000)⟩⟩]
def state36 : List Endpoint := [⟨79, true, (55987/500000)⟩, ⟨36, true, (54589/500000)⟩, ⟨169, true, (63977/200000)⟩, ⟨139, true, (81617/200000)⟩, ⟨146, false, (161251/250000)⟩, ⟨237, true, (319353/1000000)⟩, ⟨69, true, (309401/1000000)⟩, ⟨48, true, (168459/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨79, true, (55987/500000)⟩, ⟨36, true, (54589/500000)⟩, ⟨169, true, (63977/200000)⟩, ⟨139, true, (81617/200000)⟩, ⟨146, false, (161251/250000)⟩, ⟨237, true, (319353/1000000)⟩, ⟨69, true, (309401/1000000)⟩, ⟨48, true, (168459/500000)⟩, ⟨45, true, (87017/250000)⟩, ⟨13, true, (22273/62500)⟩, ⟨37, false, (531727/1000000)⟩, ⟨89, true, (702157/1000000)⟩, ⟨58, true, (356973/500000)⟩, ⟨35, true, (704639/1000000)⟩, ⟨579, true, (23901/250000)⟩, ⟨126, true, (32057/250000)⟩, ⟨578, true, (130871/500000)⟩, ⟨478, true, (168653/1000000)⟩, ⟨457, true, (40517/250000)⟩, ⟨357, true, (31471/125000)⟩, ⟨369, false, (12847/31250)⟩, ⟨156, true, (78371/250000)⟩, ⟨247, true, (77433/250000)⟩, ⟨567, true, (104789/1000000)⟩, ⟨59, true, (27393/250000)⟩, ⟨358, true, (101853/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨134, false, (108279/125000)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨123, false, (10209155138397/15687500000000)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1295153819447/2510000000000)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (7852166832669/31375000000000)⟩, ⟨134, true, (116243091/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 31, 32, 37, 44, 46, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 58, [71, 25, 13, 63, 33], ⟨38, true, (49917/500000)⟩⟩, ⟨.polynomial 6, [0, 55, 70, 56, 43], ⟨389, true, (27053/250000)⟩⟩, ⟨.polynomial 10, [14, 50, 26, 51, 41], ⟨589, true, (22199/200000)⟩⟩, ⟨.polynomial 11, [65, 48, 18, 50, 7], ⟨127, true, (118553/1000000)⟩⟩, ⟨.polynomial 12, [5, 6, 10, 56, 24], ⟨16, true, (30989/200000)⟩⟩, ⟨.polynomial 13, [4, 54, 17, 60, 43], ⟨358, true, (12737/125000)⟩⟩, ⟨.polynomial 52, [13, 3, 17, 55, 42], ⟨489, true, (117167/1000000)⟩⟩, ⟨.polynomial 54, [72, 4, 18, 53, 33], ⟨59, true, (54799/500000)⟩⟩]
def state37 : List Endpoint := [⟨59, true, (54799/500000)⟩, ⟨489, true, (117167/1000000)⟩, ⟨358, true, (12737/125000)⟩, ⟨16, true, (30989/200000)⟩, ⟨127, true, (118553/1000000)⟩, ⟨589, true, (22199/200000)⟩, ⟨389, true, (27053/250000)⟩, ⟨38, true, (49917/500000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 55, [62, 54, 11, 56, 35], ⟨359, true, (23457/200000)⟩⟩, ⟨.polynomial 18, [62, 73, 30, 8, 61, 21, 44], ⟨356, true, (48157/250000)⟩⟩, ⟨.polynomial 19, [62, 21, 12, 9, 13, 74, 45], ⟨369, true, (36403/200000)⟩⟩, ⟨.polynomial 56, [55, 20, 11, 63, 17, 62, 39], ⟨67, true, (52413/500000)⟩⟩, ⟨.polynomial 22, [73, 63, 72, 69, 34, 64, 44], ⟨467, true, (61867/500000)⟩⟩, ⟨.polynomial 23, [8, 27, 15, 79, 78, 36, 47], ⟨157, true, (115889/1000000)⟩⟩, ⟨.polynomial 24, [27, 58, 5, 2, 6, 64, 54], ⟨567, true, (104867/1000000)⟩⟩, ⟨.polynomial 25, [14, 59, 13, 3, 26, 65, 55], ⟨678, true, (102377/1000000)⟩⟩]
def state38 : List Endpoint := [⟨678, true, (102377/1000000)⟩, ⟨567, true, (104867/1000000)⟩, ⟨157, true, (115889/1000000)⟩, ⟨467, true, (61867/500000)⟩, ⟨67, true, (52413/500000)⟩, ⟨369, true, (36403/200000)⟩, ⟨356, true, (48157/250000)⟩, ⟨359, true, (23457/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 31, [17, 4, 66], ⟨37, true, (76751/250000)⟩⟩, ⟨.polynomial 34, [83, 5, 2], ⟨56, true, (302693/1000000)⟩⟩, ⟨.polynomial 59, [6, 82, 2], ⟨78, true, (300203/1000000)⟩⟩, ⟨.polynomial 37, [5, 4, 64], ⟨156, true, (78439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [61, 39, 86, 3, 19, 56], ⟨78, false, (260567/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [31, 71, 9, 22, 29, 79, 39], ⟨456, true, (1707/10000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [32, 72, 10, 23, 29, 77, 39], ⟨468, true, (30239/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [33, 73, 11, 24, 35, 17, 39], ⟨568, true, (48353/200000)⟩⟩]
def state39 : List Endpoint := [⟨568, true, (48353/200000)⟩, ⟨468, true, (30239/200000)⟩, ⟨456, true, (1707/10000)⟩, ⟨78, false, (260567/500000)⟩, ⟨156, true, (78439/250000)⟩, ⟨78, true, (300203/1000000)⟩, ⟨56, true, (302693/1000000)⟩, ⟨37, true, (76751/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [63, 42, 90, 91, 67, 55], ⟨247, false, (589297/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [62, 10, 13, 91, 90, 71, 27], ⟨179, true, (33473/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [62, 2, 90, 8, 39, 25], ⟨36, true, (54621/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [63, 3, 91, 9, 67, 18, 25], ⟨369, false, (2053/5000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [64, 44, 9, 94, 20, 39], ⟨79, true, (112039/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [63, 73, 0, 17, 42, 19, 20], ⟨357, true, (251861/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [64, 74, 1, 18, 99, 19], ⟨379, true, (45311/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [65, 75, 2, 19, 39, 9, 79], ⟨457, true, (40549/250000)⟩⟩]
def state40 : List Endpoint := [⟨457, true, (40549/250000)⟩, ⟨379, true, (45311/250000)⟩, ⟨357, true, (251861/1000000)⟩, ⟨79, true, (112039/1000000)⟩, ⟨369, false, (2053/5000)⟩, ⟨36, true, (54621/500000)⟩, ⟨179, true, (33473/250000)⟩, ⟨247, false, (589297/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [66, 76, 3, 20, 39, 9, 25], ⟨478, true, (168913/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [67, 77, 4, 21, 45, 9, 30], ⟨578, true, (130959/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 18, 98, 22, 105, 39, 97], ⟨236, true, (66697/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [10, 22, 95, 96, 97, 31], ⟨126, true, (128233/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [65, 83, 87, 92, 27, 84, 82], ⟨579, true, (95607/1000000)⟩⟩, ⟨.polynomial 38, [87, 22], ⟨35, true, (704717/1000000)⟩⟩, ⟨.polynomial 39, [23, 22], ⟨58, true, (357047/500000)⟩⟩, ⟨.polynomial 40, [23, 83], ⟨89, true, (702227/1000000)⟩⟩]
def state41 : List Endpoint := [⟨89, true, (702227/1000000)⟩, ⟨58, true, (357047/500000)⟩, ⟨35, true, (704717/1000000)⟩, ⟨579, true, (95607/1000000)⟩, ⟨126, true, (128233/1000000)⟩, ⟨236, true, (66697/500000)⟩, ⟨578, true, (130959/500000)⟩, ⟨478, true, (168913/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨89, true, (702227/1000000)⟩, ⟨58, true, (357047/500000)⟩, ⟨35, true, (704717/1000000)⟩, ⟨579, true, (95607/1000000)⟩, ⟨126, true, (128233/1000000)⟩, ⟨236, true, (66697/500000)⟩, ⟨578, true, (130959/500000)⟩, ⟨478, true, (168913/1000000)⟩, ⟨457, true, (40549/250000)⟩, ⟨379, true, (45311/250000)⟩, ⟨357, true, (251861/1000000)⟩, ⟨79, true, (112039/1000000)⟩, ⟨369, false, (2053/5000)⟩, ⟨36, true, (54621/500000)⟩, ⟨179, true, (33473/250000)⟩, ⟨468, true, (30239/200000)⟩, ⟨156, true, (78439/250000)⟩, ⟨78, true, (300203/1000000)⟩, ⟨56, true, (302693/1000000)⟩, ⟨567, true, (104867/1000000)⟩, ⟨467, true, (61867/500000)⟩, ⟨67, true, (52413/500000)⟩, ⟨59, true, (54799/500000)⟩, ⟨358, true, (12737/125000)⟩, ⟨16, true, (30989/200000)⟩, ⟨38, true, (49917/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨56, false, (1295153819447/2510000000000)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 22, 25, 27, 28, 32, 34, 35, 39, 66, 67, 68, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 41, [39, 62, 10], ⟨37, false, (265817/500000)⟩⟩, ⟨.polynomial 42, [14, 25, 51], ⟨13, true, (357187/1000000)⟩⟩, ⟨.polynomial 44, [65, 64, 10], ⟨45, true, (87049/250000)⟩⟩, ⟨.polynomial 45, [67, 63, 18], ⟨48, true, (67439/200000)⟩⟩, ⟨.polynomial 46, [25, 15, 46], ⟨69, true, (61973/200000)⟩⟩, ⟨.polynomial 47, [10, 61, 53], ⟨237, true, (159697/500000)⟩⟩, ⟨.polynomial 48, [35, 63, 10], ⟨146, false, (644999/1000000)⟩⟩, ⟨.polynomial 49, [56, 16, 21], ⟨139, true, (51017/125000)⟩⟩]
def state42 : List Endpoint := [⟨139, true, (51017/125000)⟩, ⟨146, false, (644999/1000000)⟩, ⟨237, true, (159697/500000)⟩, ⟨69, true, (61973/200000)⟩, ⟨48, true, (67439/200000)⟩, ⟨45, true, (87049/250000)⟩, ⟨13, true, (357187/1000000)⟩, ⟨37, false, (265817/500000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 50, [51, 22, 50], ⟨169, true, (79973/250000)⟩⟩, ⟨.polynomial 2, [11, 69, 34, 27, 43], ⟨36, true, (437/4000)⟩⟩, ⟨.polynomial 60, [72, 10, 32, 27, 44], ⟨79, true, (112047/1000000)⟩⟩, ⟨.polynomial 58, [78, 34, 13, 70, 42], ⟨38, true, (99849/1000000)⟩⟩, ⟨.polynomial 6, [0, 64, 77, 65, 52], ⟨389, true, (13527/125000)⟩⟩, ⟨.polynomial 10, [14, 59, 35, 60, 50], ⟨589, true, (111019/1000000)⟩⟩, ⟨.polynomial 11, [72, 57, 18, 59, 7], ⟨127, true, (59277/500000)⟩⟩, ⟨.polynomial 12, [5, 6, 10, 65, 27], ⟨16, true, (77649/500000)⟩⟩]
def state43 : List Endpoint := [⟨16, true, (77649/500000)⟩, ⟨127, true, (59277/500000)⟩, ⟨589, true, (111019/1000000)⟩, ⟨389, true, (13527/125000)⟩, ⟨38, true, (99849/1000000)⟩, ⟨79, true, (112047/1000000)⟩, ⟨36, true, (437/4000)⟩, ⟨169, true, (79973/250000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 13, [4, 63, 17, 69, 52], ⟨358, true, (101917/1000000)⟩⟩, ⟨.polynomial 52, [13, 3, 17, 64, 51], ⟨489, true, (117219/1000000)⟩⟩, ⟨.polynomial 54, [79, 4, 18, 62, 44], ⟨59, true, (109611/1000000)⟩⟩, ⟨.polynomial 55, [71, 63, 11, 65, 46], ⟨359, true, (58647/500000)⟩⟩, ⟨.polynomial 18, [71, 80, 36, 8, 70, 21, 53], ⟨356, true, (192689/1000000)⟩⟩, ⟨.polynomial 19, [71, 21, 12, 9, 13, 81, 54], ⟨369, true, (91019/500000)⟩⟩, ⟨.polynomial 56, [64, 20, 11, 72, 17, 71, 50], ⟨67, true, (6563/62500)⟩⟩, ⟨.polynomial 23, [7, 26, 14, 85, 84, 42, 55], ⟨157, true, (115979/1000000)⟩⟩]
def state44 : List Endpoint := [⟨157, true, (115979/1000000)⟩, ⟨67, true, (6563/62500)⟩, ⟨369, true, (91019/500000)⟩, ⟨356, true, (192689/1000000)⟩, ⟨359, true, (58647/500000)⟩, ⟨59, true, (109611/1000000)⟩, ⟨489, true, (117219/1000000)⟩, ⟨358, true, (101917/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 24, [26, 66, 4, 1, 5, 72, 62], ⟨567, true, (13113/125000)⟩⟩, ⟨.polynomial 25, [13, 67, 12, 2, 25, 73, 63], ⟨678, true, (102411/1000000)⟩⟩, ⟨.polynomial 31, [16, 3, 74], ⟨37, true, (153629/500000)⟩⟩, ⟨.polynomial 34, [89, 4, 2], ⟨56, true, (4733/15625)⟩⟩, ⟨.polynomial 59, [5, 88, 2], ⟨78, true, (300419/1000000)⟩⟩, ⟨.polynomial 37, [5, 4, 72], ⟨156, true, (313883/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [69, 40, 92, 3, 18, 64], ⟨78, false, (521039/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [30, 79, 8, 21, 28, 85, 39], ⟨456, true, (85381/500000)⟩⟩]
def state45 : List Endpoint := [⟨456, true, (85381/500000)⟩, ⟨78, false, (521039/1000000)⟩, ⟨156, true, (313883/1000000)⟩, ⟨78, true, (300419/1000000)⟩, ⟨56, true, (4733/15625)⟩, ⟨37, true, (153629/500000)⟩, ⟨678, true, (102411/1000000)⟩, ⟨567, true, (13113/125000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [31, 80, 9, 22, 28, 85, 39], ⟨468, true, (151317/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [32, 81, 10, 23, 34, 16, 39], ⟨568, true, (120943/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [71, 42, 96, 97, 75, 64], ⟨247, false, (589291/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [70, 10, 12, 97, 96, 79, 26], ⟨179, true, (133893/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [70, 2, 96, 8, 38, 24], ⟨36, true, (683/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [71, 3, 97, 9, 75, 17, 24], ⟨369, false, (410361/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [72, 44, 9, 100, 19, 38], ⟨79, true, (56039/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [71, 81, 0, 16, 41, 18, 19], ⟨357, true, (251903/1000000)⟩⟩]
def state46 : List Endpoint := [⟨357, true, (251903/1000000)⟩, ⟨79, true, (56039/500000)⟩, ⟨369, false, (410361/1000000)⟩, ⟨36, true, (683/6250)⟩, ⟨179, true, (133893/1000000)⟩, ⟨247, false, (589291/1000000)⟩, ⟨568, true, (120943/500000)⟩, ⟨468, true, (151317/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨357, true, (251903/1000000)⟩, ⟨79, true, (56039/500000)⟩, ⟨369, false, (410361/1000000)⟩, ⟨36, true, (683/6250)⟩, ⟨179, true, (133893/1000000)⟩, ⟨247, false, (589291/1000000)⟩, ⟨568, true, (120943/500000)⟩, ⟨468, true, (151317/1000000)⟩, ⟨456, true, (85381/500000)⟩, ⟨78, false, (521039/1000000)⟩, ⟨156, true, (313883/1000000)⟩, ⟨78, true, (300419/1000000)⟩, ⟨56, true, (4733/15625)⟩, ⟨678, true, (102411/1000000)⟩, ⟨567, true, (13113/125000)⟩, ⟨67, true, (6563/62500)⟩, ⟨369, true, (91019/500000)⟩, ⟨59, true, (109611/1000000)⟩, ⟨489, true, (117219/1000000)⟩, ⟨358, true, (101917/1000000)⟩, ⟨16, true, (77649/500000)⟩, ⟨127, true, (59277/500000)⟩, ⟨589, true, (111019/1000000)⟩, ⟨38, true, (99849/1000000)⟩, ⟨237, true, (159697/500000)⟩, ⟨48, true, (67439/200000)⟩, ⟨45, true, (87049/250000)⟩, ⟨58, true, (357047/500000)⟩, ⟨467, true, (61867/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨124, false, (108279/125000)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (12198036193/25000000000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 21, 22, 23, 24, 25, 26, 28, 34, 36, 37, 41, 60, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [35, 44, 1, 15, 66, 16], ⟨379, true, (36253/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [36, 45, 2, 16, 27, 9, 49], ⟨457, true, (81121/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [37, 46, 3, 17, 27, 9, 20], ⟨478, true, (169029/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [38, 47, 4, 18, 30, 9, 25], ⟨578, true, (262001/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [13, 17, 65, 19, 72, 28, 64], ⟨236, true, (4169/31250)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [10, 33, 62, 63, 64, 26], ⟨126, true, (64117/500000)⟩⟩, ⟨.polynomial 38, [56, 20], ⟨35, true, (352377/500000)⟩⟩, ⟨.polynomial 39, [21, 20], ⟨58, true, (142833/200000)⟩⟩]
def state47 : List Endpoint := [⟨58, true, (142833/200000)⟩, ⟨35, true, (352377/500000)⟩, ⟨126, true, (64117/500000)⟩, ⟨236, true, (4169/31250)⟩, ⟨578, true, (262001/1000000)⟩, ⟨478, true, (169029/1000000)⟩, ⟨457, true, (81121/500000)⟩, ⟨379, true, (36253/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 40, [21, 52], ⟨89, true, (702261/1000000)⟩⟩, ⟨.polynomial 41, [50, 72, 9], ⟨37, false, (66449/125000)⟩⟩, ⟨.polynomial 42, [13, 30, 62], ⟨13, true, (178789/500000)⟩⟩, ⟨.polynomial 45, [76, 72, 18], ⟨48, true, (337317/1000000)⟩⟩, ⟨.polynomial 46, [27, 13, 56], ⟨69, true, (155043/500000)⟩⟩, ⟨.polynomial 47, [8, 70, 63], ⟨237, true, (19963/62500)⟩⟩, ⟨.polynomial 48, [46, 72, 8], ⟨146, false, (322499/500000)⟩⟩, ⟨.polynomial 49, [66, 14, 19], ⟨139, true, (204079/500000)⟩⟩]
def state48 : List Endpoint := [⟨139, true, (204079/500000)⟩, ⟨146, false, (322499/500000)⟩, ⟨237, true, (19963/62500)⟩, ⟨69, true, (155043/500000)⟩, ⟨48, true, (337317/1000000)⟩, ⟨13, true, (178789/500000)⟩, ⟨37, false, (66449/125000)⟩, ⟨89, true, (702261/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 50, [61, 20, 60], ⟨169, true, (319893/1000000)⟩⟩, ⟨.polynomial 2, [10, 78, 40, 29, 54], ⟨36, true, (27321/250000)⟩⟩, ⟨.polynomial 60, [81, 9, 35, 29, 55], ⟨79, true, (56041/500000)⟩⟩, ⟨.polynomial 58, [87, 38, 12, 79, 53], ⟨38, true, (6241/62500)⟩⟩, ⟨.polynomial 6, [0, 74, 86, 75, 62], ⟨389, true, (108219/1000000)⟩⟩, ⟨.polynomial 10, [13, 69, 38, 70, 60], ⟨589, true, (11103/100000)⟩⟩, ⟨.polynomial 11, [81, 67, 16, 69, 7], ⟨127, true, (23711/200000)⟩⟩, ⟨.polynomial 12, [5, 6, 10, 75, 25], ⟨16, true, (77733/500000)⟩⟩]
def state49 : List Endpoint := [⟨16, true, (77733/500000)⟩, ⟨127, true, (23711/200000)⟩, ⟨589, true, (11103/100000)⟩, ⟨389, true, (108219/1000000)⟩, ⟨38, true, (6241/62500)⟩, ⟨79, true, (56041/500000)⟩, ⟨36, true, (27321/250000)⟩, ⟨169, true, (319893/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 13, [4, 73, 16, 79, 62], ⟨358, true, (101927/1000000)⟩⟩, ⟨.polynomial 52, [13, 3, 16, 74, 62], ⟨489, true, (58621/500000)⟩⟩, ⟨.polynomial 54, [88, 4, 17, 72, 55], ⟨59, true, (109617/1000000)⟩⟩, ⟨.polynomial 55, [81, 73, 11, 75, 57], ⟨359, true, (58649/500000)⟩⟩, ⟨.polynomial 18, [81, 89, 38, 8, 80, 20, 64], ⟨356, true, (96359/500000)⟩⟩, ⟨.polynomial 19, [81, 20, 12, 9, 13, 90, 65], ⟨369, true, (5689/31250)⟩⟩, ⟨.polynomial 56, [74, 19, 11, 82, 17, 81, 61], ⟨67, true, (13137/125000)⟩⟩, ⟨.polynomial 24, [24, 75, 3, 0, 4, 81, 71], ⟨567, true, (104921/1000000)⟩⟩]
def state50 : List Endpoint := [⟨567, true, (104921/1000000)⟩, ⟨67, true, (13137/125000)⟩, ⟨369, true, (5689/31250)⟩, ⟨356, true, (96359/500000)⟩, ⟨359, true, (58649/500000)⟩, ⟨59, true, (109617/1000000)⟩, ⟨489, true, (58621/500000)⟩, ⟨358, true, (101927/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨567, true, (104921/1000000)⟩, ⟨67, true, (13137/125000)⟩, ⟨369, true, (5689/31250)⟩, ⟨356, true, (96359/500000)⟩, ⟨359, true, (58649/500000)⟩, ⟨59, true, (109617/1000000)⟩, ⟨489, true, (58621/500000)⟩, ⟨358, true, (101927/1000000)⟩, ⟨16, true, (77733/500000)⟩, ⟨127, true, (23711/200000)⟩, ⟨589, true, (11103/100000)⟩, ⟨389, true, (108219/1000000)⟩, ⟨38, true, (6241/62500)⟩, ⟨36, true, (27321/250000)⟩, ⟨169, true, (319893/1000000)⟩, ⟨237, true, (19963/62500)⟩, ⟨48, true, (337317/1000000)⟩, ⟨37, false, (66449/125000)⟩, ⟨89, true, (702261/1000000)⟩, ⟨58, true, (142833/200000)⟩, ⟨35, true, (352377/500000)⟩, ⟨578, true, (262001/1000000)⟩, ⟨478, true, (169029/1000000)⟩, ⟨457, true, (81121/500000)⟩, ⟨357, true, (251903/1000000)⟩, ⟨179, true, (133893/1000000)⟩, ⟨467, true, (61867/500000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨245, false, (69/100)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨24, false, (164300896597/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 18, 20, 22, 23, 24, 25, 28, 29, 30, 32, 36, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 25, [12, 41, 11, 1, 18, 46, 37], ⟨678, true, (102427/1000000)⟩⟩, ⟨.polynomial 31, [14, 2, 47], ⟨37, true, (15369/50000)⟩⟩, ⟨.polynomial 34, [60, 3, 2], ⟨56, true, (303017/1000000)⟩⟩, ⟨.polynomial 59, [4, 59, 2], ⟨78, true, (300523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [42, 28, 62, 2, 16, 38], ⟨78, false, (130249/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [22, 51, 6, 18, 21, 55, 27], ⟨468, true, (37843/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [23, 52, 7, 19, 25, 13, 27], ⟨568, true, (241943/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [43, 30, 65, 66, 47, 37], ⟨247, false, (589289/1000000)⟩⟩]
def state51 : List Endpoint := [⟨247, false, (589289/1000000)⟩, ⟨568, true, (241943/1000000)⟩, ⟨468, true, (37843/250000)⟩, ⟨78, false, (130249/250000)⟩, ⟨78, true, (300523/1000000)⟩, ⟨56, true, (303017/1000000)⟩, ⟨37, true, (15369/50000)⟩, ⟨678, true, (102427/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [42, 1, 64, 5, 28, 20], ⟨36, true, (109299/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [43, 2, 65, 6, 46, 13, 20], ⟨369, false, (205123/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [44, 31, 6, 68, 15, 28], ⟨79, true, (112097/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [43, 52, 0, 12, 31, 14, 15], ⟨357, true, (125961/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [44, 53, 1, 13, 73, 14], ⟨379, true, (90637/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,8, true⟩, [45, 54, 2, 14, 29, 7, 19], ⟨478, true, (169081/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [46, 55, 3, 15, 33, 7, 24], ⟨578, true, (6551/25000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [10, 14, 71, 16, 78, 30, 70], ⟨236, true, (66707/500000)⟩⟩]
def state52 : List Endpoint := [⟨236, true, (66707/500000)⟩, ⟨578, true, (6551/25000)⟩, ⟨478, true, (169081/1000000)⟩, ⟨379, true, (90637/500000)⟩, ⟨357, true, (125961/500000)⟩, ⟨79, true, (112097/1000000)⟩, ⟨369, false, (205123/500000)⟩, ⟨36, true, (109299/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [8, 42, 68, 69, 70, 25], ⟨126, true, (25647/200000)⟩⟩, ⟨.polynomial 38, [63, 17], ⟨35, true, (704771/1000000)⟩⟩, ⟨.polynomial 39, [18, 17], ⟨58, true, (357099/500000)⟩⟩, ⟨.polynomial 40, [18, 60], ⟨89, true, (702277/1000000)⟩⟩, ⟨.polynomial 41, [58, 78, 8], ⟨37, false, (531573/1000000)⟩⟩, ⟨.polynomial 42, [12, 29, 69], ⟨13, true, (71553/200000)⟩⟩, ⟨.polynomial 45, [82, 78, 16], ⟨48, true, (84343/250000)⟩⟩, ⟨.polynomial 46, [24, 12, 64], ⟨69, true, (310193/1000000)⟩⟩]
def state53 : List Endpoint := [⟨69, true, (310193/1000000)⟩, ⟨48, true, (84343/250000)⟩, ⟨13, true, (71553/200000)⟩, ⟨37, false, (531573/1000000)⟩, ⟨89, true, (702277/1000000)⟩, ⟨58, true, (357099/500000)⟩, ⟨35, true, (704771/1000000)⟩, ⟨126, true, (25647/200000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨69, true, (310193/1000000)⟩, ⟨48, true, (84343/250000)⟩, ⟨13, true, (71553/200000)⟩, ⟨37, false, (531573/1000000)⟩, ⟨89, true, (702277/1000000)⟩, ⟨58, true, (357099/500000)⟩, ⟨35, true, (704771/1000000)⟩, ⟨126, true, (25647/200000)⟩, ⟨236, true, (66707/500000)⟩, ⟨578, true, (6551/25000)⟩, ⟨478, true, (169081/1000000)⟩, ⟨379, true, (90637/500000)⟩, ⟨357, true, (125961/500000)⟩, ⟨369, false, (205123/500000)⟩, ⟨78, true, (300523/1000000)⟩, ⟨56, true, (303017/1000000)⟩, ⟨59, true, (109617/1000000)⟩, ⟨358, true, (101927/1000000)⟩, ⟨38, true, (6241/62500)⟩, ⟨169, true, (319893/1000000)⟩, ⟨179, true, (133893/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨149, false, (88256647/171875000)⟩, ⟨139, false, (69/100)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨69, false, (23524713777189/50200000000000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨48, false, (23303029/31375000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (10258261/12550000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (3306265771453/13805000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 20, 21, 29, 31, 36, 38, 49, 51, 52, 53, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 85, 86, 87] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 47, [8, 44, 38], ⟨237, true, (159707/500000)⟩⟩, ⟨.polynomial 49, [40, 12, 21], ⟨139, true, (408167/1000000)⟩⟩, ⟨.polynomial 2, [8, 49, 20, 17, 29], ⟨36, true, (109301/1000000)⟩⟩, ⟨.polynomial 60, [52, 7, 19, 17, 30], ⟨79, true, (112099/1000000)⟩⟩, ⟨.polynomial 58, [57, 21, 10, 50, 28], ⟨38, true, (4993/50000)⟩⟩, ⟨.polynomial 6, [0, 46, 56, 47, 37], ⟨389, true, (5411/50000)⟩⟩, ⟨.polynomial 10, [11, 42, 22, 43, 35], ⟨589, true, (22207/200000)⟩⟩, ⟨.polynomial 12, [4, 26, 7, 47, 20], ⟨16, true, (155547/1000000)⟩⟩]
def state54 : List Endpoint := [⟨16, true, (155547/1000000)⟩, ⟨589, true, (22207/200000)⟩, ⟨389, true, (5411/50000)⟩, ⟨38, true, (4993/50000)⟩, ⟨79, true, (112099/1000000)⟩, ⟨36, true, (109301/1000000)⟩, ⟨139, true, (408167/1000000)⟩, ⟨237, true, (159707/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 13, [3, 45, 13, 50, 36], ⟨358, true, (101931/1000000)⟩⟩, ⟨.polynomial 54, [57, 2, 13, 43, 30], ⟨59, true, (5481/50000)⟩⟩, ⟨.polynomial 55, [51, 44, 8, 46, 32], ⟨359, true, (1173/10000)⟩⟩, ⟨.polynomial 19, [51, 15, 30, 6, 9, 58, 37], ⟨369, true, (182053/1000000)⟩⟩, ⟨.polynomial 56, [45, 14, 8, 52, 12, 51, 35], ⟨67, true, (52569/500000)⟩⟩, ⟨.polynomial 24, [19, 46, 2, 0, 3, 51, 43], ⟨567, true, (10493/100000)⟩⟩, ⟨.polynomial 25, [9, 47, 8, 1, 18, 52, 44], ⟨678, true, (20487/200000)⟩⟩, ⟨.polynomial 31, [12, 2, 53], ⟨37, true, (307439/1000000)⟩⟩]
def state55 : List Endpoint := [⟨37, true, (307439/1000000)⟩, ⟨678, true, (20487/200000)⟩, ⟨567, true, (10493/100000)⟩, ⟨67, true, (52569/500000)⟩, ⟨369, true, (182053/1000000)⟩, ⟨359, true, (1173/10000)⟩, ⟨59, true, (5481/50000)⟩, ⟨358, true, (101931/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 34, [65, 3, 2], ⟨56, true, (75767/250000)⟩⟩, ⟨.polynomial 59, [4, 64, 2], ⟨78, true, (300573/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [49, 30, 67, 2, 13, 45], ⟨78, false, (520977/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [22, 57, 6, 16, 20, 61, 29], ⟨468, true, (151397/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,8, true⟩, [23, 58, 7, 17, 25, 11, 29], ⟨568, true, (241969/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [48, 0, 68, 4, 27, 16], ⟨36, true, (27327/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,9, true⟩, [49, 1, 69, 5, 52, 11, 16], ⟨369, false, (41019/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [50, 32, 5, 72, 13, 27], ⟨79, true, (56053/500000)⟩⟩]
def state56 : List Endpoint := [⟨79, true, (56053/500000)⟩, ⟨369, false, (41019/100000)⟩, ⟨36, true, (27327/250000)⟩, ⟨568, true, (241969/1000000)⟩, ⟨468, true, (151397/1000000)⟩, ⟨78, false, (520977/1000000)⟩, ⟨78, true, (300573/1000000)⟩, ⟨56, true, (75767/250000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [49, 57, 0, 11, 75, 12], ⟨379, true, (181279/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 5,8, true⟩, [50, 58, 1, 12, 30, 4, 18], ⟨578, true, (131029/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 2,3, false⟩, [7, 11, 73, 13, 79, 25, 72], ⟨236, true, (133417/1000000)⟩⟩, ⟨.polynomial 38, [65, 13], ⟨35, true, (35239/50000)⟩⟩, ⟨.polynomial 39, [14, 13], ⟨58, true, (142843/200000)⟩⟩, ⟨.polynomial 40, [14, 62], ⟨89, true, (140457/200000)⟩⟩, ⟨.polynomial 42, [8, 22, 70], ⟨13, true, (71571/200000)⟩⟩, ⟨.polynomial 45, [81, 78, 11], ⟨48, true, (337397/1000000)⟩⟩]
def state57 : List Endpoint := [⟨48, true, (337397/1000000)⟩, ⟨13, true, (71571/200000)⟩, ⟨89, true, (140457/200000)⟩, ⟨58, true, (142843/200000)⟩, ⟨35, true, (35239/50000)⟩, ⟨236, true, (133417/1000000)⟩, ⟨578, true, (131029/500000)⟩, ⟨379, true, (181279/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def kept58 : List Endpoint := [⟨48, true, (337397/1000000)⟩, ⟨13, true, (71571/200000)⟩, ⟨89, true, (140457/200000)⟩, ⟨58, true, (142843/200000)⟩, ⟨35, true, (35239/50000)⟩, ⟨236, true, (133417/1000000)⟩, ⟨578, true, (131029/500000)⟩, ⟨379, true, (181279/1000000)⟩, ⟨79, true, (56053/500000)⟩, ⟨369, false, (41019/100000)⟩, ⟨78, true, (300573/1000000)⟩, ⟨56, true, (75767/250000)⟩, ⟨67, true, (52569/500000)⟩, ⟨59, true, (5481/50000)⟩, ⟨358, true, (101931/1000000)⟩, ⟨389, true, (5411/50000)⟩, ⟨38, true, (4993/50000)⟩, ⟨126, true, (25647/200000)⟩, ⟨169, true, (319893/1000000)⟩, ⟨179, true, (133893/1000000)⟩, ⟨189, false, (69/100)⟩, ⟨139, false, (69/100)⟩, ⟨235, false, (94285643/125500000)⟩, ⟨18, false, (23303029/31375000)⟩, ⟨58, false, (220/251)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked58 : references state57 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 14, 15, 19, 22, 23, 26, 27, 39, 51, 52, 53, 55, 56, 58, 59, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85] = some kept58 := by decide +kernel

def steps58 : List Step := [⟨.polynomial 46, [12, 8, 27], ⟨69, true, (77561/250000)⟩⟩, ⟨.polynomial 61, [6, 18, 35], ⟨123, true, (88663/250000)⟩⟩, ⟨.polynomial 47, [7, 39, 34], ⟨237, true, (319417/1000000)⟩⟩, ⟨.polynomial 49, [36, 10, 22], ⟨139, true, (102043/250000)⟩⟩, ⟨.polynomial 2, [8, 44, 20, 15, 28], ⟨36, true, (109309/1000000)⟩⟩, ⟨.polynomial 60, [47, 7, 18, 15, 29], ⟨79, true, (112107/1000000)⟩⟩, ⟨.polynomial 58, [51, 20, 10, 45, 28], ⟨38, true, (99861/1000000)⟩⟩, ⟨.polynomial 10, [10, 37, 20, 38, 32], ⟨589, true, (55519/500000)⟩⟩]
def state58 : List Endpoint := [⟨589, true, (55519/500000)⟩, ⟨38, true, (99861/1000000)⟩, ⟨79, true, (112107/1000000)⟩, ⟨36, true, (109309/1000000)⟩, ⟨139, true, (102043/250000)⟩, ⟨237, true, (319417/1000000)⟩, ⟨123, true, (88663/250000)⟩, ⟨69, true, (77561/250000)⟩] ++ kept58
theorem checked58 : replayWithCorners facts clauses kept58 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 12, [3, 26, 7, 42, 17], ⟨16, true, (77793/500000)⟩⟩, ⟨.polynomial 54, [50, 1, 11, 37, 29], ⟨59, true, (109621/1000000)⟩⟩, ⟨.polynomial 19, [44, 12, 28, 3, 6, 50, 33], ⟨369, true, (36411/200000)⟩⟩, ⟨.polynomial 56, [38, 12, 5, 45, 10, 44, 32], ⟨67, true, (52579/500000)⟩⟩, ⟨.polynomial 25, [5, 39, 27, 0, 14, 44, 38], ⟨678, true, (51219/500000)⟩⟩, ⟨.polynomial 30, [8, 4, 47], ⟨13, true, (71579/200000)⟩⟩, ⟨.polynomial 59, [2, 54, 1], ⟨78, true, (75149/250000)⟩⟩, ⟨.polynomial 62, [20, 51, 4], ⟨239, true, (51059/125000)⟩⟩]
def state59 : List Endpoint := [⟨239, true, (51059/125000)⟩, ⟨78, true, (75149/250000)⟩, ⟨13, true, (71579/200000)⟩, ⟨678, true, (51219/500000)⟩, ⟨67, true, (52579/500000)⟩, ⟨369, true, (36411/200000)⟩, ⟨59, true, (109621/1000000)⟩, ⟨16, true, (77793/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨239, true, (51059/125000)⟩, ⟨78, true, (75149/250000)⟩, ⟨13, true, (71579/200000)⟩, ⟨59, true, (109621/1000000)⟩, ⟨237, true, (319417/1000000)⟩, ⟨123, true, (88663/250000)⟩, ⟨48, true, (337397/1000000)⟩, ⟨89, true, (140457/200000)⟩, ⟨58, true, (142843/200000)⟩, ⟨578, true, (131029/500000)⟩, ⟨169, true, (319893/1000000)⟩, ⟨58, false, (220/251)⟩, ⟨679, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 6, 13, 14, 16, 18, 19, 22, 34, 40, 43, 45, 50, 51, 54, 55, 56, 58, 59, 60, 61] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,9, true⟩, [11, 9, 1, 19, 3, 7], ⟨79, true, (11211/100000)⟩⟩]
def state60 : List Endpoint := [⟨79, true, (11211/100000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-71579/200000),[])]
def factor4 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-337397/1000000),[])]
def factor5 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-142843/200000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 13]), (-1,[1, 13]), ((-51059/125000),[])]
def factor8 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-88663/250000),[])]
def factor9 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor10 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12]), ((-319893/1000000),[])]
def factor12 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-319417/1000000),[])]
def factor14 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[0, 8]), (-1,[9, 12]), (1,[0, 12]), ((-11211/100000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation28
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation28
def factor28 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (71579/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((71579/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (337397/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((337397/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (142843/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((142843/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨239, true, (51059/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,9) true hs (by decide) (by decide +kernel)
    change (((51059/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,9)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (88663/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((88663/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨169, true, (319893/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (1,6,9) true hs (by decide) (by decide +kernel)
    change (((319893/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (1,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (319417/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((319417/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨79, true, (11211/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,9) true hs (by decide) (by decide +kernel)
    change (((11211/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation28.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation28.rel.index facts true).getD [] = (CoordinateRelation28.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation28.rel.terms) hs (by decide +kernel) hr
    unfold factor28
    norm_num [CoordinateRelation28.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((124593/1000000),(112103/250000)), ((63569/500000),(228713/500000)), ((355419/500000),(218299/250000)), ((461791/1000000),(214019/250000)), ((461791/1000000),(218299/250000)), ((110809/200000),(214019/250000)), ((345447/1000000),(271863/500000)), ((27187/125000),(25867/62500)), ((20977/100000),(447339/1000000)), ((464507/1000000),(191251/250000)), ((861187/1000000),1), ((124593/1000000),(473999/1000000)), ((14189/62500),(31657/55000)), ((836733/1000000),1)]

def box0 : Box := [((30947/250000),(457907/1000000)), ((125261/1000000),(471419/1000000)), ((710729/1000000),(220/251)), ((230451/500000),(108279/125000)), ((453521/1000000),(220/251)), ((532113/1000000),(108279/125000)), ((167241/500000),(110777/200000)), ((43301/200000),(218171/500000)), ((198067/1000000),(56361/125000)), ((115879/250000),(156699/200000)), ((857557/1000000),1), ((31/251),(480987/1000000)), ((181261/1000000),(31657/55000)), ((52143/62500),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(30947/250000)⟩, ⟨1,1,true,(125261/1000000)⟩, ⟨2,2,true,(710729/1000000)⟩, ⟨2,13,true,(52143/62500)⟩, ⟨3,0,false,(457907/1000000)⟩, ⟨3,5,true,(532113/1000000)⟩, ⟨4,3,true,(230451/500000)⟩, ⟨5,11,false,(480987/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((30947/250000),(457907/1000000)), ((125261/1000000),(18683/40000)), ((710729/1000000),(874737/1000000)), ((230451/500000),(108279/125000)), ((453521/1000000),(220/251)), ((543049/1000000),(108279/125000)), ((167241/500000),(109749/200000)), ((43301/200000),(218171/500000)), ((198067/1000000),(56361/125000)), ((115879/250000),(156699/200000)), ((859431/1000000),1), ((30949/250000),(480987/1000000)), ((4091/20000),(31657/55000)), ((52143/62500),1)]
def cutGroup1 : List Cut := [⟨6,11,true,(30949/250000)⟩, ⟨7,1,false,(468023/1000000)⟩, ⟨8,1,false,(18683/40000)⟩, ⟨9,5,true,(543049/1000000)⟩, ⟨10,2,false,(874737/1000000)⟩, ⟨10,10,true,(859431/1000000)⟩, ⟨11,12,true,(4091/20000)⟩, ⟨12,6,false,(109749/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((62043/500000),(457907/1000000)), ((125261/1000000),(93411/200000)), ((710729/1000000),(874737/1000000)), ((230451/500000),(108279/125000)), ((453521/1000000),(874737/1000000)), ((543049/1000000),(108279/125000)), ((167241/500000),(109749/200000)), ((21679/100000),(85737/200000)), ((207257/1000000),(112367/250000)), ((115879/250000),(48327/62500)), ((859431/1000000),1), ((30949/250000),(480987/1000000)), ((4091/20000),(31657/55000)), ((52143/62500),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(85737/200000)⟩, ⟨13,1,false,(93411/200000)⟩, ⟨14,8,false,(112367/250000)⟩, ⟨15,9,false,(48327/62500)⟩, ⟨16,7,true,(21679/100000)⟩, ⟨17,8,true,(207257/1000000)⟩, ⟨18,4,false,(874737/1000000)⟩, ⟨19,0,true,(62043/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((62043/500000),(457907/1000000)), ((126163/1000000),(93411/200000)), ((710729/1000000),(13667/15625)), ((230451/500000),(861223/1000000)), ((230451/500000),(13667/15625)), ((543049/1000000),(861223/1000000)), ((167241/500000),(109749/200000)), ((21679/100000),(85737/200000)), ((207257/1000000),(112367/250000)), ((463801/1000000),(48327/62500)), ((859431/1000000),1), ((62043/500000),(480987/1000000)), ((4091/20000),(31657/55000)), ((52143/62500),1)]
def cutGroup3 : List Cut := [⟨20,11,true,(62043/500000)⟩, ⟨21,2,false,(13667/15625)⟩, ⟨22,4,false,(13667/15625)⟩, ⟨23,3,false,(861223/1000000)⟩, ⟨24,5,false,(861223/1000000)⟩, ⟨25,1,true,(126163/1000000)⟩, ⟨26,9,true,(463801/1000000)⟩, ⟨27,4,true,(230451/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((31061/250000),(90411/200000)), ((12619/100000),(93411/200000)), ((1777/2500),(13667/15625)), ((461483/1000000),(861223/1000000)), ((230451/500000),(13667/15625)), ((543049/1000000),(861223/1000000)), ((340637/1000000),(109749/200000)), ((21679/100000),(85737/200000)), ((207257/1000000),(112367/250000)), ((463801/1000000),(48327/62500)), ((859431/1000000),1), ((62043/500000),(474733/1000000)), ((4091/20000),(31657/55000)), ((835911/1000000),1)]
def cutGroup4 : List Cut := [⟨28,6,true,(340637/1000000)⟩, ⟨0,0,true,(31061/250000)⟩, ⟨1,1,true,(12619/100000)⟩, ⟨2,2,true,(1777/2500)⟩, ⟨2,13,true,(835911/1000000)⟩, ⟨3,0,false,(90411/200000)⟩, ⟨4,3,true,(461483/1000000)⟩, ⟨5,11,false,(474733/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((31061/250000),(90411/200000)), ((12619/100000),(57861/125000)), ((1777/2500),(873809/1000000)), ((461483/1000000),(861223/1000000)), ((230451/500000),(13667/15625)), ((109977/200000),(861223/1000000)), ((340637/1000000),(109173/200000)), ((21679/100000),(85737/200000)), ((207257/1000000),(112367/250000)), ((463801/1000000),(48327/62500)), ((215127/250000),1), ((15531/125000),(474733/1000000)), ((5471/25000),(31657/55000)), ((835911/1000000),1)]
def cutGroup5 : List Cut := [⟨6,11,true,(15531/125000)⟩, ⟨7,1,false,(58277/125000)⟩, ⟨8,1,false,(57861/125000)⟩, ⟨9,5,true,(109977/200000)⟩, ⟨10,2,false,(873809/1000000)⟩, ⟨10,10,true,(215127/250000)⟩, ⟨11,12,true,(5471/25000)⟩, ⟨12,6,false,(109173/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((62197/500000),(90411/200000)), ((12619/100000),(115179/250000)), ((1777/2500),(873809/1000000)), ((461483/1000000),(861223/1000000)), ((230451/500000),(873809/1000000)), ((109977/200000),(861223/1000000)), ((340637/1000000),(109173/200000)), ((43449/200000),(209531/500000)), ((209291/1000000),(112059/250000)), ((463801/1000000),(768223/1000000)), ((215127/250000),1), ((15531/125000),(474733/1000000)), ((5471/25000),(31657/55000)), ((835911/1000000),1)]
def cutGroup6 : List Cut := [⟨12,7,false,(209531/500000)⟩, ⟨13,1,false,(115179/250000)⟩, ⟨14,8,false,(112059/250000)⟩, ⟨15,9,false,(768223/1000000)⟩, ⟨16,7,true,(43449/200000)⟩, ⟨17,8,true,(209291/1000000)⟩, ⟨18,4,false,(873809/1000000)⟩, ⟨19,0,true,(62197/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((62197/500000),(90411/200000)), ((12677/100000),(115179/250000)), ((1777/2500),(109223/125000)), ((461483/1000000),(214501/250000)), ((461483/1000000),(109223/125000)), ((109977/200000),(214501/250000)), ((340637/1000000),(109173/200000)), ((43449/200000),(209531/500000)), ((209291/1000000),(112059/250000)), ((7254/15625),(768223/1000000)), ((215127/250000),1), ((62197/500000),(474733/1000000)), ((5471/25000),(31657/55000)), ((835911/1000000),1)]
def cutGroup7 : List Cut := [⟨20,11,true,(62197/500000)⟩, ⟨21,2,false,(109223/125000)⟩, ⟨22,4,false,(109223/125000)⟩, ⟨23,3,false,(214501/250000)⟩, ⟨24,5,false,(214501/250000)⟩, ⟨25,1,true,(12677/100000)⟩, ⟨26,9,true,(7254/15625)⟩, ⟨27,4,true,(461483/1000000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((24899/200000),(112103/250000)), ((126787/1000000),(115179/250000)), ((355419/500000),(109223/125000)), ((461791/1000000),(214501/250000)), ((461483/1000000),(109223/125000)), ((109977/200000),(214501/250000)), ((171807/500000),(109173/200000)), ((43449/200000),(209531/500000)), ((209291/1000000),(112059/250000)), ((7254/15625),(768223/1000000)), ((215127/250000),1), ((62197/500000),(473999/1000000)), ((5471/25000),(31657/55000)), ((836733/1000000),1)]
def cutGroup8 : List Cut := [⟨28,6,true,(171807/500000)⟩, ⟨0,0,true,(24899/200000)⟩, ⟨1,1,true,(126787/1000000)⟩, ⟨2,2,true,(355419/500000)⟩, ⟨2,13,true,(836733/1000000)⟩, ⟨3,0,false,(112103/250000)⟩, ⟨4,3,true,(461791/1000000)⟩, ⟨5,11,false,(473999/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((24899/200000),(112103/250000)), ((126787/1000000),(460439/1000000)), ((355419/500000),(218303/250000)), ((461791/1000000),(214501/250000)), ((461483/1000000),(109223/125000)), ((110809/200000),(214501/250000)), ((171807/500000),(271863/500000)), ((43449/200000),(25867/62500)), ((209291/1000000),(112059/250000)), ((7254/15625),(768223/1000000)), ((861187/1000000),1), ((62249/500000),(473999/1000000)), ((14189/62500),(31657/55000)), ((836733/1000000),1)]
def cutGroup9 : List Cut := [⟨6,11,true,(62249/500000)⟩, ⟨8,1,false,(460439/1000000)⟩, ⟨9,5,true,(110809/200000)⟩, ⟨10,2,false,(218303/250000)⟩, ⟨10,10,true,(861187/1000000)⟩, ⟨11,12,true,(14189/62500)⟩, ⟨12,6,false,(271863/500000)⟩, ⟨12,7,false,(25867/62500)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((124593/1000000),(112103/250000)), ((126787/1000000),(228713/500000)), ((355419/500000),(218303/250000)), ((461791/1000000),(214501/250000)), ((461483/1000000),(218303/250000)), ((110809/200000),(214501/250000)), ((171807/500000),(271863/500000)), ((27187/125000),(25867/62500)), ((20977/100000),(447339/1000000)), ((7254/15625),(191251/250000)), ((861187/1000000),1), ((124593/1000000),(473999/1000000)), ((14189/62500),(31657/55000)), ((836733/1000000),1)]
def cutGroup10 : List Cut := [⟨13,1,false,(228713/500000)⟩, ⟨14,8,false,(447339/1000000)⟩, ⟨15,9,false,(191251/250000)⟩, ⟨16,7,true,(27187/125000)⟩, ⟨17,8,true,(20977/100000)⟩, ⟨18,4,false,(218303/250000)⟩, ⟨19,0,true,(124593/1000000)⟩, ⟨20,11,true,(124593/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨21,2,false,(218299/250000)⟩, ⟨22,4,false,(218299/250000)⟩, ⟨23,3,false,(214019/250000)⟩, ⟨24,5,false,(214019/250000)⟩, ⟨25,1,true,(63569/500000)⟩, ⟨26,9,true,(464507/1000000)⟩, ⟨27,4,true,(461791/1000000)⟩, ⟨28,6,true,(345447/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state60, e.Holds (areaVars W)) :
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
  exact hbox

theorem phaseOne_box (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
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
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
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
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hstate50 := replayWithCorners_sound hs hx hr hstate49 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hkept58 := retain_endpoints hstate57 retainChecked58
  have hstate58 := replayWithCorners_sound hs hx hr hkept58 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  exact coordinate_bounds p hbox hs hstate60


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmmpmpmp
