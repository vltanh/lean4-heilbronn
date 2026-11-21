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

/-! The scalar contradiction of the BC/SH route BoundsRpmmpmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmmpmppp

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

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: tb10
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht10 (by rfl)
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

def seeds : List Endpoint := [⟨139, false, (69/100)⟩, ⟨358, false, (10920146053/25000000000)⟩, ⟨128, false, (13179699341/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨245, false, (69/100)⟩, ⟨237, false, (29616111/50200000)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (4317523/7843750)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (67146274083/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (6116229/15687500)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨248, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (1176238393/3150050000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (10920146053/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((10920146053/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (13179699341/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((13179699341/15750250000))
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
    cap_seed hs (0,6,9) true (2164052681/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((2164052681/3937562500))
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
    cap_seed hs (0,3,8) true (4317523/7843750) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((4317523/7843750))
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
    cap_seed hs (0,2,8) true (67146274083/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 8 true
              [(1,[1, 11]), (-1,[0, 1]), (1,[0, 10])] ((67146274083/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,3) true (6116229/15687500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((6116229/15687500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (31/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-31/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (59960793/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-59960793/125500000))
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,8) false (1176238393/3150050000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 true
              [(1,[4, 11]), (-1,[0, 4]), (-1,[10]), (1,[0, 10])] ((-1176238393/3150050000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def terms : SignedPoly := earSupportTerms (0,5,4,8,3) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C22

namespace C23
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (2,4,7) 6
def clause : Clause := [[(1,[247]), (-1,[246]), (-1,[467]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 1 0 4 6 8
def clause : Clause := [[(1,[46, 128]), (-1,[468, 12]), (-1,[68, 124]), (-1,[48, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    ear_support_clause hs 0 5 4 8 3 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (0,5,4) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,5,4) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,4,8) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C23.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 60, 46], ⟨369, false, (46733/100000)⟩⟩, ⟨.polynomial 1, [4, 42, 39], ⟨146, false, (138099/200000)⟩⟩, ⟨.polynomial 2, [5, 39, 25], ⟨247, false, (138099/200000)⟩⟩, ⟨.polynomial 3, [62, 54, 60, 56, 16], ⟨79, true, (103239/1000000)⟩⟩, ⟨.polynomial 4, [46, 40, 45, 41, 1], ⟨126, true, (105997/1000000)⟩⟩, ⟨.polynomial 5, [66, 35, 65, 36, 17], ⟨356, true, (41279/250000)⟩⟩, ⟨.polynomial 6, [66, 34, 63, 36, 18], ⟨369, true, (68553/500000)⟩⟩, ⟨.polynomial 7, [49, 32, 46, 33, 11], ⟨148, true, (22037/200000)⟩⟩]
def state0 : List Endpoint := [⟨148, true, (22037/200000)⟩, ⟨369, true, (68553/500000)⟩, ⟨356, true, (41279/250000)⟩, ⟨126, true, (105997/1000000)⟩, ⟨79, true, (103239/1000000)⟩, ⟨247, false, (138099/200000)⟩, ⟨146, false, (138099/200000)⟩, ⟨369, false, (46733/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [69, 32, 59, 42, 17], ⟨359, true, (22037/200000)⟩⟩, ⟨.polynomial 9, [51, 28, 4, 32, 7], ⟨127, true, (26937/250000)⟩⟩, ⟨.polynomial 10, [70, 28, 56, 40, 9], ⟨16, true, (111043/1000000)⟩⟩, ⟨.polynomial 11, [69, 36, 63, 43, 12], ⟨48, true, (69451/500000)⟩⟩, ⟨.polynomial 12, [69, 33, 61, 3, 12], ⟨59, true, (10839/100000)⟩⟩, ⟨.polynomial 13, [70, 30, 9, 6, 21], ⟨379, true, (143191/1000000)⟩⟩, ⟨.polynomial 14, [48, 61, 39, 74, 46, 68, 15], ⟨46, true, (105497/1000000)⟩⟩, ⟨.polynomial 15, [56, 44, 51, 48, 55, 45, 21], ⟨467, true, (7287/62500)⟩⟩]
def state1 : List Endpoint := [⟨467, true, (7287/62500)⟩, ⟨46, true, (105497/1000000)⟩, ⟨379, true, (143191/1000000)⟩, ⟨59, true, (10839/100000)⟩, ⟨48, true, (69451/500000)⟩, ⟨16, true, (111043/1000000)⟩, ⟨127, true, (26937/250000)⟩, ⟨359, true, (22037/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [75, 40, 2, 72, 12, 50, 26], ⟨457, true, (93703/1000000)⟩⟩, ⟨.polynomial 17, [78, 34, 8, 65, 4, 44, 27], ⟨567, true, (20223/200000)⟩⟩, ⟨.polynomial 18, [79, 35, 71, 11, 77, 38, 26], ⟨357, true, (23481/125000)⟩⟩, ⟨.polynomial 19, [79, 8, 49], ⟨13, true, (297043/1000000)⟩⟩, ⟨.polynomial 20, [75, 73, 3], ⟨45, true, (279703/1000000)⟩⟩, ⟨.polynomial 21, [62, 57, 5], ⟨247, true, (4728/15625)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [37, 63, 7, 84, 80, 65, 54], ⟨368, true, (118069/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [37, 58, 70, 85, 78, 1, 45], ⟨467, true, (64643/500000)⟩⟩]
def state2 : List Endpoint := [⟨467, true, (64643/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨247, true, (4728/15625)⟩, ⟨45, true, (279703/1000000)⟩, ⟨13, true, (297043/1000000)⟩, ⟨357, true, (23481/125000)⟩, ⟨567, true, (20223/200000)⟩, ⟨457, true, (93703/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [37, 5, 77, 83, 81, 11], ⟨79, true, (54069/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [38, 6, 78, 84, 13, 57, 50], ⟨478, true, (102837/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [38, 56, 15, 86, 14, 58, 18], ⟨468, true, (101889/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [37, 13, 2, 86, 6, 61, 51], ⟨457, true, (64391/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [37, 0, 81, 83, 43, 32], ⟨247, false, (597/1000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [37, 46, 4, 77, 90, 23, 20], ⟨357, true, (27473/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [35, 57, 66, 75, 93, 10, 80], ⟨16, true, (31291/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [34, 54, 21, 9, 34], ⟨147, false, (93231/200000)⟩⟩]
def state3 : List Endpoint := [⟨147, false, (93231/200000)⟩, ⟨16, true, (31291/250000)⟩, ⟨357, true, (27473/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨457, true, (64391/500000)⟩, ⟨468, true, (101889/1000000)⟩, ⟨478, true, (102837/1000000)⟩, ⟨79, true, (54069/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨147, false, (93231/200000)⟩, ⟨16, true, (31291/250000)⟩, ⟨357, true, (27473/125000)⟩, ⟨247, false, (597/1000)⟩, ⟨468, true, (101889/1000000)⟩, ⟨478, true, (102837/1000000)⟩, ⟨79, true, (54069/500000)⟩, ⟨467, true, (64643/500000)⟩, ⟨368, true, (118069/1000000)⟩, ⟨567, true, (20223/200000)⟩, ⟨59, true, (10839/100000)⟩, ⟨127, true, (26937/250000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (10920146053/25000000000)⟩, ⟨128, false, (13179699341/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (4317523/7843750)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (67146274083/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (6116229/15687500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 14, 19, 22, 32, 33, 34, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 53, 55, 56, 57, 59, 61, 62, 63, 64, 66, 67, 68, 73, 74, 75, 76, 77, 79, 80, 81, 82, 85, 87, 89, 92, 93, 94, 95, 96] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [3, 7, 39, 40, 41, 11], ⟨126, true, (24979/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [4, 8, 40, 41, 16, 1], ⟨146, false, (676033/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [0, 29, 9, 31, 43, 1], ⟨127, true, (112653/1000000)⟩⟩, ⟨.polynomial 22, [56, 23], ⟨58, true, (12437/31250)⟩⟩, ⟨.polynomial 23, [36, 13], ⟨35, true, (140193/200000)⟩⟩, ⟨.polynomial 24, [27, 54, 7], ⟨37, false, (563711/1000000)⟩⟩, ⟨.polynomial 25, [58, 7, 40], ⟨13, true, (77791/250000)⟩⟩, ⟨.polynomial 26, [59, 52, 15], ⟨38, true, (304069/1000000)⟩⟩]
def state4 : List Endpoint := [⟨38, true, (304069/1000000)⟩, ⟨13, true, (77791/250000)⟩, ⟨37, false, (563711/1000000)⟩, ⟨35, true, (140193/200000)⟩, ⟨58, true, (12437/31250)⟩, ⟨127, true, (112653/1000000)⟩, ⟨146, false, (676033/1000000)⟩, ⟨126, true, (24979/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 27, [54, 14, 34], ⟨69, true, (147069/500000)⟩⟩, ⟨.polynomial 1, [24, 49, 8], ⟨146, false, (3293/5000)⟩⟩, ⟨.polynomial 28, [50, 49, 17], ⟨247, true, (157643/500000)⟩⟩, ⟨.polynomial 4, [52, 50, 51, 8, 14], ⟨126, true, (125659/1000000)⟩⟩, ⟨.polynomial 5, [7, 46, 64, 47, 33], ⟨356, true, (166097/1000000)⟩⟩, ⟨.polynomial 8, [8, 43, 23, 50, 31], ⟨359, true, (113879/1000000)⟩⟩, ⟨.polynomial 9, [55, 41, 2, 43, 4], ⟨127, true, (57871/500000)⟩⟩, ⟨.polynomial 11, [7, 46, 11, 51, 28], ⟨48, true, (149473/1000000)⟩⟩]
def state5 : List Endpoint := [⟨48, true, (149473/1000000)⟩, ⟨127, true, (57871/500000)⟩, ⟨359, true, (113879/1000000)⟩, ⟨356, true, (166097/1000000)⟩, ⟨126, true, (125659/1000000)⟩, ⟨247, true, (157643/500000)⟩, ⟨146, false, (3293/5000)⟩, ⟨69, true, (147069/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 12, [67, 44, 63, 2, 28], ⟨59, true, (13611/125000)⟩⟩, ⟨.polynomial 29, [21, 72, 62, 58, 1, 5, 31], ⟨46, true, (110899/1000000)⟩⟩, ⟨.polynomial 30, [44, 11, 24, 52, 9, 51, 30], ⟨67, true, (96159/1000000)⟩⟩, ⟨.polynomial 17, [14, 45, 5, 0, 2, 51, 38], ⟨567, true, (5139/50000)⟩⟩, ⟨.polynomial 31, [72, 1, 52], ⟨37, true, (282159/1000000)⟩⟩, ⟨.polynomial 32, [36, 61, 9], ⟨146, false, (164459/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [46, 62, 4, 76, 14, 64, 58], ⟨368, true, (15181/125000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [46, 61, 68, 77, 73, 12, 28], ⟨467, true, (133187/1000000)⟩⟩]
def state6 : List Endpoint := [⟨467, true, (133187/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨146, false, (164459/250000)⟩, ⟨37, true, (282159/1000000)⟩, ⟨567, true, (5139/50000)⟩, ⟨67, true, (96159/1000000)⟩, ⟨46, true, (110899/1000000)⟩, ⟨59, true, (13611/125000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [46, 26, 73, 3, 75, 7], ⟨79, true, (108689/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [47, 27, 74, 4, 50, 41], ⟨237, false, (291021/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [48, 28, 75, 5, 10, 62, 57], ⟨478, true, (2679/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [21, 59, 8, 79, 11, 63, 0], ⟨468, true, (26163/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [45, 54, 3, 9, 23, 15, 14], ⟨357, true, (4471/20000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 61, 68, 73, 84, 22, 77], ⟨16, true, (63929/500000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [33, 6, 69, 70, 71, 15], ⟨126, true, (6307/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [9, 58, 7, 60, 72, 0], ⟨127, true, (23189/200000)⟩⟩]
def state7 : List Endpoint := [⟨127, true, (23189/200000)⟩, ⟨126, true, (6307/50000)⟩, ⟨16, true, (63929/500000)⟩, ⟨357, true, (4471/20000)⟩, ⟨468, true, (26163/250000)⟩, ⟨478, true, (2679/25000)⟩, ⟨237, false, (291021/500000)⟩, ⟨79, true, (108689/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨127, true, (23189/200000)⟩, ⟨126, true, (6307/50000)⟩, ⟨16, true, (63929/500000)⟩, ⟨357, true, (4471/20000)⟩, ⟨468, true, (26163/250000)⟩, ⟨478, true, (2679/25000)⟩, ⟨79, true, (108689/1000000)⟩, ⟨467, true, (133187/1000000)⟩, ⟨368, true, (15181/125000)⟩, ⟨567, true, (5139/50000)⟩, ⟨67, true, (96159/1000000)⟩, ⟨59, true, (13611/125000)⟩, ⟨35, true, (140193/200000)⟩, ⟨247, false, (597/1000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (10920146053/25000000000)⟩, ⟨128, false, (13179699341/15750250000)⟩, ⟨124, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (4317523/7843750)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨28, false, (67146274083/125000000000)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (6116229/15687500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 27, 35, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 86, 87, 88] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 22, [12, 22], ⟨58, true, (401979/1000000)⟩⟩, ⟨.polynomial 23, [35, 10], ⟨35, true, (70263/100000)⟩⟩, ⟨.polynomial 24, [26, 52, 5], ⟨37, false, (111989/200000)⟩⟩, ⟨.polynomial 25, [56, 5, 39], ⟨13, true, (156929/500000)⟩⟩, ⟨.polynomial 26, [57, 51, 12], ⟨38, true, (38431/125000)⟩⟩, ⟨.polynomial 27, [15, 11, 33], ⟨69, true, (37231/125000)⟩⟩, ⟨.polynomial 1, [23, 48, 7], ⟨146, false, (131471/200000)⟩⟩, ⟨.polynomial 28, [49, 48, 14], ⟨247, true, (319187/1000000)⟩⟩]
def state8 : List Endpoint := [⟨247, true, (319187/1000000)⟩, ⟨146, false, (131471/200000)⟩, ⟨69, true, (37231/125000)⟩, ⟨38, true, (38431/125000)⟩, ⟨13, true, (156929/500000)⟩, ⟨37, false, (111989/200000)⟩, ⟨35, true, (70263/100000)⟩, ⟨58, true, (401979/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 4, [51, 49, 50, 8, 21], ⟨126, true, (31543/250000)⟩⟩, ⟨.polynomial 5, [7, 45, 62, 46, 32], ⟨356, true, (41583/250000)⟩⟩, ⟨.polynomial 8, [8, 42, 21, 49, 30], ⟨359, true, (7137/62500)⟩⟩, ⟨.polynomial 9, [54, 40, 2, 42, 4], ⟨127, true, (58017/500000)⟩⟩, ⟨.polynomial 11, [7, 45, 11, 50, 27], ⟨48, true, (151043/1000000)⟩⟩, ⟨.polynomial 12, [65, 43, 61, 2, 27], ⟨59, true, (10893/100000)⟩⟩, ⟨.polynomial 29, [18, 69, 61, 57, 1, 5, 30], ⟨46, true, (22307/200000)⟩⟩, ⟨.polynomial 30, [43, 11, 21, 51, 9, 50, 29], ⟨67, true, (12137/125000)⟩⟩]
def state9 : List Endpoint := [⟨67, true, (12137/125000)⟩, ⟨46, true, (22307/200000)⟩, ⟨59, true, (10893/100000)⟩, ⟨48, true, (151043/1000000)⟩, ⟨127, true, (58017/500000)⟩, ⟨359, true, (7137/62500)⟩, ⟨356, true, (41583/250000)⟩, ⟨126, true, (31543/250000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 17, [14, 44, 5, 0, 2, 50, 37], ⟨567, true, (103133/1000000)⟩⟩, ⟨.polynomial 31, [70, 1, 51], ⟨37, true, (35387/125000)⟩⟩, ⟨.polynomial 32, [35, 60, 9], ⟨146, false, (657323/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [45, 61, 4, 73, 14, 63, 57], ⟨368, true, (121903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,8), 6, 4,7, false⟩, [45, 60, 67, 74, 71, 12, 25], ⟨467, true, (134611/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [45, 24, 71, 3, 73, 7], ⟨79, true, (108819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [46, 25, 72, 4, 49, 40], ⟨237, false, (290241/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [47, 26, 73, 5, 10, 61, 56], ⟨478, true, (107803/1000000)⟩⟩]
def state10 : List Endpoint := [⟨478, true, (107803/1000000)⟩, ⟨237, false, (290241/500000)⟩, ⟨79, true, (108819/1000000)⟩, ⟨467, true, (134611/1000000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨146, false, (657323/1000000)⟩, ⟨37, true, (35387/125000)⟩, ⟨567, true, (103133/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [21, 58, 8, 77, 11, 62, 0], ⟨468, true, (52549/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [44, 53, 3, 9, 23, 15, 14], ⟨357, true, (224089/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 60, 67, 72, 81, 22, 75], ⟨16, true, (2006/15625)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [40, 6, 68, 69, 70, 15], ⟨126, true, (63093/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [9, 57, 7, 59, 71, 0], ⟨127, true, (58021/500000)⟩⟩, ⟨.polynomial 22, [27, 51], ⟨58, true, (201467/500000)⟩⟩, ⟨.polynomial 23, [64, 13], ⟨35, true, (702983/1000000)⟩⟩, ⟨.polynomial 24, [55, 81, 5], ⟨37, false, (279703/500000)⟩⟩]
def state11 : List Endpoint := [⟨37, false, (279703/500000)⟩, ⟨35, true, (702983/1000000)⟩, ⟨58, true, (201467/500000)⟩, ⟨127, true, (58021/500000)⟩, ⟨126, true, (63093/500000)⟩, ⟨16, true, (2006/15625)⟩, ⟨357, true, (224089/1000000)⟩, ⟨468, true, (52549/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨37, false, (279703/500000)⟩, ⟨35, true, (702983/1000000)⟩, ⟨58, true, (201467/500000)⟩, ⟨127, true, (58021/500000)⟩, ⟨16, true, (2006/15625)⟩, ⟨357, true, (224089/1000000)⟩, ⟨468, true, (52549/500000)⟩, ⟨79, true, (108819/1000000)⟩, ⟨368, true, (121903/1000000)⟩, ⟨67, true, (12137/125000)⟩, ⟨59, true, (10893/100000)⟩, ⟨247, false, (597/1000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (10920146053/25000000000)⟩, ⟨128, false, (13179699341/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨38, false, (4317523/7843750)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (6116229/15687500)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 5, 6, 7, 10, 12, 16, 18, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 25, [46, 4, 31], ⟨13, true, (19649/62500)⟩⟩, ⟨.polynomial 26, [47, 42, 9], ⟨38, true, (307903/1000000)⟩⟩, ⟨.polynomial 27, [11, 9, 26], ⟨69, true, (59783/200000)⟩⟩, ⟨.polynomial 4, [40, 38, 39, 6, 14], ⟨126, true, (126187/1000000)⟩⟩, ⟨.polynomial 5, [5, 35, 50, 36, 24], ⟨356, true, (83191/500000)⟩⟩, ⟨.polynomial 8, [6, 32, 15, 39, 22], ⟨359, true, (114247/1000000)⟩⟩, ⟨.polynomial 11, [4, 34, 8, 39, 19], ⟨48, true, (151343/1000000)⟩⟩, ⟨.polynomial 12, [52, 32, 49, 1, 19], ⟨59, true, (108937/1000000)⟩⟩]
def state12 : List Endpoint := [⟨59, true, (108937/1000000)⟩, ⟨48, true, (151343/1000000)⟩, ⟨359, true, (114247/1000000)⟩, ⟨356, true, (83191/500000)⟩, ⟨126, true, (126187/1000000)⟩, ⟨69, true, (59783/200000)⟩, ⟨38, true, (307903/1000000)⟩, ⟨13, true, (19649/62500)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 29, [14, 56, 49, 45, 1, 4, 22], ⟨46, true, (6977/62500)⟩⟩, ⟨.polynomial 30, [33, 8, 16, 40, 6, 39, 21], ⟨67, true, (6083/62500)⟩⟩, ⟨.polynomial 17, [11, 34, 4, 0, 2, 39, 28], ⟨567, true, (10321/100000)⟩⟩, ⟨.polynomial 31, [57, 1, 40], ⟨37, true, (4427/15625)⟩⟩, ⟨.polynomial 33, [52, 8, 43], ⟨123, true, (312187/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [35, 49, 4, 60, 11, 51, 46], ⟨368, true, (24393/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [35, 19, 58, 2, 59, 6], ⟨79, true, (2177/20000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [36, 20, 59, 3, 38, 30], ⟨237, false, (580259/1000000)⟩⟩]
def state13 : List Endpoint := [⟨237, false, (580259/1000000)⟩, ⟨79, true, (2177/20000)⟩, ⟨368, true, (24393/200000)⟩, ⟨123, true, (312187/1000000)⟩, ⟨37, true, (4427/15625)⟩, ⟨567, true, (10321/100000)⟩, ⟨67, true, (6083/62500)⟩, ⟨46, true, (6977/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [37, 21, 60, 4, 9, 49, 44], ⟨478, true, (26979/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [17, 46, 7, 63, 10, 50, 0], ⟨468, true, (105179/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [34, 42, 3, 8, 19, 13, 12], ⟨357, true, (56049/250000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [3, 48, 54, 59, 67, 18, 62], ⟨16, true, (128481/1000000)⟩⟩, ⟨.polynomial 22, [21, 39], ⟨58, true, (6299/15625)⟩⟩, ⟨.polynomial 23, [50, 10], ⟨35, true, (35153/50000)⟩⟩, ⟨.polynomial 24, [43, 66, 3], ⟨37, false, (559299/1000000)⟩⟩, ⟨.polynomial 25, [69, 3, 54], ⟨13, true, (314481/1000000)⟩⟩]
def state14 : List Endpoint := [⟨13, true, (314481/1000000)⟩, ⟨37, false, (559299/1000000)⟩, ⟨35, true, (35153/50000)⟩, ⟨58, true, (6299/15625)⟩, ⟨16, true, (128481/1000000)⟩, ⟨357, true, (56049/250000)⟩, ⟨468, true, (105179/1000000)⟩, ⟨478, true, (26979/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 26, [70, 65, 10], ⟨38, true, (61593/200000)⟩⟩, ⟨.polynomial 27, [15, 10, 49], ⟨69, true, (149589/500000)⟩⟩, ⟨.polynomial 5, [4, 57, 72, 58, 46], ⟨356, true, (166393/1000000)⟩⟩, ⟨.polynomial 8, [5, 54, 19, 61, 44], ⟨359, true, (114259/1000000)⟩⟩, ⟨.polynomial 11, [3, 56, 7, 61, 41], ⟨48, true, (151399/1000000)⟩⟩, ⟨.polynomial 12, [74, 54, 71, 1, 41], ⟨59, true, (108939/1000000)⟩⟩, ⟨.polynomial 29, [12, 78, 71, 67, 1, 26, 44], ⟨46, true, (2233/20000)⟩⟩, ⟨.polynomial 30, [55, 7, 16, 62, 5, 61, 43], ⟨67, true, (97381/1000000)⟩⟩]
def state15 : List Endpoint := [⟨67, true, (97381/1000000)⟩, ⟨46, true, (2233/20000)⟩, ⟨59, true, (108939/1000000)⟩, ⟨48, true, (151399/1000000)⟩, ⟨359, true, (114259/1000000)⟩, ⟨356, true, (166393/1000000)⟩, ⟨69, true, (149589/500000)⟩, ⟨38, true, (61593/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 17, [10, 56, 4, 0, 2, 61, 50], ⟨567, true, (25807/250000)⟩⟩, ⟨.polynomial 31, [79, 1, 62], ⟨37, true, (283381/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [56, 70, 3, 81, 9, 72, 67], ⟨368, true, (121973/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [56, 16, 79, 1, 80, 5], ⟨79, true, (108857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [57, 17, 80, 2, 59, 51], ⟨237, false, (290107/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [58, 18, 81, 3, 8, 70, 65], ⟨478, true, (107937/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [15, 67, 6, 84, 9, 71, 0], ⟨468, true, (52597/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [55, 63, 3, 7, 17, 12, 11], ⟨357, true, (224219/1000000)⟩⟩]
def state16 : List Endpoint := [⟨357, true, (224219/1000000)⟩, ⟨468, true, (52597/500000)⟩, ⟨478, true, (107937/1000000)⟩, ⟨237, false, (290107/500000)⟩, ⟨79, true, (108857/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨37, true, (283381/1000000)⟩, ⟨567, true, (25807/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨357, true, (224219/1000000)⟩, ⟨468, true, (52597/500000)⟩, ⟨237, false, (290107/500000)⟩, ⟨79, true, (108857/1000000)⟩, ⟨368, true, (121973/1000000)⟩, ⟨567, true, (25807/250000)⟩, ⟨67, true, (97381/1000000)⟩, ⟨59, true, (108939/1000000)⟩, ⟨13, true, (314481/1000000)⟩, ⟨35, true, (35153/50000)⟩, ⟨123, true, (312187/1000000)⟩, ⟨126, true, (126187/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (10920146053/25000000000)⟩, ⟨128, false, (13179699341/15750250000)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨45, false, (69/100)⟩, ⟨38, false, (4317523/7843750)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨24, false, (69/100)⟩, ⟨23, false, (6116229/15687500)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 3, 4, 5, 7, 8, 10, 16, 18, 27, 36, 52, 53, 54, 55, 56, 57, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [2, 28, 34, 39, 47, 8, 42], ⟨16, true, (257/2000)⟩⟩, ⟨.polynomial 22, [10, 19], ⟨58, true, (20159/50000)⟩⟩, ⟨.polynomial 23, [30, 7], ⟨35, true, (351539/500000)⟩⟩, ⟨.polynomial 25, [48, 2, 33], ⟨13, true, (629/2000)⟩⟩, ⟨.polynomial 26, [49, 44, 8], ⟨38, true, (307973/1000000)⟩⟩, ⟨.polynomial 27, [11, 8, 28], ⟨69, true, (149619/500000)⟩⟩, ⟨.polynomial 5, [3, 36, 51, 37, 25], ⟨356, true, (33279/200000)⟩⟩, ⟨.polynomial 8, [4, 33, 14, 40, 24], ⟨359, true, (57131/500000)⟩⟩]
def state17 : List Endpoint := [⟨359, true, (57131/500000)⟩, ⟨356, true, (33279/200000)⟩, ⟨69, true, (149619/500000)⟩, ⟨38, true, (307973/1000000)⟩, ⟨13, true, (629/2000)⟩, ⟨35, true, (351539/500000)⟩, ⟨58, true, (20159/50000)⟩, ⟨16, true, (257/2000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 11, [3, 35, 6, 40, 21], ⟨48, true, (151411/1000000)⟩⟩, ⟨.polynomial 29, [10, 56, 49, 45, 0, 20, 23], ⟨46, true, (111653/1000000)⟩⟩, ⟨.polynomial 30, [33, 6, 13, 40, 4, 39, 22], ⟨67, true, (97393/1000000)⟩⟩, ⟨.polynomial 31, [56, 0, 39], ⟨37, true, (283393/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [33, 47, 2, 58, 7, 49, 44], ⟨368, true, (60987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [33, 13, 56, 1, 57, 20], ⟨79, true, (108859/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [34, 14, 57, 2, 36, 29], ⟨237, false, (116041/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [31, 38, 1, 4, 12, 8, 7], ⟨357, true, (8969/40000)⟩⟩]
def state18 : List Endpoint := [⟨357, true, (8969/40000)⟩, ⟨237, false, (116041/200000)⟩, ⟨79, true, (108859/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨37, true, (283393/1000000)⟩, ⟨67, true, (97393/1000000)⟩, ⟨46, true, (111653/1000000)⟩, ⟨48, true, (151411/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨357, true, (8969/40000)⟩, ⟨237, false, (116041/200000)⟩, ⟨79, true, (108859/1000000)⟩, ⟨368, true, (60987/500000)⟩, ⟨67, true, (97393/1000000)⟩, ⟨13, true, (629/2000)⟩, ⟨123, true, (312187/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨235, false, (189/251)⟩, ⟨35, false, (220/251)⟩, ⟨23, false, (6116229/15687500)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 5, 12, 26, 28, 31, 36, 38, 39, 40, 41, 44, 45, 46, 48, 50, 54, 55, 56, 57, 58, 59, 60, 61, 63, 64] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [1, 14, 18, 20, 27, 5, 23], ⟨16, true, (128503/1000000)⟩⟩, ⟨.polynomial 25, [27, 0, 17], ⟨13, true, (314503/1000000)⟩⟩, ⟨.polynomial 26, [28, 23, 5], ⟨38, true, (153987/500000)⟩⟩, ⟨.polynomial 27, [7, 5, 14], ⟨69, true, (74813/250000)⟩⟩, ⟨.polynomial 30, [15, 2, 6, 20, 0, 19, 11], ⟨67, true, (19479/200000)⟩⟩, ⟨.polynomial 31, [31, 0, 19], ⟨37, true, (56679/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 2,3, true⟩, [15, 6, 30, 0, 16, 14], ⟨237, false, (290101/500000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [0, 21, 25, 27, 34, 5, 30], ⟨16, true, (16063/125000)⟩⟩]
def state19 : List Endpoint := [⟨16, true, (16063/125000)⟩, ⟨237, false, (290101/500000)⟩, ⟨37, true, (56679/200000)⟩, ⟨67, true, (19479/200000)⟩, ⟨69, true, (74813/250000)⟩, ⟨38, true, (153987/500000)⟩, ⟨13, true, (314503/1000000)⟩, ⟨16, true, (128503/1000000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 25, [34, 0, 24], ⟨13, true, (39313/125000)⟩⟩]
def state20 : List Endpoint := [⟨13, true, (39313/125000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def factor0 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-153987/500000),[])]
def factor1 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-39313/125000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-312187/1000000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor4 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 9]), (-1,[1, 9]), ((-279/1000),[])]
def factor6 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor7 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5]),(-1,[3])]
def factor10 : Polynomial := [(1,[2]),(-1,[4])]
def factor11 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor17 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation18
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation18
def factor18 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]
def factor19 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor22 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor25 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
namespace CoordinateRelation26
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation26
def factor26 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
def factor27 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state20, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨38, true, (153987/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((153987/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨13, true, (39313/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((39313/125000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (312187/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((312187/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨237, true, (279/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,7) true hs (by decide) (by decide +kernel)
    change (((279/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation18.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation18.rel.index facts true).getD [] = (CoordinateRelation18.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation18.rel.terms) hs (by decide +kernel) hr
    unfold factor18
    norm_num [CoordinateRelation18.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨39, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation26.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation26.rel.index facts true).getD [] = (CoordinateRelation26.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation26.rel.terms) hs (by decide +kernel) hr
    unfold factor26
    norm_num [CoordinateRelation26.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((127983/1000000),(25199/50000)), ((62497/500000),(123253/250000)), ((711323/1000000),(851511/1000000)), ((137359/250000),(851511/1000000)), ((137359/250000),(851511/1000000)), ((137359/250000),(872017/1000000)), ((143961/500000),(602761/1000000)), ((73249/500000),(106881/250000)), ((15609/125000),(486051/1000000)), ((393509/1000000),(193973/250000)), ((448569/500000),1), ((227277/1000000),(265713/500000)), ((62497/500000),(31657/55000)), ((170921/200000),1)]

def box0 : Box := [((31/251),(258837/500000)), ((31/251),(260159/500000)), ((355343/500000),(857783/1000000)), ((108803/200000),(220/251)), ((111239/250000),(220/251)), ((529671/1000000),(220/251)), ((2229/8000),(613783/1000000)), ((17613/125000),(483373/1000000)), ((31/251),(54989/100000)), ((77583/200000),(156699/200000)), ((178051/200000),1), ((44513/200000),(138761/250000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup0 : List Cut := [⟨0,11,true,(44513/200000)⟩, ⟨1,0,false,(258837/500000)⟩, ⟨2,1,false,(260159/500000)⟩, ⟨3,2,false,(857783/1000000)⟩, ⟨3,3,true,(108803/200000)⟩, ⟨3,10,true,(178051/200000)⟩, ⟨4,6,false,(613783/1000000)⟩, ⟨4,7,false,(483373/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRpmmpm.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((25331/200000),(258837/500000)), ((31/251),(501687/1000000)), ((355343/500000),(857783/1000000)), ((108803/200000),(174669/200000)), ((111239/250000),(857783/1000000)), ((108803/200000),(220/251)), ((2229/8000),(613783/1000000)), ((2871/20000),(111903/250000)), ((31/251),(524359/1000000)), ((77583/200000),(156699/200000)), ((178051/200000),1), ((44513/200000),(138761/250000)), ((31/251),(31657/55000)), ((52137/62500),1)]
def cutGroup1 : List Cut := [⟨5,1,false,(501687/1000000)⟩, ⟨6,8,false,(524359/1000000)⟩, ⟨7,7,true,(2871/20000)⟩, ⟨8,7,false,(111903/250000)⟩, ⟨9,5,true,(108803/200000)⟩, ⟨10,4,false,(857783/1000000)⟩, ⟨11,0,true,(25331/200000)⟩, ⟨12,3,false,(174669/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((25367/200000),(258837/500000)), ((124549/1000000),(501687/1000000)), ((355343/500000),(857783/1000000)), ((108803/200000),(857783/1000000)), ((108803/200000),(857783/1000000)), ((108803/200000),(174669/200000)), ((280257/1000000),(613783/1000000)), ((2871/20000),(111903/250000)), ((31/251),(524359/1000000)), ((390561/1000000),(156699/200000)), ((178051/200000),1), ((44513/200000),(138761/250000)), ((124549/1000000),(31657/55000)), ((52137/62500),1)]
def cutGroup2 : List Cut := [⟨13,5,false,(174669/200000)⟩, ⟨14,12,true,(124549/1000000)⟩, ⟨15,1,true,(124549/1000000)⟩, ⟨16,9,true,(390561/1000000)⟩, ⟨17,3,false,(857783/1000000)⟩, ⟨17,4,true,(108803/200000)⟩, ⟨18,6,true,(280257/1000000)⟩, ⟨19,0,true,(25367/200000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((25367/200000),(253349/500000)), ((124579/1000000),(250161/500000)), ((711201/1000000),(170717/200000)), ((108803/200000),(857783/1000000)), ((108803/200000),(857783/1000000)), ((108803/200000),(174669/200000)), ((280257/1000000),(613783/1000000)), ((2871/20000),(111903/250000)), ((31/251),(524359/1000000)), ((390561/1000000),(156699/200000)), ((178051/200000),1), ((111303/500000),(138761/250000)), ((124579/1000000),(31657/55000)), ((850789/1000000),1)]
def cutGroup3 : List Cut := [⟨20,1,true,(124579/1000000)⟩, ⟨0,11,true,(111303/500000)⟩, ⟨21,2,true,(711201/1000000)⟩, ⟨21,13,true,(850789/1000000)⟩, ⟨1,0,false,(253349/500000)⟩, ⟨22,12,true,(124579/1000000)⟩, ⟨2,1,false,(250161/500000)⟩, ⟨3,2,false,(170717/200000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((25367/200000),(253349/500000)), ((124579/1000000),(497489/1000000)), ((711201/1000000),(170717/200000)), ((544629/1000000),(857783/1000000)), ((108803/200000),(857783/1000000)), ((108803/200000),(21829/25000)), ((280257/1000000),(75843/125000)), ((2871/20000),(111903/250000)), ((12461/100000),(489169/1000000)), ((390561/1000000),(156699/200000)), ((894567/1000000),1), ((111303/500000),(6697/12500)), ((124579/1000000),(31657/55000)), ((850789/1000000),1)]
def cutGroup4 : List Cut := [⟨3,3,true,(544629/1000000)⟩, ⟨3,10,true,(894567/1000000)⟩, ⟨3,11,false,(6697/12500)⟩, ⟨23,5,false,(21829/25000)⟩, ⟨4,6,false,(75843/125000)⟩, ⟨5,1,false,(497489/1000000)⟩, ⟨24,8,true,(12461/100000)⟩, ⟨6,8,false,(489169/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((12757/100000),(253349/500000)), ((124579/1000000),(497489/1000000)), ((711201/1000000),(170717/200000)), ((544629/1000000),(857783/1000000)), ((108803/200000),(170717/200000)), ((544629/1000000),(87243/100000)), ((280257/1000000),(75843/125000)), ((14563/100000),(107833/250000)), ((12461/100000),(489169/1000000)), ((390561/1000000),(194561/250000)), ((894567/1000000),1), ((111303/500000),(6697/12500)), ((24971/200000),(31657/55000)), ((850789/1000000),1)]
def cutGroup5 : List Cut := [⟨25,9,false,(194561/250000)⟩, ⟨7,7,true,(14563/100000)⟩, ⟨8,7,false,(107833/250000)⟩, ⟨9,5,true,(544629/1000000)⟩, ⟨10,4,false,(170717/200000)⟩, ⟨11,0,true,(12757/100000)⟩, ⟨13,5,false,(87243/100000)⟩, ⟨14,12,true,(24971/200000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((127619/1000000),(253349/500000)), ((24971/200000),(497489/1000000)), ((711201/1000000),(170717/200000)), ((544629/1000000),(170717/200000)), ((544629/1000000),(170717/200000)), ((136169/250000),(87243/100000)), ((17891/62500),(75843/125000)), ((14563/100000),(107833/250000)), ((12461/100000),(489169/1000000)), ((392641/1000000),(194561/250000)), ((894567/1000000),1), ((227277/1000000),(6697/12500)), ((24971/200000),(31657/55000)), ((850789/1000000),1)]
def cutGroup6 : List Cut := [⟨15,1,true,(24971/200000)⟩, ⟨16,9,true,(392641/1000000)⟩, ⟨17,3,false,(170717/200000)⟩, ⟨17,4,true,(544629/1000000)⟩, ⟨26,5,true,(136169/250000)⟩, ⟨18,6,true,(17891/62500)⟩, ⟨19,0,true,(127619/1000000)⟩, ⟨0,11,true,(227277/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((127619/1000000),(25199/50000)), ((24971/200000),(495749/1000000)), ((711323/1000000),(851511/1000000)), ((137359/250000),(170717/200000)), ((544629/1000000),(170717/200000)), ((136169/250000),(87243/100000)), ((17891/62500),(75843/125000)), ((14563/100000),(107833/250000)), ((12461/100000),(489169/1000000)), ((392641/1000000),(194561/250000)), ((448569/500000),1), ((227277/1000000),(265713/500000)), ((24971/200000),(31657/55000)), ((170921/200000),1)]
def cutGroup7 : List Cut := [⟨21,2,true,(711323/1000000)⟩, ⟨21,13,true,(170921/200000)⟩, ⟨1,0,false,(25199/50000)⟩, ⟨2,1,false,(495749/1000000)⟩, ⟨3,2,false,(851511/1000000)⟩, ⟨3,3,true,(137359/250000)⟩, ⟨3,10,true,(448569/500000)⟩, ⟨3,11,false,(265713/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((127619/1000000),(25199/50000)), ((24971/200000),(123253/250000)), ((711323/1000000),(851511/1000000)), ((137359/250000),(170717/200000)), ((544629/1000000),(170717/200000)), ((136169/250000),(872381/1000000)), ((17891/62500),(602761/1000000)), ((73249/500000),(107833/250000)), ((15609/125000),(486051/1000000)), ((392641/1000000),(193973/250000)), ((448569/500000),1), ((227277/1000000),(265713/500000)), ((24971/200000),(31657/55000)), ((170921/200000),1)]
def cutGroup8 : List Cut := [⟨23,5,false,(872381/1000000)⟩, ⟨4,6,false,(602761/1000000)⟩, ⟨5,1,false,(123253/250000)⟩, ⟨24,8,true,(15609/125000)⟩, ⟨6,8,false,(486051/1000000)⟩, ⟨25,9,false,(388517/500000)⟩, ⟨27,9,false,(193973/250000)⟩, ⟨7,7,true,(73249/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((127983/1000000),(25199/50000)), ((62497/500000),(123253/250000)), ((711323/1000000),(851511/1000000)), ((137359/250000),(170717/200000)), ((544629/1000000),(851511/1000000)), ((137359/250000),(872017/1000000)), ((17891/62500),(602761/1000000)), ((73249/500000),(106881/250000)), ((15609/125000),(486051/1000000)), ((393509/1000000),(193973/250000)), ((448569/500000),1), ((227277/1000000),(265713/500000)), ((62497/500000),(31657/55000)), ((170921/200000),1)]
def cutGroup9 : List Cut := [⟨8,7,false,(106881/250000)⟩, ⟨9,5,true,(137359/250000)⟩, ⟨10,4,false,(851511/1000000)⟩, ⟨11,0,true,(127983/1000000)⟩, ⟨13,5,false,(872017/1000000)⟩, ⟨14,12,true,(62497/500000)⟩, ⟨15,1,true,(62497/500000)⟩, ⟨16,9,true,(393509/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨17,3,false,(851511/1000000)⟩, ⟨17,4,true,(137359/250000)⟩, ⟨18,6,true,(143961/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state20, e.Holds (areaVars W)) :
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
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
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
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  exact coordinate_bounds p hbox hs hstate20


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,0) false, Bracket.fact (6,8,2) false, Bracket.fact (7,8,9) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (0,6,8) true, Bracket.fact (2,4,6) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) true :: Bracket.fact (0,6,8) true :: Bracket.fact (2,4,6) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) true hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,4,6) true hBEP, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((31134281121/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-9200026521/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 7 false
            [(-1,[9]), (1,[1, 9]), (1,[3, 8]), (-1,[1, 3])] ((-36878728927/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-55985268007/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-9837855553/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 7 false
            [(-1,[4, 9]), (1,[2, 9]), (1,[8]), (-1,[2])] ((-24916292949/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-15239/125000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1902633675501/11000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (4,6,9) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((8261811271/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (4,7,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-17834768119/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (5,6,8) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((-53811681403/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (5,7,8) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((84812993143/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (1,6,8) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-1878213443/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (6,8,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  let tb17 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,0) false) :: (Bracket.fact (6,8,2) false) :: (Bracket.fact (7,8,9) true) :: tb13
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨1, .central false, .hull 2, .hull 3, false, false⟩, ⟨0, .central true, .hull 3, .hull 4, false, false⟩, ⟨0, .hull 6, .central true, .hull 5, false, true⟩]) ht13 (by rfl)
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

def seeds : List Endpoint := [⟨149, false, (112641/250000)⟩, ⟨145, false, (112641/250000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (187353980431/500000000000)⟩, ⟨124, false, (217363468259/250000000000)⟩, ⟨245, false, (80225285661/125000000000)⟩, ⟨239, false, (726517/1000000)⟩, ⟨123, false, (633535174789/1000000000000)⟩, ⟨69, false, (523303575027/1000000000000)⟩, ⟨45, false, (160113887373/250000000000)⟩, ⟨39, false, (8978164310757/11000000000000)⟩, ⟨13, false, (316776567687/500000000000)⟩, ⟨35, false, (851511/1000000)⟩, ⟨24, false, (168829238343/250000000000)⟩, ⟨23, false, (18307501883/50000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨469, true, (1902633675501/11000000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570154783921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (137359/250000)⟩, ⟨345, true, (148489/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨127, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨247, true, (279/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨69, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨56, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (112641/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((112641/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (112641/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((112641/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,8) false (187353980431/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((187353980431/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (217363468259/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((217363468259/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (80225285661/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((80225285661/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (726517/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((726517/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (633535174789/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((633535174789/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (523303575027/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((523303575027/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (160113887373/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((160113887373/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (8978164310757/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((8978164310757/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (316776567687/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((316776567687/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (851511/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((851511/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (168829238343/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((168829238343/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (18307501883/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((18307501883/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,6,9) false (1902633675501/11000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
              [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-1902633675501/11000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (570154783921/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-570154783921/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (137359/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-137359/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (148489/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-148489/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,9⟩
def clause : Clause := [[(-1,[345, 159]), (-1,[135, 459]), (1,[359, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,6,7⟩
def clause : Clause := [[(-1,[124, 167]), (-1,[126, 147]), (1,[127, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,0,3,6,7⟩
def clause : Clause := [[(-1,[39, 679]), (1,[69, 379]), (-1,[79, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,4,5,1,6⟩
def clause : Clause := [[(-1,[459, 169]), (1,[149, 569]), (-1,[469, 159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 6 3 4 5 8
def clause : Clause := [[(-1,[345, 68]), (-1,[458, 36]), (1,[358, 46]), (-1,[348, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 1 2 4 6 7
def clause : Clause := [[(-1,[246, 137]), (1,[467, 123]), (-1,[267, 134]), (-1,[247, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 4 5 0 3 7 9
def clause : Clause := [[(-1,[37, 459]), (-1,[379, 45]), (-1,[79, 345]), (1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(-1,[135, 679]), (-1,[159, 367]), (1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(-1,[35, 679]), (1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,5,6,7)
def clause : Clause := [[(1,[56]), (-1,[67]), (-1,[57]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (2,4,6,7)
def clause : Clause := [[(-1,[246]), (-1,[267]), (1,[247]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C25

namespace C26
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 0 5 3 6 7 9
def clause : Clause := [[(-1,[367, 59]), (-1,[679, 35]), (1,[379, 56]), (-1,[369, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 6 7 9
def clause : Clause := [[(1,[67, 139]), (-1,[679, 13]), (-1,[79, 136]), (-1,[69, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    signed_clause hs C25.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C25.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 53, 40], ⟨369, false, (444197/1000000)⟩⟩, ⟨.polynomial 1, [5, 37, 35], ⟨146, false, (341727/500000)⟩⟩, ⟨.polynomial 2, [6, 35, 23], ⟨247, false, (341727/500000)⟩⟩, ⟨.polynomial 3, [55, 48, 53, 49, 15], ⟨79, true, (26567/250000)⟩⟩, ⟨.polynomial 4, [41, 36, 40, 37, 1], ⟨126, true, (107089/1000000)⟩⟩, ⟨.polynomial 5, [60, 32, 58, 33, 16], ⟨356, true, (92783/500000)⟩⟩, ⟨.polynomial 6, [59, 31, 56, 33, 17], ⟨369, true, (142827/1000000)⟩⟩, ⟨.polynomial 7, [38, 26, 35, 29, 8], ⟨359, true, (148333/1000000)⟩⟩]
def state0 : List Endpoint := [⟨359, true, (148333/1000000)⟩, ⟨369, true, (142827/1000000)⟩, ⟨356, true, (92783/500000)⟩, ⟨126, true, (107089/1000000)⟩, ⟨79, true, (26567/250000)⟩, ⟨247, false, (341727/500000)⟩, ⟨146, false, (341727/500000)⟩, ⟨369, false, (444197/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [62, 27, 51, 36, 10], ⟨15, true, (114451/1000000)⟩⟩, ⟨.polynomial 9, [46, 27, 4, 30, 7], ⟨127, true, (109007/1000000)⟩⟩, ⟨.polynomial 10, [63, 27, 50, 37, 9], ⟨16, true, (58413/500000)⟩⟩, ⟨.polynomial 11, [61, 30, 54, 3, 13], ⟨59, true, (113531/1000000)⟩⟩, ⟨.polynomial 12, [62, 27, 8, 5, 20], ⟨379, true, (152339/1000000)⟩⟩, ⟨.polynomial 13, [35, 30, 33, 32, 13], ⟨569, true, (93289/1000000)⟩⟩, ⟨.polynomial 14, [45, 55, 37, 67, 43, 61, 17], ⟨46, true, (129181/1000000)⟩⟩, ⟨.polynomial 15, [51, 41, 47, 45, 50, 42, 22], ⟨467, true, (67631/500000)⟩⟩]
def state1 : List Endpoint := [⟨467, true, (67631/500000)⟩, ⟨46, true, (129181/1000000)⟩, ⟨569, true, (93289/1000000)⟩, ⟨379, true, (152339/1000000)⟩, ⟨59, true, (113531/1000000)⟩, ⟨16, true, (58413/500000)⟩, ⟨127, true, (109007/1000000)⟩, ⟨15, true, (114451/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [68, 38, 3, 65, 12, 47, 26], ⟨457, true, (103197/1000000)⟩⟩, ⟨.polynomial 17, [45, 32, 36, 41, 9, 35, 19], ⟨567, true, (54687/500000)⟩⟩, ⟨.polynomial 18, [73, 33, 64, 11, 70, 4, 26], ⟨357, true, (39691/200000)⟩⟩, ⟨.polynomial 19, [31, 72, 13], ⟨56, false, (114589/200000)⟩⟩, ⟨.polynomial 20, [73, 9, 47], ⟨13, true, (151413/500000)⟩⟩, ⟨.polynomial 21, [69, 67, 4], ⟨45, true, (289197/1000000)⟩⟩, ⟨.polynomial 22, [68, 64, 4], ⟨56, true, (147687/500000)⟩⟩, ⟨.polynomial 23, [59, 55, 7], ⟨247, true, (160631/500000)⟩⟩]
def state2 : List Endpoint := [⟨247, true, (160631/500000)⟩, ⟨56, true, (147687/500000)⟩, ⟨45, true, (289197/1000000)⟩, ⟨13, true, (151413/500000)⟩, ⟨56, false, (114589/200000)⟩, ⟨357, true, (39691/200000)⟩, ⟨567, true, (54687/500000)⟩, ⟨457, true, (103197/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [50, 11, 40], ⟨139, true, (338339/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [38, 61, 10, 81, 76, 63, 54], ⟨368, true, (59307/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [38, 20, 3, 79, 5, 17], ⟨16, true, (23509/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 3,9, true⟩, [39, 21, 4, 80, 37, 19], ⟨369, false, (427729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [40, 9, 74, 80, 78, 16], ⟨79, true, (22599/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,9, false⟩, [40, 56, 2, 82, 79, 4], ⟨369, true, (75769/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 2,3, true⟩, [40, 17, 1, 82, 44, 36], ⟨237, false, (558677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [41, 18, 2, 83, 9, 62, 53], ⟨457, true, (137301/1000000)⟩⟩]
def state3 : List Endpoint := [⟨457, true, (137301/1000000)⟩, ⟨237, false, (558677/1000000)⟩, ⟨369, true, (75769/500000)⟩, ⟨79, true, (22599/200000)⟩, ⟨369, false, (427729/1000000)⟩, ⟨16, true, (23509/200000)⟩, ⟨368, true, (59307/500000)⟩, ⟨139, true, (338339/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨457, true, (137301/1000000)⟩, ⟨237, false, (558677/1000000)⟩, ⟨369, true, (75769/500000)⟩, ⟨79, true, (22599/200000)⟩, ⟨369, false, (427729/1000000)⟩, ⟨368, true, (59307/500000)⟩, ⟨247, true, (160631/500000)⟩, ⟨56, true, (147687/500000)⟩, ⟨13, true, (151413/500000)⟩, ⟨56, false, (114589/200000)⟩, ⟨567, true, (54687/500000)⟩, ⟨467, true, (67631/500000)⟩, ⟨59, true, (113531/1000000)⟩, ⟨127, true, (109007/1000000)⟩, ⟨359, true, (148333/1000000)⟩, ⟨356, true, (92783/500000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (187353980431/500000000000)⟩, ⟨124, false, (217363468259/250000000000)⟩, ⟨245, false, (80225285661/125000000000)⟩, ⟨123, false, (633535174789/1000000000000)⟩, ⟨69, false, (523303575027/1000000000000)⟩, ⟨45, false, (160113887373/250000000000)⟩, ⟨39, false, (8978164310757/11000000000000)⟩, ⟨13, false, (316776567687/500000000000)⟩, ⟨35, false, (851511/1000000)⟩, ⟨24, false, (168829238343/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570154783921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (137359/250000)⟩, ⟨345, true, (148489/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 6, 8, 9, 11, 12, 14, 16, 20, 22, 24, 26, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 47, 49, 50, 51, 53, 55, 56, 58, 59, 60, 61, 62, 63, 64, 68, 69, 70, 71, 73, 74, 75, 76, 78, 80, 82, 85, 87, 88, 89, 90] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,4, true⟩, [22, 0, 49, 50, 26, 19], ⟨247, false, (572389/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 11, 47, 50, 48, 31, 29], ⟨179, true, (123191/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [23, 29, 5, 48, 55, 17, 16], ⟨357, true, (126673/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [24, 30, 6, 49, 54, 5], ⟨379, true, (19507/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 0,1, true⟩, [5, 37, 44, 48, 59, 12, 52], ⟨16, true, (15991/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,1, true⟩, [23, 36, 18, 11, 23], ⟨147, false, (87837/200000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [5, 17, 46, 47, 48, 19], ⟨126, true, (13047/100000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 4,1, true⟩, [6, 18, 47, 48, 25, 1], ⟨146, false, (658279/1000000)⟩⟩]
def state4 : List Endpoint := [⟨146, false, (658279/1000000)⟩, ⟨126, true, (13047/100000)⟩, ⟨147, false, (87837/200000)⟩, ⟨16, true, (15991/125000)⟩, ⟨379, true, (19507/125000)⟩, ⟨357, true, (126673/500000)⟩, ⟨179, true, (123191/1000000)⟩, ⟨247, false, (572389/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [0, 37, 19, 39, 50, 1], ⟨127, true, (116479/1000000)⟩⟩, ⟨.polynomial 25, [42, 19], ⟨35, true, (88653/125000)⟩⟩, ⟨.polynomial 26, [35, 59, 7], ⟨37, false, (101033/200000)⟩⟩, ⟨.polynomial 27, [63, 6, 46], ⟨13, true, (39241/125000)⟩⟩, ⟨.polynomial 28, [64, 57, 17], ⟨38, true, (152307/500000)⟩⟩, ⟨.polynomial 29, [59, 16, 40], ⟨69, true, (59799/200000)⟩⟩, ⟨.polynomial 1, [32, 55, 7], ⟨146, false, (20187/31250)⟩⟩, ⟨.polynomial 30, [49, 11, 13], ⟨139, true, (372247/1000000)⟩⟩]
def state5 : List Endpoint := [⟨139, true, (372247/1000000)⟩, ⟨146, false, (20187/31250)⟩, ⟨69, true, (59799/200000)⟩, ⟨38, true, (152307/500000)⟩, ⟨13, true, (39241/125000)⟩, ⟨37, false, (101033/200000)⟩, ⟨35, true, (88653/125000)⟩, ⟨127, true, (116479/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [45, 14, 43], ⟨169, true, (309191/1000000)⟩⟩, ⟨.polynomial 4, [59, 57, 58, 8, 16], ⟨126, true, (32921/250000)⟩⟩, ⟨.polynomial 5, [8, 53, 70, 54, 42], ⟨356, true, (187801/1000000)⟩⟩, ⟨.polynomial 6, [71, 3, 70, 54, 43], ⟨369, true, (31303/200000)⟩⟩, ⟨.polynomial 9, [62, 49, 2, 51, 5], ⟨127, true, (11887/100000)⟩⟩, ⟨.polynomial 10, [73, 4, 7, 56, 25], ⟨16, true, (33059/250000)⟩⟩, ⟨.polynomial 32, [55, 34, 49, 12, 2, 71, 31], ⟨379, true, (79477/500000)⟩⟩, ⟨.polynomial 14, [62, 68, 55, 75, 60, 30, 40], ⟨46, true, (26649/200000)⟩⟩]
def state6 : List Endpoint := [⟨46, true, (26649/200000)⟩, ⟨379, true, (79477/500000)⟩, ⟨16, true, (33059/250000)⟩, ⟨127, true, (11887/100000)⟩, ⟨369, true, (31303/200000)⟩, ⟨356, true, (187801/1000000)⟩, ⟨126, true, (32921/250000)⟩, ⟨169, true, (309191/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 33, [51, 12, 27, 59, 10, 58, 40], ⟨67, true, (97841/1000000)⟩⟩, ⟨.polynomial 15, [66, 59, 65, 63, 31, 60, 45], ⟨467, true, (70733/500000)⟩⟩, ⟨.polynomial 34, [16, 53, 40, 1, 38, 59, 49], ⟨567, true, (13941/125000)⟩⟩, ⟨.polynomial 19, [52, 79, 8], ⟨56, false, (57071/100000)⟩⟩, ⟨.polynomial 20, [80, 6, 63], ⟨13, true, (79559/250000)⟩⟩, ⟨.polynomial 35, [81, 4, 62], ⟨37, true, (283841/1000000)⟩⟩, ⟨.polynomial 22, [79, 5, 3], ⟨56, true, (302369/1000000)⟩⟩, ⟨.polynomial 36, [6, 34, 58], ⟨69, true, (75959/250000)⟩⟩]
def state7 : List Endpoint := [⟨69, true, (75959/250000)⟩, ⟨56, true, (302369/1000000)⟩, ⟨37, true, (283841/1000000)⟩, ⟨13, true, (79559/250000)⟩, ⟨56, false, (57071/100000)⟩, ⟨567, true, (13941/125000)⟩, ⟨467, true, (70733/500000)⟩, ⟨67, true, (97841/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨69, true, (75959/250000)⟩, ⟨56, true, (302369/1000000)⟩, ⟨37, true, (283841/1000000)⟩, ⟨13, true, (79559/250000)⟩, ⟨56, false, (57071/100000)⟩, ⟨567, true, (13941/125000)⟩, ⟨467, true, (70733/500000)⟩, ⟨67, true, (97841/1000000)⟩, ⟨46, true, (26649/200000)⟩, ⟨379, true, (79477/500000)⟩, ⟨127, true, (11887/100000)⟩, ⟨356, true, (187801/1000000)⟩, ⟨126, true, (32921/250000)⟩, ⟨169, true, (309191/1000000)⟩, ⟨38, true, (152307/500000)⟩, ⟨37, false, (101033/200000)⟩, ⟨35, true, (88653/125000)⟩, ⟨357, true, (126673/500000)⟩, ⟨247, false, (572389/1000000)⟩, ⟨59, true, (113531/1000000)⟩, ⟨359, true, (148333/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (187353980431/500000000000)⟩, ⟨124, false, (217363468259/250000000000)⟩, ⟨123, false, (633535174789/1000000000000)⟩, ⟨69, false, (523303575027/1000000000000)⟩, ⟨39, false, (8978164310757/11000000000000)⟩, ⟨13, false, (316776567687/500000000000)⟩, ⟨35, false, (851511/1000000)⟩, ⟨24, false, (168829238343/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570154783921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (137359/250000)⟩, ⟨345, true, (148489/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 19, 21, 22, 29, 31, 44, 46, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 81, 83, 84, 86, 88] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.polynomial 37, [23, 43, 12], ⟨146, false, (64477/100000)⟩⟩, ⟨.polynomial 23, [44, 43, 7], ⟨247, true, (163733/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [31, 45, 10, 55, 16, 47, 41], ⟨368, true, (61071/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [31, 20, 53, 5, 54, 22], ⟨79, true, (113641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [19, 39, 11, 56, 55, 13], ⟨369, true, (157027/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [31, 0, 5, 57, 31], ⟨369, false, (419361/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 11, 13, 56, 54, 38, 19], ⟨179, true, (128229/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [32, 37, 3, 14, 23, 18, 27], ⟨357, true, (256583/1000000)⟩⟩]
def state8 : List Endpoint := [⟨357, true, (256583/1000000)⟩, ⟨179, true, (128229/1000000)⟩, ⟨369, false, (419361/1000000)⟩, ⟨369, true, (157027/1000000)⟩, ⟨79, true, (113641/1000000)⟩, ⟨368, true, (61071/500000)⟩, ⟨247, true, (163733/500000)⟩, ⟨146, false, (64477/100000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [26, 14, 50, 51, 52, 18], ⟨126, true, (16509/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [8, 40, 15, 42, 53, 0], ⟨127, true, (2383/20000)⟩⟩, ⟨.polynomial 25, [45, 15], ⟨35, true, (355689/500000)⟩⟩, ⟨.polynomial 26, [39, 61, 3], ⟨37, false, (62741/125000)⟩⟩, ⟨.polynomial 28, [64, 59, 9], ⟨38, true, (154071/500000)⟩⟩, ⟨.polynomial 29, [20, 9, 43], ⟨69, true, (152241/500000)⟩⟩, ⟨.polynomial 1, [37, 57, 5], ⟨146, false, (322191/500000)⟩⟩, ⟨.polynomial 31, [46, 8, 45], ⟨169, true, (314229/1000000)⟩⟩]
def state9 : List Endpoint := [⟨169, true, (314229/1000000)⟩, ⟨146, false, (322191/500000)⟩, ⟨69, true, (152241/500000)⟩, ⟨38, true, (154071/500000)⟩, ⟨37, false, (62741/125000)⟩, ⟨35, true, (355689/500000)⟩, ⟨127, true, (2383/20000)⟩, ⟨126, true, (16509/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 4, [60, 58, 59, 6, 34], ⟨126, true, (66059/500000)⟩⟩, ⟨.polynomial 5, [6, 54, 69, 55, 44], ⟨356, true, (188117/1000000)⟩⟩, ⟨.polynomial 38, [70, 27, 69, 53, 6], ⟨369, true, (3951/25000)⟩⟩, ⟨.polynomial 9, [63, 50, 2, 52, 4], ⟨127, true, (29807/250000)⟩⟩, ⟨.polynomial 10, [72, 4, 6, 57, 14], ⟨16, true, (137209/1000000)⟩⟩, ⟨.polynomial 32, [56, 40, 51, 10, 2, 71, 25], ⟨379, true, (10011/62500)⟩⟩, ⟨.polynomial 14, [63, 69, 56, 74, 61, 23, 44], ⟨46, true, (134981/1000000)⟩⟩, ⟨.polynomial 33, [53, 26, 19, 60, 9, 59, 44], ⟨67, true, (6203/62500)⟩⟩]
def state10 : List Endpoint := [⟨67, true, (6203/62500)⟩, ⟨46, true, (134981/1000000)⟩, ⟨379, true, (10011/62500)⟩, ⟨16, true, (137209/1000000)⟩, ⟨127, true, (29807/250000)⟩, ⟨369, true, (3951/25000)⟩, ⟨356, true, (188117/1000000)⟩, ⟨126, true, (66059/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 15, [67, 60, 66, 64, 22, 61, 48], ⟨467, true, (142377/1000000)⟩⟩, ⟨.polynomial 34, [14, 55, 45, 1, 44, 60, 51], ⟨567, true, (112029/1000000)⟩⟩, ⟨.polynomial 19, [54, 78, 8], ⟨56, false, (285197/500000)⟩⟩, ⟨.polynomial 20, [79, 6, 64], ⟨13, true, (323209/1000000)⟩⟩, ⟨.polynomial 35, [80, 4, 63], ⟨37, true, (4457/15625)⟩⟩, ⟨.polynomial 22, [79, 5, 3], ⟨56, true, (304277/1000000)⟩⟩, ⟨.polynomial 36, [6, 26, 60], ⟨69, true, (305889/1000000)⟩⟩, ⟨.polynomial 37, [54, 74, 14], ⟨146, false, (40271/62500)⟩⟩]
def state11 : List Endpoint := [⟨146, false, (40271/62500)⟩, ⟨69, true, (305889/1000000)⟩, ⟨56, true, (304277/1000000)⟩, ⟨37, true, (4457/15625)⟩, ⟨13, true, (323209/1000000)⟩, ⟨56, false, (285197/500000)⟩, ⟨567, true, (112029/1000000)⟩, ⟨467, true, (142377/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨146, false, (40271/62500)⟩, ⟨69, true, (305889/1000000)⟩, ⟨56, true, (304277/1000000)⟩, ⟨37, true, (4457/15625)⟩, ⟨13, true, (323209/1000000)⟩, ⟨56, false, (285197/500000)⟩, ⟨567, true, (112029/1000000)⟩, ⟨467, true, (142377/1000000)⟩, ⟨67, true, (6203/62500)⟩, ⟨46, true, (134981/1000000)⟩, ⟨379, true, (10011/62500)⟩, ⟨127, true, (29807/250000)⟩, ⟨356, true, (188117/1000000)⟩, ⟨169, true, (314229/1000000)⟩, ⟨38, true, (154071/500000)⟩, ⟨37, false, (62741/125000)⟩, ⟨35, true, (355689/500000)⟩, ⟨357, true, (256583/1000000)⟩, ⟨247, false, (572389/1000000)⟩, ⟨59, true, (113531/1000000)⟩, ⟨359, true, (148333/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (187353980431/500000000000)⟩, ⟨124, false, (217363468259/250000000000)⟩, ⟨123, false, (633535174789/1000000000000)⟩, ⟨69, false, (523303575027/1000000000000)⟩, ⟨39, false, (8978164310757/11000000000000)⟩, ⟨13, false, (316776567687/500000000000)⟩, ⟨35, false, (851511/1000000)⟩, ⟨24, false, (168829238343/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570154783921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (137359/250000)⟩, ⟨345, true, (148489/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 19, 20, 21, 24, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 23, [43, 42, 7], ⟨247, true, (328377/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [30, 44, 10, 54, 15, 46, 40], ⟨368, true, (122627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [30, 19, 52, 5, 53, 21], ⟨79, true, (28457/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [18, 38, 11, 55, 54, 13], ⟨369, true, (79133/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [30, 0, 5, 56, 30], ⟨369, false, (104327/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [10, 11, 13, 55, 53, 37, 18], ⟨179, true, (12907/100000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [31, 36, 3, 14, 22, 18, 26], ⟨357, true, (257049/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,7), 6, 2,1, true⟩, [25, 14, 49, 50, 51, 18], ⟨126, true, (13213/100000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (13213/100000)⟩, ⟨357, true, (257049/1000000)⟩, ⟨179, true, (12907/100000)⟩, ⟨369, false, (104327/250000)⟩, ⟨369, true, (79133/500000)⟩, ⟨79, true, (28457/250000)⟩, ⟨368, true, (122627/1000000)⟩, ⟨247, true, (328377/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [8, 39, 15, 41, 52, 0], ⟨127, true, (119239/1000000)⟩⟩, ⟨.polynomial 25, [44, 15], ⟨35, true, (711879/1000000)⟩⟩, ⟨.polynomial 26, [38, 60, 3], ⟨37, false, (250731/500000)⟩⟩, ⟨.polynomial 28, [63, 58, 9], ⟨38, true, (308627/1000000)⟩⟩, ⟨.polynomial 29, [20, 9, 42], ⟨69, true, (76519/250000)⟩⟩, ⟨.polynomial 31, [44, 7, 43], ⟨169, true, (31507/100000)⟩⟩, ⟨.polynomial 4, [58, 56, 57, 5, 32], ⟨126, true, (33033/250000)⟩⟩, ⟨.polynomial 5, [5, 52, 67, 53, 42], ⟨356, true, (188191/1000000)⟩⟩]
def state13 : List Endpoint := [⟨356, true, (188191/1000000)⟩, ⟨126, true, (33033/250000)⟩, ⟨169, true, (31507/100000)⟩, ⟨69, true, (76519/250000)⟩, ⟨38, true, (308627/1000000)⟩, ⟨37, false, (250731/500000)⟩, ⟨35, true, (711879/1000000)⟩, ⟨127, true, (119239/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [68, 26, 67, 51, 5], ⟨369, true, (158413/1000000)⟩⟩, ⟨.polynomial 10, [69, 3, 4, 54, 12], ⟨16, true, (69213/500000)⟩⟩, ⟨.polynomial 32, [53, 37, 48, 8, 1, 68, 23], ⟨379, true, (160407/1000000)⟩⟩, ⟨.polynomial 14, [60, 66, 53, 71, 58, 21, 41], ⟨46, true, (27091/200000)⟩⟩, ⟨.polynomial 33, [50, 24, 17, 57, 7, 56, 41], ⟨67, true, (50079/500000)⟩⟩, ⟨.polynomial 15, [64, 57, 63, 61, 20, 58, 45], ⟨467, true, (14251/100000)⟩⟩, ⟨.polynomial 34, [12, 52, 42, 1, 41, 57, 48], ⟨567, true, (28063/250000)⟩⟩, ⟨.polynomial 19, [51, 75, 7], ⟨56, false, (7129/12500)⟩⟩]
def state14 : List Endpoint := [⟨56, false, (7129/12500)⟩, ⟨567, true, (28063/250000)⟩, ⟨467, true, (14251/100000)⟩, ⟨67, true, (50079/500000)⟩, ⟨46, true, (27091/200000)⟩, ⟨379, true, (160407/1000000)⟩, ⟨16, true, (69213/500000)⟩, ⟨369, true, (158413/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 20, [76, 6, 61], ⟨13, true, (162213/500000)⟩⟩, ⟨.polynomial 35, [77, 4, 60], ⟨37, true, (143079/500000)⟩⟩, ⟨.polynomial 22, [76, 5, 3], ⟨56, true, (30541/100000)⟩⟩, ⟨.polynomial 36, [6, 24, 57], ⟨69, true, (153493/500000)⟩⟩, ⟨.polynomial 37, [51, 71, 13], ⟨146, false, (322161/500000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [58, 72, 9, 82, 17, 74, 68], ⟨368, true, (61347/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [58, 23, 80, 4, 81, 49], ⟨79, true, (2279/20000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [20, 66, 10, 83, 82, 12], ⟨369, true, (19807/125000)⟩⟩]
def state15 : List Endpoint := [⟨369, true, (19807/125000)⟩, ⟨79, true, (2279/20000)⟩, ⟨368, true, (61347/500000)⟩, ⟨146, false, (322161/500000)⟩, ⟨69, true, (153493/500000)⟩, ⟨56, true, (30541/100000)⟩, ⟨37, true, (143079/500000)⟩, ⟨13, true, (162213/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def kept16 : List Endpoint := [⟨369, true, (19807/125000)⟩, ⟨79, true, (2279/20000)⟩, ⟨368, true, (61347/500000)⟩, ⟨146, false, (322161/500000)⟩, ⟨69, true, (153493/500000)⟩, ⟨56, true, (30541/100000)⟩, ⟨13, true, (162213/500000)⟩, ⟨56, false, (7129/12500)⟩, ⟨567, true, (28063/250000)⟩, ⟨467, true, (14251/100000)⟩, ⟨67, true, (50079/500000)⟩, ⟨379, true, (160407/1000000)⟩, ⟨356, true, (188191/1000000)⟩, ⟨126, true, (33033/250000)⟩, ⟨169, true, (31507/100000)⟩, ⟨35, true, (711879/1000000)⟩, ⟨247, false, (572389/1000000)⟩, ⟨59, true, (113531/1000000)⟩, ⟨359, true, (148333/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (187353980431/500000000000)⟩, ⟨69, false, (523303575027/1000000000000)⟩, ⟨39, false, (8978164310757/11000000000000)⟩, ⟨13, false, (316776567687/500000000000)⟩, ⟨35, false, (851511/1000000)⟩, ⟨24, false, (168829238343/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570154783921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (148489/1000000)⟩, ⟨267, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked16 : references state15 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 16, 17, 18, 22, 50, 51, 52, 53, 54, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept16 := by decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [22, 0, 4, 47, 22], ⟨369, false, (416211/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [8, 9, 11, 46, 44, 29, 15], ⟨179, true, (32303/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [23, 28, 3, 12, 17, 14, 20], ⟨357, true, (257163/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,1, true⟩, [6, 30, 12, 32, 42, 16], ⟨127, true, (59621/500000)⟩⟩, ⟨.polynomial 25, [35, 12], ⟨35, true, (356051/500000)⟩⟩, ⟨.polynomial 26, [29, 50, 2], ⟨37, false, (125337/250000)⟩⟩, ⟨.polynomial 28, [53, 48, 8], ⟨38, true, (154347/500000)⟩⟩, ⟨.polynomial 29, [17, 8, 33], ⟨69, true, (76777/250000)⟩⟩]
def state16 : List Endpoint := [⟨69, true, (76777/250000)⟩, ⟨38, true, (154347/500000)⟩, ⟨37, false, (125337/250000)⟩, ⟨35, true, (356051/500000)⟩, ⟨127, true, (59621/500000)⟩, ⟨357, true, (257163/1000000)⟩, ⟨179, true, (32303/250000)⟩, ⟨369, false, (416211/1000000)⟩] ++ kept16
theorem checked16 : replayWithCorners facts clauses kept16 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 31, [35, 6, 34], ⟨169, true, (78803/250000)⟩⟩, ⟨.polynomial 4, [48, 46, 47, 5, 25], ⟨126, true, (132133/1000000)⟩⟩, ⟨.polynomial 5, [5, 43, 57, 44, 33], ⟨356, true, (188223/1000000)⟩⟩, ⟨.polynomial 38, [58, 22, 57, 42, 5], ⟨369, true, (39623/250000)⟩⟩, ⟨.polynomial 10, [59, 3, 4, 45, 11], ⟨16, true, (139053/1000000)⟩⟩, ⟨.polynomial 32, [44, 30, 39, 8, 1, 58, 20], ⟨379, true, (160477/1000000)⟩⟩, ⟨.polynomial 14, [50, 56, 44, 61, 49, 19, 34], ⟨46, true, (16967/125000)⟩⟩, ⟨.polynomial 33, [41, 21, 16, 48, 7, 47, 34], ⟨67, true, (50239/500000)⟩⟩]
def state17 : List Endpoint := [⟨67, true, (50239/500000)⟩, ⟨46, true, (16967/125000)⟩, ⟨379, true, (160477/1000000)⟩, ⟨16, true, (139053/1000000)⟩, ⟨369, true, (39623/250000)⟩, ⟨356, true, (188223/1000000)⟩, ⟨126, true, (132133/1000000)⟩, ⟨169, true, (78803/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 34, [11, 42, 34, 0, 33, 47, 38], ⟨567, true, (22467/200000)⟩⟩, ⟨.polynomial 19, [41, 64, 6], ⟨56, false, (35643/62500)⟩⟩, ⟨.polynomial 20, [65, 5, 51], ⟨13, true, (325053/1000000)⟩⟩, ⟨.polynomial 35, [66, 3, 50], ⟨37, true, (143239/500000)⟩⟩, ⟨.polynomial 22, [65, 4, 3], ⟨56, true, (305813/1000000)⟩⟩, ⟨.polynomial 36, [5, 22, 47], ⟨69, true, (76857/250000)⟩⟩, ⟨.polynomial 39, [63, 12, 55], ⟨123, true, (318133/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [48, 61, 8, 71, 16, 63, 58], ⟨368, true, (122703/1000000)⟩⟩]
def state18 : List Endpoint := [⟨368, true, (122703/1000000)⟩, ⟨123, true, (318133/1000000)⟩, ⟨69, true, (76857/250000)⟩, ⟨56, true, (305813/1000000)⟩, ⟨37, true, (143239/500000)⟩, ⟨13, true, (325053/1000000)⟩, ⟨56, false, (35643/62500)⟩, ⟨567, true, (22467/200000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [48, 21, 69, 4, 70, 41], ⟨79, true, (14249/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [19, 56, 9, 72, 71, 11], ⟨369, true, (31701/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [48, 0, 4, 73, 48], ⟨369, false, (415769/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [9, 10, 11, 72, 70, 55, 18], ⟨179, true, (129237/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [49, 54, 3, 12, 23, 17, 46], ⟨357, true, (257213/1000000)⟩⟩, ⟨.polynomial 25, [60, 12], ⟨35, true, (142437/200000)⟩⟩, ⟨.polynomial 26, [54, 75, 1], ⟨37, false, (250649/500000)⟩⟩, ⟨.polynomial 28, [78, 73, 7], ⟨38, true, (308703/1000000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (308703/1000000)⟩, ⟨37, false, (250649/500000)⟩, ⟨35, true, (142437/200000)⟩, ⟨357, true, (257213/1000000)⟩, ⟨179, true, (129237/1000000)⟩, ⟨369, false, (415769/1000000)⟩, ⟨369, true, (31701/200000)⟩, ⟨79, true, (14249/125000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨38, true, (308703/1000000)⟩, ⟨37, false, (250649/500000)⟩, ⟨35, true, (142437/200000)⟩, ⟨357, true, (257213/1000000)⟩, ⟨179, true, (129237/1000000)⟩, ⟨369, false, (415769/1000000)⟩, ⟨79, true, (14249/125000)⟩, ⟨123, true, (318133/1000000)⟩, ⟨56, true, (305813/1000000)⟩, ⟨13, true, (325053/1000000)⟩, ⟨56, false, (35643/62500)⟩, ⟨67, true, (50239/500000)⟩, ⟨379, true, (160477/1000000)⟩, ⟨59, true, (113531/1000000)⟩, ⟨359, true, (148333/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨358, false, (187353980431/500000000000)⟩, ⟨69, false, (523303575027/1000000000000)⟩, ⟨39, false, (8978164310757/11000000000000)⟩, ⟨13, false, (316776567687/500000000000)⟩, ⟨35, false, (851511/1000000)⟩, ⟨24, false, (168829238343/250000000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570154783921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (148489/1000000)⟩, ⟨246, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 7, 9, 11, 13, 14, 16, 18, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 70, 72, 74, 75, 76, 77, 78, 79, 80, 81] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 29, [11, 6, 22], ⟨69, true, (30747/100000)⟩⟩, ⟨.polynomial 31, [24, 5, 23], ⟨169, true, (315237/1000000)⟩⟩, ⟨.polynomial 5, [4, 30, 41, 31, 21], ⟨356, true, (47059/250000)⟩⟩, ⟨.polynomial 38, [42, 15, 41, 29, 4], ⟨369, true, (158521/1000000)⟩⟩, ⟨.polynomial 10, [43, 2, 3, 32, 9], ⟨16, true, (17411/125000)⟩⟩, ⟨.polynomial 32, [31, 18, 27, 7, 1, 42, 15], ⟨379, true, (20063/125000)⟩⟩, ⟨.polynomial 14, [37, 40, 31, 45, 36, 14, 22], ⟨46, true, (33959/250000)⟩⟩, ⟨.polynomial 33, [29, 16, 13, 35, 6, 34, 22], ⟨67, true, (100617/1000000)⟩⟩]
def state20 : List Endpoint := [⟨67, true, (100617/1000000)⟩, ⟨46, true, (33959/250000)⟩, ⟨379, true, (20063/125000)⟩, ⟨16, true, (17411/125000)⟩, ⟨369, true, (158521/1000000)⟩, ⟨356, true, (47059/250000)⟩, ⟨169, true, (315237/1000000)⟩, ⟨69, true, (30747/100000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 34, [10, 30, 22, 0, 21, 34, 26], ⟨567, true, (11237/100000)⟩⟩, ⟨.polynomial 19, [29, 48, 6], ⟨56, false, (22811/40000)⟩⟩, ⟨.polynomial 20, [49, 5, 38], ⟨13, true, (40661/125000)⟩⟩, ⟨.polynomial 35, [50, 3, 37], ⟨37, true, (286617/1000000)⟩⟩, ⟨.polynomial 36, [4, 18, 34], ⟨69, true, (307609/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 3,8, false⟩, [34, 45, 6, 53, 13, 46, 43], ⟨368, true, (24541/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [34, 17, 51, 2, 52, 27], ⟨79, true, (114011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [16, 41, 7, 54, 53, 9], ⟨369, true, (79263/500000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (79263/500000)⟩, ⟨79, true, (114011/1000000)⟩, ⟨368, true, (24541/200000)⟩, ⟨69, true, (307609/1000000)⟩, ⟨37, true, (286617/1000000)⟩, ⟨13, true, (40661/125000)⟩, ⟨56, false, (22811/40000)⟩, ⟨567, true, (11237/100000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [34, 0, 3, 55, 34], ⟨369, false, (103897/250000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [7, 8, 9, 54, 52, 41, 15], ⟨179, true, (64621/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [35, 40, 3, 10, 20, 15, 32], ⟨357, true, (16077/62500)⟩⟩, ⟨.polynomial 25, [45, 10], ⟨35, true, (35611/50000)⟩⟩, ⟨.polynomial 26, [40, 57, 1], ⟨37, false, (501279/1000000)⟩⟩, ⟨.polynomial 28, [60, 55, 7], ⟨38, true, (61741/200000)⟩⟩, ⟨.polynomial 29, [14, 7, 44], ⟨69, true, (76907/250000)⟩⟩, ⟨.polynomial 31, [46, 5, 45], ⟨169, true, (157621/500000)⟩⟩]
def state22 : List Endpoint := [⟨169, true, (157621/500000)⟩, ⟨69, true, (76907/250000)⟩, ⟨38, true, (61741/200000)⟩, ⟨37, false, (501279/1000000)⟩, ⟨35, true, (35611/50000)⟩, ⟨357, true, (16077/62500)⟩, ⟨179, true, (64621/500000)⟩, ⟨369, false, (103897/250000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨169, true, (157621/500000)⟩, ⟨69, true, (76907/250000)⟩, ⟨38, true, (61741/200000)⟩, ⟨37, false, (501279/1000000)⟩, ⟨35, true, (35611/50000)⟩, ⟨357, true, (16077/62500)⟩, ⟨369, false, (103897/250000)⟩, ⟨79, true, (114011/1000000)⟩, ⟨13, true, (40661/125000)⟩, ⟨56, false, (22811/40000)⟩, ⟨379, true, (20063/125000)⟩, ⟨123, true, (318133/1000000)⟩, ⟨59, true, (113531/1000000)⟩, ⟨359, true, (148333/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨69, false, (523303575027/1000000000000)⟩, ⟨39, false, (8978164310757/11000000000000)⟩, ⟨13, false, (316776567687/500000000000)⟩, ⟨35, false, (851511/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (570154783921/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 7, 9, 13, 14, 18, 31, 37, 38, 39, 41, 42, 43, 44, 46, 47, 48, 50, 51, 52, 53, 54, 58, 59, 60, 61, 62, 63, 65] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 5, [4, 24, 32, 25, 17], ⟨356, true, (188241/1000000)⟩⟩, ⟨.polynomial 38, [33, 11, 32, 23, 4], ⟨369, true, (39633/250000)⟩⟩, ⟨.polynomial 10, [34, 2, 3, 26, 8], ⟨16, true, (27877/200000)⟩⟩, ⟨.polynomial 32, [25, 15, 22, 7, 1, 33, 12], ⟨379, true, (40129/250000)⟩⟩, ⟨.polynomial 33, [23, 12, 11, 28, 5, 27, 18], ⟨67, true, (1573/15625)⟩⟩, ⟨.polynomial 34, [9, 24, 18, 0, 17, 27, 21], ⟨567, true, (1756/15625)⟩⟩, ⟨.polynomial 19, [24, 38, 5], ⟨56, false, (57027/100000)⟩⟩, ⟨.polynomial 20, [39, 4, 31], ⟨13, true, (65077/200000)⟩⟩]
def state23 : List Endpoint := [⟨13, true, (65077/200000)⟩, ⟨56, false, (57027/100000)⟩, ⟨567, true, (1756/15625)⟩, ⟨67, true, (1573/15625)⟩, ⟨379, true, (40129/250000)⟩, ⟨16, true, (27877/200000)⟩, ⟨369, true, (39633/250000)⟩, ⟨356, true, (188241/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 35, [40, 3, 30], ⟨37, true, (17917/62500)⟩⟩, ⟨.polynomial 36, [4, 16, 28], ⟨69, true, (307683/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [28, 15, 40, 1, 41, 22], ⟨79, true, (57009/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [14, 33, 6, 43, 42, 7], ⟨369, true, (79267/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [28, 0, 2, 44, 28], ⟨369, false, (207757/500000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [6, 7, 8, 43, 41, 34, 13], ⟨179, true, (129243/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [29, 33, 3, 9, 18, 13, 27], ⟨357, true, (6431/25000)⟩⟩, ⟨.polynomial 25, [37, 9], ⟨35, true, (356117/500000)⟩⟩]
def state24 : List Endpoint := [⟨35, true, (356117/500000)⟩, ⟨357, true, (6431/25000)⟩, ⟨179, true, (129243/1000000)⟩, ⟨369, false, (207757/500000)⟩, ⟨369, true, (79267/500000)⟩, ⟨79, true, (57009/500000)⟩, ⟨69, true, (307683/1000000)⟩, ⟨37, true, (17917/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 26, [34, 46, 1], ⟨37, false, (501271/1000000)⟩⟩, ⟨.polynomial 29, [12, 6, 36], ⟨69, true, (30769/100000)⟩⟩, ⟨.polynomial 31, [38, 4, 37], ⟨169, true, (315243/1000000)⟩⟩, ⟨.polynomial 5, [3, 43, 51, 44, 36], ⟨356, true, (188243/1000000)⟩⟩, ⟨.polynomial 38, [52, 16, 51, 42, 3], ⟨369, true, (19817/125000)⟩⟩, ⟨.polynomial 10, [53, 2, 3, 45, 8], ⟨16, true, (4357/31250)⟩⟩, ⟨.polynomial 32, [44, 34, 41, 6, 1, 52, 15], ⟨379, true, (4013/25000)⟩⟩, ⟨.polynomial 33, [42, 15, 12, 47, 5, 46, 37], ⟨67, true, (20139/200000)⟩⟩]
def state25 : List Endpoint := [⟨67, true, (20139/200000)⟩, ⟨379, true, (4013/25000)⟩, ⟨16, true, (4357/31250)⟩, ⟨369, true, (19817/125000)⟩, ⟨356, true, (188243/1000000)⟩, ⟨169, true, (315243/1000000)⟩, ⟨69, true, (30769/100000)⟩, ⟨37, false, (501271/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 34, [8, 43, 37, 0, 36, 46, 40], ⟨567, true, (11239/100000)⟩⟩, ⟨.polynomial 19, [43, 57, 5], ⟨56, false, (142567/250000)⟩⟩, ⟨.polynomial 20, [58, 4, 50], ⟨13, true, (20339/62500)⟩⟩, ⟨.polynomial 35, [59, 3, 49], ⟨37, true, (57339/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [46, 13, 58, 0, 59, 40], ⟨79, true, (114021/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [44, 48, 0, 5, 13, 9, 42], ⟨357, true, (257243/1000000)⟩⟩, ⟨.polynomial 25, [52, 5], ⟨35, true, (8903/12500)⟩⟩, ⟨.polynomial 26, [49, 61, 1], ⟨37, false, (125317/250000)⟩⟩]
def state26 : List Endpoint := [⟨37, false, (125317/250000)⟩, ⟨35, true, (8903/12500)⟩, ⟨357, true, (257243/1000000)⟩, ⟨79, true, (114021/1000000)⟩, ⟨37, true, (57339/200000)⟩, ⟨13, true, (20339/62500)⟩, ⟨56, false, (142567/250000)⟩, ⟨567, true, (11239/100000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨37, false, (125317/250000)⟩, ⟨35, true, (8903/12500)⟩, ⟨357, true, (257243/1000000)⟩, ⟨79, true, (114021/1000000)⟩, ⟨13, true, (20339/62500)⟩, ⟨56, false, (142567/250000)⟩, ⟨67, true, (20139/200000)⟩, ⟨379, true, (4013/25000)⟩, ⟨169, true, (315243/1000000)⟩, ⟨38, true, (61741/200000)⟩, ⟨123, true, (318133/1000000)⟩, ⟨59, true, (113531/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨39, false, (8978164310757/11000000000000)⟩, ⟨35, false, (851511/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨17, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 5, 6, 8, 9, 13, 34, 43, 44, 46, 48, 50, 51, 53, 54, 55, 56, 58, 59, 61, 62, 63, 64, 65] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.polynomial 29, [6, 3, 15], ⟨69, true, (76929/250000)⟩⟩, ⟨.polynomial 38, [26, 8, 25, 18, 1], ⟨369, true, (79269/500000)⟩⟩, ⟨.polynomial 32, [19, 13, 17, 3, 0, 25, 7], ⟨379, true, (80261/500000)⟩⟩, ⟨.polynomial 33, [18, 7, 6, 22, 2, 21, 15], ⟨67, true, (3147/31250)⟩⟩, ⟨.polynomial 35, [29, 0, 21], ⟨37, true, (17919/62500)⟩⟩, ⟨.polynomial 36, [1, 8, 20], ⟨69, true, (12309/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,9, true⟩, [20, 8, 29, 1, 30, 17], ⟨79, true, (57011/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [7, 24, 3, 32, 31, 4], ⟨369, true, (158539/1000000)⟩⟩]
def state27 : List Endpoint := [⟨369, true, (158539/1000000)⟩, ⟨79, true, (57011/500000)⟩, ⟨69, true, (12309/40000)⟩, ⟨37, true, (17919/62500)⟩, ⟨67, true, (3147/31250)⟩, ⟨379, true, (80261/500000)⟩, ⟨369, true, (79269/500000)⟩, ⟨69, true, (76929/250000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 3,9, true⟩, [21, 0, 2, 33, 21], ⟨369, false, (25967/62500)⟩⟩, ⟨.polynomial 29, [5, 2, 24], ⟨69, true, (153863/500000)⟩⟩, ⟨.polynomial 10, [35, 18, 0, 29, 1], ⟨16, true, (69723/500000)⟩⟩, ⟨.polynomial 20, [36, 0, 30], ⟨13, true, (162723/500000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (162723/500000)⟩, ⟨16, true, (69723/500000)⟩, ⟨69, true, (153863/500000)⟩, ⟨369, false, (25967/62500)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10]), ((-61741/200000),[])]
def factor2 : Polynomial := [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-162723/500000),[])]
def factor4 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-318133/1000000),[])]
def factor5 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[5, 8]), (-1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[8, 13]), (1,[7, 8]), (1,[6, 13]), (1,[9, 12]), (-1,[6, 9]), (-1,[7, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[4, 9]), (1,[0, 4]), (1,[8]), (-1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[2, 7]), (-1,[0, 2]), (1,[0, 6]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[6, 11]), (-1,[0, 6]), (-1,[7, 10]), (1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[5]),(-1,[3])]
def factor14 : Polynomial := [(1,[2]),(-1,[4])]
def factor15 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[9]), (-1,[7]), ((-62/251),[])]
def factor20 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation21
def rel : Relation := Relation.quad (0,2,6,9) [7] false
end CoordinateRelation21
def factor21 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[6, 13]), (-1,[7, 12]), (1,[0, 12]), ((-449/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21]
theorem coordinateFactors_hold (p : MixedPlacement a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state28, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨38, true, (61741/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,8) true hs (by decide) (by decide +kernel)
    change (((61741/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,8)) at he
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
  · have he := hb (⟨13, true, (162723/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((162723/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨123, true, (318133/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((318133/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨17, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨679, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (6,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (6,7,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨57, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨36, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.bc_separation.1 (Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel))
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.contact_order
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,6,9) [7] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation21.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation21.rel.index facts true).getD [] = (CoordinateRelation21.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation21.rel.terms) hs (by decide +kernel) hr
    unfold factor21
    norm_num [CoordinateRelation21.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]

def terminalBox : Box := [((128593/1000000),(30507/62500)), ((125199/1000000),(120953/250000)), ((711461/1000000),(848373/1000000)), ((69727/125000),(848373/1000000)), ((69727/125000),(848373/1000000)), ((69727/125000),(871407/1000000)), ((59119/200000),(299147/500000)), ((73751/500000),(418101/1000000)), ((125171/1000000),(241327/500000)), ((394513/1000000),(76447/100000)), ((901073/1000000),1), ((235503/1000000),(105307/200000)), ((125199/1000000),(31657/55000)), ((858949/1000000),1)]

def box0 : Box := [((16001/125000),(489819/1000000)), ((62497/500000),(486687/1000000)), ((711383/1000000),(13289/15625)), ((275841/500000),(851511/1000000)), ((137359/250000),(851511/1000000)), ((137359/250000),(872017/1000000)), ((143961/500000),(602761/1000000)), ((73249/500000),(106881/250000)), ((15609/125000),(486051/1000000)), ((393509/1000000),(193973/250000)), ((448569/500000),1), ((14341/62500),(265713/500000)), ((62497/500000),(31657/55000)), ((428251/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(16001/125000)⟩, ⟨1,11,true,(14341/62500)⟩, ⟨2,2,true,(711383/1000000)⟩, ⟨2,13,true,(428251/500000)⟩, ⟨3,0,false,(489819/1000000)⟩, ⟨4,1,false,(486687/1000000)⟩, ⟨5,2,false,(13289/15625)⟩, ⟨5,3,true,(275841/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((16001/125000),(489819/1000000)), ((62497/500000),(486687/1000000)), ((711383/1000000),(13289/15625)), ((275841/500000),(851511/1000000)), ((137359/250000),(851511/1000000)), ((137359/250000),(108999/125000)), ((143961/500000),(300479/500000)), ((29381/200000),(106881/250000)), ((62501/500000),(121163/250000)), ((393509/1000000),(770581/1000000)), ((449187/500000),1), ((14341/62500),(105857/200000)), ((62497/500000),(31657/55000)), ((428251/500000),1)]
def cutGroup1 : List Cut := [⟨5,10,true,(449187/500000)⟩, ⟨5,11,false,(105857/200000)⟩, ⟨6,5,false,(108999/125000)⟩, ⟨7,6,false,(300479/500000)⟩, ⟨8,8,true,(62501/500000)⟩, ⟨9,8,false,(121163/250000)⟩, ⟨10,9,false,(770581/1000000)⟩, ⟨11,7,true,(29381/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((128187/1000000),(489819/1000000)), ((62531/500000),(486687/1000000)), ((711383/1000000),(13289/15625)), ((275841/500000),(851511/1000000)), ((137359/250000),(13289/15625)), ((275841/500000),(871813/1000000)), ((143961/500000),(300479/500000)), ((29381/200000),(420537/1000000)), ((62501/500000),(121163/250000)), ((98479/250000),(770581/1000000)), ((449187/500000),1), ((14341/62500),(105857/200000)), ((62531/500000),(31657/55000)), ((428251/500000),1)]
def cutGroup2 : List Cut := [⟨12,7,false,(420537/1000000)⟩, ⟨13,5,true,(275841/500000)⟩, ⟨14,4,false,(13289/15625)⟩, ⟨15,0,true,(128187/1000000)⟩, ⟨16,5,false,(871813/1000000)⟩, ⟨17,12,true,(62531/500000)⟩, ⟨18,1,true,(62531/500000)⟩, ⟨19,9,true,(98479/250000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((128199/1000000),(489159/1000000)), ((62531/500000),(486687/1000000)), ((711413/1000000),(13289/15625)), ((275841/500000),(13289/15625)), ((275841/500000),(13289/15625)), ((275841/500000),(871813/1000000)), ((29451/100000),(300479/500000)), ((29381/200000),(420537/1000000)), ((62501/500000),(121163/250000)), ((98479/250000),(770581/1000000)), ((449187/500000),1), ((29403/125000),(105857/200000)), ((62531/500000),(31657/55000)), ((857433/1000000),1)]
def cutGroup3 : List Cut := [⟨20,3,false,(13289/15625)⟩, ⟨20,4,true,(275841/500000)⟩, ⟨21,6,true,(29451/100000)⟩, ⟨0,0,true,(128199/1000000)⟩, ⟨1,11,true,(29403/125000)⟩, ⟨2,2,true,(711413/1000000)⟩, ⟨2,13,true,(857433/1000000)⟩, ⟨3,0,false,(489159/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((128199/1000000),(489159/1000000)), ((62531/500000),(485587/1000000)), ((711413/1000000),(53053/62500)), ((557483/1000000),(13289/15625)), ((275841/500000),(13289/15625)), ((275841/500000),(871801/1000000)), ((29451/100000),(18723/31250)), ((29381/200000),(420537/1000000)), ((62533/500000),(121163/250000)), ((98479/250000),(770581/1000000)), ((28143/31250),1), ((29403/125000),(528237/1000000)), ((62531/500000),(31657/55000)), ((857433/1000000),1)]
def cutGroup4 : List Cut := [⟨4,1,false,(485587/1000000)⟩, ⟨5,2,false,(53053/62500)⟩, ⟨5,3,true,(557483/1000000)⟩, ⟨5,10,true,(28143/31250)⟩, ⟨5,11,false,(528237/1000000)⟩, ⟨6,5,false,(871801/1000000)⟩, ⟨7,6,false,(18723/31250)⟩, ⟨8,8,true,(62533/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((128491/1000000),(489159/1000000)), ((62531/500000),(485587/1000000)), ((711413/1000000),(53053/62500)), ((557483/1000000),(13289/15625)), ((275841/500000),(53053/62500)), ((557483/1000000),(871509/1000000)), ((29451/100000),(18723/31250)), ((147273/1000000),(419573/1000000)), ((62533/500000),(241651/500000)), ((98479/250000),(768107/1000000)), ((28143/31250),1), ((29403/125000),(528237/1000000)), ((62531/500000),(31657/55000)), ((857433/1000000),1)]
def cutGroup5 : List Cut := [⟨9,8,false,(241651/500000)⟩, ⟨10,9,false,(768107/1000000)⟩, ⟨11,7,true,(147273/1000000)⟩, ⟨12,7,false,(419573/1000000)⟩, ⟨13,5,true,(557483/1000000)⟩, ⟨14,4,false,(53053/62500)⟩, ⟨15,0,true,(128491/1000000)⟩, ⟨16,5,false,(871509/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((128509/1000000),(489159/1000000)), ((25033/200000),(485587/1000000)), ((711413/1000000),(53053/62500)), ((557483/1000000),(53053/62500)), ((557483/1000000),(53053/62500)), ((557483/1000000),(871509/1000000)), ((9219/31250),(18723/31250)), ((147273/1000000),(419573/1000000)), ((62533/500000),(241651/500000)), ((98571/250000),(768107/1000000)), ((28143/31250),1), ((235503/1000000),(528237/1000000)), ((25033/200000),(31657/55000)), ((857433/1000000),1)]
def cutGroup6 : List Cut := [⟨17,12,true,(25033/200000)⟩, ⟨18,1,true,(25033/200000)⟩, ⟨19,9,true,(98571/250000)⟩, ⟨20,3,false,(53053/62500)⟩, ⟨20,4,true,(557483/1000000)⟩, ⟨21,6,true,(9219/31250)⟩, ⟨0,0,true,(128509/1000000)⟩, ⟨1,11,true,(235503/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((128509/1000000),(30507/62500)), ((25033/200000),(120953/250000)), ((711461/1000000),(848373/1000000)), ((69727/125000),(53053/62500)), ((557483/1000000),(53053/62500)), ((557483/1000000),(871509/1000000)), ((9219/31250),(18723/31250)), ((147273/1000000),(419573/1000000)), ((62533/500000),(241651/500000)), ((98571/250000),(768107/1000000)), ((901073/1000000),1), ((235503/1000000),(105307/200000)), ((25033/200000),(31657/55000)), ((858949/1000000),1)]
def cutGroup7 : List Cut := [⟨2,2,true,(711461/1000000)⟩, ⟨2,13,true,(858949/1000000)⟩, ⟨3,0,false,(30507/62500)⟩, ⟨4,1,false,(120953/250000)⟩, ⟨5,2,false,(848373/1000000)⟩, ⟨5,3,true,(69727/125000)⟩, ⟨5,10,true,(901073/1000000)⟩, ⟨5,11,false,(105307/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((128509/1000000),(30507/62500)), ((25033/200000),(120953/250000)), ((711461/1000000),(848373/1000000)), ((69727/125000),(53053/62500)), ((557483/1000000),(53053/62500)), ((69727/125000),(871491/1000000)), ((9219/31250),(299147/500000)), ((73751/500000),(418101/1000000)), ((125171/1000000),(241327/500000)), ((98571/250000),(76447/100000)), ((901073/1000000),1), ((235503/1000000),(105307/200000)), ((25033/200000),(31657/55000)), ((858949/1000000),1)]
def cutGroup8 : List Cut := [⟨6,5,false,(871491/1000000)⟩, ⟨7,6,false,(299147/500000)⟩, ⟨8,8,true,(125171/1000000)⟩, ⟨9,8,false,(241327/500000)⟩, ⟨10,9,false,(76447/100000)⟩, ⟨11,7,true,(73751/500000)⟩, ⟨12,7,false,(418101/1000000)⟩, ⟨13,5,true,(69727/125000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((128593/1000000),(30507/62500)), ((125199/1000000),(120953/250000)), ((711461/1000000),(848373/1000000)), ((69727/125000),(848373/1000000)), ((69727/125000),(848373/1000000)), ((69727/125000),(871407/1000000)), ((9219/31250),(299147/500000)), ((73751/500000),(418101/1000000)), ((125171/1000000),(241327/500000)), ((394513/1000000),(76447/100000)), ((901073/1000000),1), ((235503/1000000),(105307/200000)), ((125199/1000000),(31657/55000)), ((858949/1000000),1)]
def cutGroup9 : List Cut := [⟨14,4,false,(848373/1000000)⟩, ⟨15,0,true,(128593/1000000)⟩, ⟨16,5,false,(871407/1000000)⟩, ⟨17,12,true,(125199/1000000)⟩, ⟨18,1,true,(125199/1000000)⟩, ⟨19,9,true,(394513/1000000)⟩, ⟨20,3,false,(848373/1000000)⟩, ⟨20,4,true,(69727/125000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def cutGroup10 : List Cut := [⟨21,6,true,(59119/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedPlacement a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state28, e.Holds (areaVars W)) :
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
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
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
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hstate25 := replayWithCorners_sound hs hx hr hstate24 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hkept27 := retain_endpoints hstate26 retainChecked27
  have hstate27 := replayWithCorners_sound hs hx hr hkept27 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  exact coordinate_bounds p hbox hs hstate28


end Stage1

theorem bounds_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds true (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBEP : OrientHolds true (Bracket.eval W (2,4,6))) : Stage1.terminalBox.Holds (coords a h b c e f X) := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP
  exact Stage1.phaseOne_box p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBEP

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.BoundsRpmmpmppp
