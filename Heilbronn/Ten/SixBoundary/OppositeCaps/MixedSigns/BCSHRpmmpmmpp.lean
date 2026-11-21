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

/-! The scalar contradiction of the BC/SH route Rpmmpmmpp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmmpp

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

def facts : List SFact := [Bracket.fact (2,5,6) false, Bracket.fact (2,4,6) false, Bracket.fact (0,8,7) true, Bracket.fact (2,9,6) false, Bracket.fact (7,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,7) true] ++ base

theorem signs_hold (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,7) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) true hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb15 := (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: tb10
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 4, false, true⟩]) ht10 (by rfl)
  have hf15 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht15 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht15 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb16 := (Bracket.fact (2,9,6) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb17 := (Bracket.fact (0,8,7) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (4,0,7)) (sg := true) ht17 (by decide), Bracket.read_sound (b := (0,2,7)) (sg := true) ht17 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,6)) (sg := true) ht17 (by decide)) (Bracket.read_sound (b := (0,2,6)) (sg := true) ht17 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb18 := (Bracket.fact (2,4,6) false) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,5,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 5) (W 0) := ⟨Bracket.read_sound (b := (2,5,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (5,0,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 5) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,5,6) false
    exact h
  let tb19 := (Bracket.fact (2,5,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  exact ht19

def seeds : List Endpoint := [⟨169, false, (2859080056817/5500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨235, false, (189/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨58, false, (220/251)⟩, ⟨46, false, (4727271046027/7843750000000)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨25, false, (69/100)⟩, ⟨24, false, (69/100)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨124, true, (48558548343/100000000000)⟩, ⟨245, true, (5275891581/31500500000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨57, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (660761559/3937562500)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedPlacement a h b c e f X) (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (2859080056817/5500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((2859080056817/5500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (3,5,1) true (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((220/251))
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
    cap_seed hs (2,3,4) true (41580/63001) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((41580/63001))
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
    cap_seed hs (0,5,8) false (220/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((220/251))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,6) false (4727271046027/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 6 false
              [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6])] ((4727271046027/7843750000000))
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
    cap_seed hs (0,2,5) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (0,2,4) true (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (48558548343/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-48558548343/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,5) true (5275891581/31500500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 4 5 false
              [(-1,[]), (1,[1]), (1,[3, 4]), (-1,[1, 3])] ((-5275891581/31500500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (660761559/3937562500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-660761559/3937562500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(1,[34, 57]), (-1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [[(-1,[34, 59]), (1,[35, 49]), (-1,[39, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,7,9⟩
def clause : Clause := [[(1,[34, 79]), (-1,[37, 49]), (-1,[39, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,1,6,9⟩
def clause : Clause := [[(1,[13, 369]), (-1,[36, 139]), (-1,[39, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨7,0,2,3,5⟩
def clause : Clause := [[(1,[27, 357]), (-1,[37, 257]), (-1,[57, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 0 3 2 4 5 7
def clause : Clause := [[(-1,[245, 37]), (-1,[457, 23]), (-1,[257, 34]), (1,[247, 35])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (1,[357, 24]), (-1,[257, 34]), (-1,[237, 45])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 0 4 3 6 7 9
def clause : Clause := [[(-1,[367, 49]), (-1,[679, 34]), (1,[379, 46]), (-1,[369, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 1 6 7 9
def clause : Clause := [[(-1,[167, 49]), (-1,[679, 14]), (1,[179, 46]), (-1,[169, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 2 4 0 3 1 6
def clause : Clause := [[(-1,[13, 246]), (-1,[136, 24]), (1,[16, 234]), (-1,[36, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 2 4 0 3 6 7
def clause : Clause := [[(-1,[36, 247]), (-1,[367, 24]), (1,[67, 234]), (-1,[37, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 7 0 3 4 5
def clause : Clause := [[(-1,[34, 257]), (-1,[345, 27]), (-1,[45, 237]), (1,[35, 247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 4 6 2 3 5 7
def clause : Clause := [[(1,[235, 467]), (-1,[357, 246]), (-1,[257, 346]), (-1,[237, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 6 7 0 3 4 5
def clause : Clause := [[(-1,[34, 567]), (-1,[345, 67]), (-1,[45, 367]), (1,[35, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 6 7 0 3 4 9
def clause : Clause := [[(-1,[34, 679]), (-1,[349, 67]), (-1,[49, 367]), (1,[39, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 6 7 0 3 5 9
def clause : Clause := [[(-1,[35, 679]), (-1,[359, 67]), (-1,[59, 367]), (1,[39, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(1,[24]), (-1,[47]), (-1,[27]), (-1,[247])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.supportPent (5,7,2,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C27

namespace C28
def rel : Relation := Relation.supportPent (4,6,2,7,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C28

namespace C29
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C29

namespace C30
def rel : Relation := Relation.fan (0,2,4) 7
def clause : Clause := [[(1,[24]), (-1,[27]), (-1,[247]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (-1,[36, 347]), (1,[37, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨3,0,5,6,7⟩
def clause : Clause := [[(-1,[35, 367]), (-1,[36, 357]), (1,[37, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨3,0,6,7,9⟩
def clause : Clause := [[(-1,[36, 379]), (1,[37, 369]), (-1,[39, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨7,0,3,4,9⟩
def clause : Clause := [[(-1,[37, 479]), (-1,[47, 379]), (1,[79, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (1,[79]), (-1,[49]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(1,[347]), (-1,[379]), (-1,[349]), (1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [[(-1,[37, 679]), (1,[67, 379]), (-1,[79, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(-1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 6 7 4 5 1 9
def clause : Clause := [[(-1,[145, 679]), (-1,[159, 467]), (1,[149, 567]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,4,6,7)
def clause : Clause := [[(1,[46]), (-1,[67]), (-1,[47]), (-1,[467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,6,9) 7
def clause : Clause := [[(1,[69]), (-1,[67]), (-1,[679]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.plucker ⟨3,0,6,7,8⟩
def clause : Clause := [[(-1,[36, 378]), (1,[37, 368]), (-1,[38, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.plucker ⟨6,0,3,1,9⟩
def clause : Clause := [[(-1,[36, 169]), (1,[16, 369]), (-1,[69, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,6,8)
def clause : Clause := [[(-1,[36]), (-1,[68]), (1,[38]), (-1,[368])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(-1,[45]), (1,[57]), (-1,[47]), (1,[457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,3,8) 6
def clause : Clause := [[(1,[38]), (-1,[36]), (-1,[368]), (-1,[68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (-1,[47, 357]), (1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (-1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (-1,[139, 47]), (-1,[19, 347]), (1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨4,0,3,5,9⟩
def clause : Clause := [[(-1,[34, 459]), (1,[45, 349]), (-1,[49, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 0 7 3 4 5 9
def clause : Clause := [[(-1,[345, 79]), (-1,[459, 37]), (-1,[359, 47]), (1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,5,6) 7
def clause : Clause := [[(1,[56]), (-1,[57]), (-1,[567]), (-1,[67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨3,0,4,7,9⟩
def clause : Clause := [[(-1,[34, 379]), (-1,[37, 349]), (1,[39, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨3,0,5,7,9⟩
def clause : Clause := [[(-1,[35, 379]), (-1,[37, 359]), (1,[39, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,3,5,6,7⟩
def clause : Clause := [[(-1,[345, 467]), (-1,[346, 457]), (1,[347, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,4,6,9⟩
def clause : Clause := [[(1,[45, 569]), (-1,[56, 459]), (-1,[59, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨5,3,4,6,9⟩
def clause : Clause := [[(-1,[345, 569]), (-1,[356, 459]), (1,[359, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨6,0,3,4,7⟩
def clause : Clause := [[(-1,[36, 467]), (-1,[46, 367]), (1,[67, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨6,0,3,7,9⟩
def clause : Clause := [[(-1,[36, 679]), (1,[67, 369]), (-1,[69, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(-1,[56, 679]), (-1,[67, 569]), (1,[69, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨6,3,4,5,7⟩
def clause : Clause := [[(-1,[346, 567]), (1,[356, 467]), (-1,[367, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨6,3,5,7,9⟩
def clause : Clause := [[(-1,[356, 679]), (-1,[367, 569]), (1,[369, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨7,0,4,5,6⟩
def clause : Clause := [[(-1,[47, 567]), (1,[57, 467]), (-1,[67, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (-1,[67, 579]), (1,[79, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 0) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,7,2,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,2,7,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C29.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C29.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 24], ⟨467, false, (232341/1000000)⟩⟩, ⟨.polynomial 1, [12, 48, 43], ⟨357, false, (100899/200000)⟩⟩, ⟨.polynomial 2, [52, 45, 49, 46, 14], ⟨57, true, (16727/125000)⟩⟩, ⟨.polynomial 3, [54, 44, 48, 47, 14], ⟨49, true, (103253/500000)⟩⟩, ⟨.polynomial 4, [55, 44, 53, 0, 13], ⟨14, true, (145541/1000000)⟩⟩, ⟨.polynomial 5, [52, 1, 50, 48, 17], ⟨79, true, (146789/1000000)⟩⟩, ⟨.polynomial 6, [57, 33, 54, 36, 16], ⟨346, true, (80983/500000)⟩⟩, ⟨.polynomial 7, [55, 32, 52, 34, 17], ⟨369, true, (68553/500000)⟩⟩]
def state0 : List Endpoint := [⟨369, true, (68553/500000)⟩, ⟨346, true, (80983/500000)⟩, ⟨79, true, (146789/1000000)⟩, ⟨14, true, (145541/1000000)⟩, ⟨49, true, (103253/500000)⟩, ⟨57, true, (16727/125000)⟩, ⟨357, false, (100899/200000)⟩, ⟨467, false, (232341/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [58, 27, 49, 39, 16], ⟨359, true, (22037/200000)⟩⟩, ⟨.polynomial 9, [56, 41, 6, 45, 7], ⟨27, true, (25087/200000)⟩⟩, ⟨.polynomial 10, [55, 28, 50, 1, 11], ⟨59, true, (10839/100000)⟩⟩, ⟨.polynomial 11, [46, 58, 32, 64, 43, 62, 22], ⟨247, true, (136817/1000000)⟩⟩, ⟨.polynomial 12, [50, 55, 44, 63, 48, 56, 26], ⟨357, true, (198997/1000000)⟩⟩, ⟨.polynomial 13, [37, 9, 28, 64, 5, 56, 20], ⟨379, true, (80057/500000)⟩⟩, ⟨.polynomial 14, [31, 10, 29, 9, 30, 57, 21], ⟨179, true, (97377/1000000)⟩⟩, ⟨.polynomial 15, [64, 48, 42, 67, 63, 49, 19], ⟨16, true, (147053/1000000)⟩⟩]
def state1 : List Endpoint := [⟨16, true, (147053/1000000)⟩, ⟨179, true, (97377/1000000)⟩, ⟨379, true, (80057/500000)⟩, ⟨357, true, (198997/1000000)⟩, ⟨247, true, (136817/1000000)⟩, ⟨59, true, (10839/100000)⟩, ⟨27, true, (25087/200000)⟩, ⟨359, true, (22037/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 4, 40, 68, 63, 49, 20], ⟨67, true, (97907/1000000)⟩⟩, ⟨.polynomial 17, [68, 49, 48, 7, 61, 53, 28], ⟨247, true, (144727/1000000)⟩⟩, ⟨.polynomial 18, [21, 17, 5, 51, 50, 11, 54], ⟨456, false, (25337/50000)⟩⟩, ⟨.polynomial 19, [30, 18, 50, 2, 63, 43, 70], ⟨567, false, (253527/1000000)⟩⟩, ⟨.polynomial 20, [71, 35, 48, 3, 16, 44, 29], ⟨467, true, (25483/200000)⟩⟩, ⟨.polynomial 21, [71, 36, 12, 4, 10, 45, 30], ⟨567, true, (101759/1000000)⟩⟩, ⟨.polynomial 22, [12, 65, 4], ⟨24, true, (181581/500000)⟩⟩, ⟨.polynomial 23, [71, 6, 47], ⟨37, true, (283907/1000000)⟩⟩]
def state2 : List Endpoint := [⟨37, true, (283907/1000000)⟩, ⟨24, true, (181581/500000)⟩, ⟨567, true, (101759/1000000)⟩, ⟨467, true, (25483/200000)⟩, ⟨567, false, (253527/1000000)⟩, ⟨456, false, (25337/50000)⟩, ⟨247, true, (144727/1000000)⟩, ⟨67, true, (97907/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [7, 18, 39], ⟨69, true, (10553/31250)⟩⟩, ⟨.polynomial 25, [62, 58, 18], ⟨234, true, (173983/500000)⟩⟩, ⟨.polynomial 26, [43, 11, 41], ⟨169, true, (283377/1000000)⟩⟩, ⟨.polynomial 27, [7, 8], ⟨457, false, (502379/1000000)⟩⟩, ⟨.polynomial 28, [27, 0], ⟨456, false, (228271/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 7, 3,4, false⟩, [42, 61, 26, 19, 80, 3, 60], ⟨347, true, (243929/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,2, false⟩, [42, 0, 73, 6, 83, 7], ⟨27, true, (8393/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,3, true⟩, [43, 1, 74, 7, 43], ⟨37, false, (247631/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, false, (247631/500000)⟩, ⟨27, true, (8393/62500)⟩, ⟨347, true, (243929/1000000)⟩, ⟨456, false, (228271/500000)⟩, ⟨457, false, (502379/1000000)⟩, ⟨169, true, (283377/1000000)⟩, ⟨234, true, (173983/500000)⟩, ⟨69, true, (10553/31250)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [44, 2, 75, 8, 82, 76], ⟨57, true, (67403/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [45, 3, 76, 9, 78, 29], ⟨79, true, (148007/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [46, 4, 77, 10, 45, 65], ⟨357, false, (437387/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [45, 62, 19, 83, 79, 66, 57], ⟨456, true, (32437/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [4, 60, 19, 84, 87, 6], ⟨346, true, (176123/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [5, 61, 20, 85, 87, 24], ⟨356, true, (83843/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [6, 62, 21, 86, 83, 24], ⟨369, true, (32077/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,4, false⟩, [48, 0, 14, 87, 51, 35], ⟨46, false, (1744/3125)⟩⟩]
def state4 : List Endpoint := [⟨46, false, (1744/3125)⟩, ⟨369, true, (32077/200000)⟩, ⟨356, true, (83843/500000)⟩, ⟨346, true, (176123/1000000)⟩, ⟨456, true, (32437/250000)⟩, ⟨357, false, (437387/1000000)⟩, ⟨79, true, (148007/1000000)⟩, ⟨57, true, (67403/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨46, false, (1744/3125)⟩, ⟨369, true, (32077/200000)⟩, ⟨356, true, (83843/500000)⟩, ⟨346, true, (176123/1000000)⟩, ⟨456, true, (32437/250000)⟩, ⟨357, false, (437387/1000000)⟩, ⟨79, true, (148007/1000000)⟩, ⟨57, true, (67403/500000)⟩, ⟨27, true, (8393/62500)⟩, ⟨456, false, (228271/500000)⟩, ⟨169, true, (283377/1000000)⟩, ⟨69, true, (10553/31250)⟩, ⟨37, true, (283907/1000000)⟩, ⟨567, true, (101759/1000000)⟩, ⟨467, true, (25483/200000)⟩, ⟨247, true, (144727/1000000)⟩, ⟨67, true, (97907/1000000)⟩, ⟨59, true, (10839/100000)⟩, ⟨359, true, (22037/200000)⟩, ⟨467, false, (232341/1000000)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (660761559/3937562500)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15, 16, 18, 19, 22, 23, 29, 31, 39, 40, 41, 42, 44, 45, 46, 49, 51, 52, 55, 57, 58, 59, 60, 62, 63, 64, 66, 67, 68, 69, 71, 72, 73, 76, 77, 79, 80, 83, 84, 85, 86, 88, 90, 91, 93] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [26, 1, 11, 52, 27, 17], ⟨56, false, (14997/25000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 14, 17, 8, 48, 32, 11], ⟨179, true, (135781/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [26, 31, 8, 18, 56, 5, 41], ⟨347, true, (274587/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [27, 32, 9, 19, 56, 5, 21], ⟨357, true, (224461/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,9, false⟩, [28, 33, 10, 20, 54, 5], ⟨379, true, (40157/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [29, 34, 11, 21, 54, 9, 37], ⟨457, true, (23111/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [29, 9, 49, 51, 48, 2, 0], ⟨567, true, (57351/500000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,9, false⟩, [27, 36, 5, 37, 54, 31], ⟨79, false, (168153/500000)⟩⟩]
def state5 : List Endpoint := [⟨79, false, (168153/500000)⟩, ⟨567, true, (57351/500000)⟩, ⟨457, true, (23111/200000)⟩, ⟨379, true, (40157/250000)⟩, ⟨357, true, (224461/1000000)⟩, ⟨347, true, (274587/1000000)⟩, ⟨179, true, (135781/1000000)⟩, ⟨56, false, (14997/25000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 0, [44, 22], ⟨34, true, (145453/200000)⟩⟩, ⟨.polynomial 29, [45, 2], ⟨35, true, (89319/125000)⟩⟩, ⟨.polynomial 30, [18, 58, 25], ⟨24, true, (74403/200000)⟩⟩, ⟨.polynomial 31, [39, 59, 8], ⟨37, false, (116151/250000)⟩⟩, ⟨.polynomial 32, [42, 10, 41], ⟨169, true, (321781/1000000)⟩⟩, ⟨.polynomial 2, [3, 61, 25, 62, 41], ⟨57, true, (68551/500000)⟩⟩, ⟨.polynomial 3, [5, 31, 64, 63, 41], ⟨49, true, (111403/500000)⟩⟩, ⟨.polynomial 5, [27, 0, 65, 63, 43], ⟨79, true, (4799/31250)⟩⟩]
def state6 : List Endpoint := [⟨79, true, (4799/31250)⟩, ⟨49, true, (111403/500000)⟩, ⟨57, true, (68551/500000)⟩, ⟨169, true, (321781/1000000)⟩, ⟨37, false, (116151/250000)⟩, ⟨24, true, (74403/200000)⟩, ⟨35, true, (89319/125000)⟩, ⟨34, true, (145453/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 5, [44, 8, 66, 64, 28], ⟨49, false, (47403/62500)⟩⟩, ⟨.polynomial 33, [8, 53, 69, 14, 5], ⟨346, true, (200541/1000000)⟩⟩, ⟨.polynomial 34, [8, 54, 70, 14, 6], ⟨356, true, (93981/500000)⟩⟩, ⟨.polynomial 35, [71, 14, 69, 55, 7], ⟨369, true, (171071/1000000)⟩⟩, ⟨.polynomial 9, [32, 62, 6, 64, 25], ⟨27, true, (7391/50000)⟩⟩, ⟨.polynomial 36, [71, 53, 38, 60, 4], ⟨359, true, (23791/200000)⟩⟩, ⟨.polynomial 10, [72, 53, 69, 0, 43], ⟨59, true, (27393/250000)⟩⟩, ⟨.polynomial 13, [59, 8, 52, 14, 3, 71, 23], ⟨379, true, (18683/100000)⟩⟩]
def state7 : List Endpoint := [⟨379, true, (18683/100000)⟩, ⟨59, true, (27393/250000)⟩, ⟨359, true, (23791/200000)⟩, ⟨27, true, (7391/50000)⟩, ⟨369, true, (171071/1000000)⟩, ⟨356, true, (93981/500000)⟩, ⟨346, true, (200541/1000000)⟩, ⟨49, false, (47403/62500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 16, [76, 39, 60, 13, 36, 67, 47], ⟨67, true, (5641/50000)⟩⟩, ⟨.polynomial 17, [16, 67, 66, 4, 74, 69, 52], ⟨247, true, (151411/1000000)⟩⟩, ⟨.polynomial 19, [53, 45, 67, 1, 75, 62, 17], ⟨567, false, (119699/500000)⟩⟩, ⟨.polynomial 20, [18, 56, 66, 2, 12, 63, 53], ⟨467, true, (34279/250000)⟩⟩, ⟨.polynomial 22, [7, 76, 2], ⟨24, true, (392231/1000000)⟩⟩, ⟨.polynomial 37, [57, 81, 11], ⟨46, false, (10773/20000)⟩⟩, ⟨.polynomial 23, [82, 5, 66], ⟨37, true, (14941/50000)⟩⟩, ⟨.polynomial 24, [6, 15, 60], ⟨69, true, (89847/250000)⟩⟩]
def state8 : List Endpoint := [⟨69, true, (89847/250000)⟩, ⟨37, true, (14941/50000)⟩, ⟨46, false, (10773/20000)⟩, ⟨24, true, (392231/1000000)⟩, ⟨467, true, (34279/250000)⟩, ⟨567, false, (119699/500000)⟩, ⟨247, true, (151411/1000000)⟩, ⟨67, true, (5641/50000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨69, true, (89847/250000)⟩, ⟨37, true, (14941/50000)⟩, ⟨46, false, (10773/20000)⟩, ⟨24, true, (392231/1000000)⟩, ⟨467, true, (34279/250000)⟩, ⟨567, false, (119699/500000)⟩, ⟨247, true, (151411/1000000)⟩, ⟨67, true, (5641/50000)⟩, ⟨379, true, (18683/100000)⟩, ⟨59, true, (27393/250000)⟩, ⟨359, true, (23791/200000)⟩, ⟨356, true, (93981/500000)⟩, ⟨346, true, (200541/1000000)⟩, ⟨49, true, (111403/500000)⟩, ⟨169, true, (321781/1000000)⟩, ⟨37, false, (116151/250000)⟩, ⟨35, true, (89319/125000)⟩, ⟨34, true, (145453/200000)⟩, ⟨79, false, (168153/500000)⟩, ⟨567, true, (57351/500000)⟩, ⟨347, true, (274587/1000000)⟩, ⟨456, true, (32437/250000)⟩, ⟨456, false, (228271/500000)⟩, ⟨467, false, (232341/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (660761559/3937562500)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 17, 19, 20, 22, 23, 24, 25, 29, 36, 41, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 87] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 27, [5, 22], ⟨457, false, (54043/125000)⟩⟩, ⟨.polynomial 28, [24, 0], ⟨456, false, (402409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,2, false⟩, [33, 22, 52, 3, 57, 5], ⟨27, true, (75617/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [34, 23, 53, 4, 19, 54], ⟨57, true, (14011/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [35, 24, 54, 5, 56, 17], ⟨79, true, (157561/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [36, 25, 55, 6, 36], ⟨347, false, (440371/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [37, 26, 56, 7, 36, 50], ⟨357, false, (419467/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [22, 46, 14, 61, 59, 15], ⟨369, true, (44079/250000)⟩⟩]
def state9 : List Endpoint := [⟨369, true, (44079/250000)⟩, ⟨357, false, (419467/1000000)⟩, ⟨347, false, (440371/1000000)⟩, ⟨79, true, (157561/1000000)⟩, ⟨57, true, (14011/100000)⟩, ⟨27, true, (75617/500000)⟩, ⟨456, false, (402409/1000000)⟩, ⟨457, false, (54043/125000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,7, true⟩, [23, 47, 15, 62, 4, 1], ⟨567, false, (55873/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [38, 1, 9, 63, 39, 18], ⟨56, false, (583113/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [0, 29, 17, 6, 59, 44, 24], ⟨179, true, (147971/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [38, 43, 6, 18, 28, 23, 53], ⟨347, true, (297139/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [39, 44, 7, 19, 28, 23, 22], ⟨357, true, (239523/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [40, 45, 8, 20, 64, 34, 48], ⟨457, true, (58097/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [40, 26, 60, 61, 59, 1, 0], ⟨567, true, (23383/200000)⟩⟩, ⟨.polynomial 0, [54, 19], ⟨34, true, (368483/500000)⟩⟩]
def state10 : List Endpoint := [⟨34, true, (368483/500000)⟩, ⟨567, true, (23383/200000)⟩, ⟨457, true, (58097/500000)⟩, ⟨357, true, (239523/1000000)⟩, ⟨347, true, (297139/1000000)⟩, ⟨179, true, (147971/1000000)⟩, ⟨56, false, (583113/1000000)⟩, ⟨567, false, (55873/250000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 29, [55, 1], ⟨35, true, (143353/200000)⟩⟩, ⟨.polynomial 30, [14, 67, 23], ⟨24, true, (79129/200000)⟩⟩, ⟨.polynomial 31, [49, 68, 6], ⟨37, false, (110513/250000)⟩⟩, ⟨.polynomial 32, [52, 8, 51], ⟨169, true, (333971/1000000)⟩⟩, ⟨.polynomial 3, [4, 29, 72, 71, 50], ⟨49, true, (224999/1000000)⟩⟩, ⟨.polynomial 5, [22, 0, 73, 71, 52], ⟨79, true, (39587/250000)⟩⟩, ⟨.polynomial 5, [53, 40, 74, 72, 23], ⟨49, false, (720597/1000000)⟩⟩, ⟨.polynomial 33, [7, 62, 77, 11, 4], ⟨346, true, (217557/1000000)⟩⟩]
def state11 : List Endpoint := [⟨346, true, (217557/1000000)⟩, ⟨49, false, (720597/1000000)⟩, ⟨79, true, (39587/250000)⟩, ⟨49, true, (224999/1000000)⟩, ⟨169, true, (333971/1000000)⟩, ⟨37, false, (110513/250000)⟩, ⟨24, true, (79129/200000)⟩, ⟨35, true, (143353/200000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 34, [7, 63, 78, 11, 5], ⟨356, true, (100593/500000)⟩⟩, ⟨.polynomial 35, [79, 33, 77, 64, 6], ⟨369, true, (185311/1000000)⟩⟩, ⟨.polynomial 38, [44, 20, 76, 34, 27], ⟨479, false, (437469/1000000)⟩⟩, ⟨.polynomial 36, [79, 62, 36, 69, 4], ⟨359, true, (15699/125000)⟩⟩, ⟨.polynomial 10, [80, 62, 77, 0, 52], ⟨59, true, (55233/500000)⟩⟩, ⟨.polynomial 13, [68, 8, 61, 13, 3, 79, 31], ⟨379, true, (198081/1000000)⟩⟩, ⟨.polynomial 16, [84, 36, 69, 12, 31, 76, 56], ⟨67, true, (119193/1000000)⟩⟩, ⟨.polynomial 20, [15, 63, 73, 0, 10, 70, 60], ⟨467, true, (140233/1000000)⟩⟩]
def state12 : List Endpoint := [⟨467, true, (140233/1000000)⟩, ⟨67, true, (119193/1000000)⟩, ⟨379, true, (198081/1000000)⟩, ⟨59, true, (55233/500000)⟩, ⟨359, true, (15699/125000)⟩, ⟨479, false, (437469/1000000)⟩, ⟨369, true, (185311/1000000)⟩, ⟨356, true, (100593/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨467, true, (140233/1000000)⟩, ⟨67, true, (119193/1000000)⟩, ⟨379, true, (198081/1000000)⟩, ⟨59, true, (55233/500000)⟩, ⟨359, true, (15699/125000)⟩, ⟨479, false, (437469/1000000)⟩, ⟨356, true, (100593/500000)⟩, ⟨346, true, (217557/1000000)⟩, ⟨79, true, (39587/250000)⟩, ⟨49, true, (224999/1000000)⟩, ⟨169, true, (333971/1000000)⟩, ⟨37, false, (110513/250000)⟩, ⟨35, true, (143353/200000)⟩, ⟨34, true, (368483/500000)⟩, ⟨567, true, (23383/200000)⟩, ⟨357, true, (239523/1000000)⟩, ⟨347, true, (297139/1000000)⟩, ⟨567, false, (55873/250000)⟩, ⟨347, false, (440371/1000000)⟩, ⟨456, false, (402409/1000000)⟩, ⟨467, false, (232341/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (660761559/3937562500)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 15, 16, 17, 19, 20, 23, 26, 30, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 37, [28, 51, 7], ⟨46, false, (260817/500000)⟩⟩, ⟨.polynomial 23, [52, 2, 37], ⟨37, true, (305193/1000000)⟩⟩, ⟨.polynomial 39, [0, 28, 4], ⟨79, false, (42007/125000)⟩⟩, ⟨.polynomial 40, [50, 0, 8], ⟨49, false, (27221/40000)⟩⟩, ⟨.polynomial 24, [5, 12, 33], ⟨69, true, (370541/1000000)⟩⟩, ⟨.polynomial 41, [23, 7, 10], ⟨349, false, (679759/1000000)⟩⟩, ⟨.polynomial 27, [23, 25], ⟨457, false, (368411/1000000)⟩⟩, ⟨.polynomial 28, [27, 0], ⟨456, false, (181553/500000)⟩⟩]
def state13 : List Endpoint := [⟨456, false, (181553/500000)⟩, ⟨457, false, (368411/1000000)⟩, ⟨349, false, (679759/1000000)⟩, ⟨69, true, (370541/1000000)⟩, ⟨49, false, (27221/40000)⟩, ⟨79, false, (42007/125000)⟩, ⟨37, true, (305193/1000000)⟩, ⟨46, false, (260817/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [36, 24, 55, 6, 20, 56], ⟨57, true, (70821/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [37, 25, 56, 7, 58, 18], ⟨79, true, (160071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [38, 26, 57, 8, 38], ⟨347, false, (216999/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [39, 27, 58, 9, 38, 52], ⟨357, false, (411809/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,9, true⟩, [40, 28, 59, 10, 38, 51], ⟨379, false, (175417/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,9, true⟩, [40, 28, 4, 11, 9, 7, 45], ⟨479, false, (205531/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [25, 50, 15, 65, 63, 16], ⟨369, true, (93839/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,7, true⟩, [26, 51, 16, 66, 62, 4], ⟨467, false, (115911/500000)⟩⟩]
def state14 : List Endpoint := [⟨467, false, (115911/500000)⟩, ⟨369, true, (93839/500000)⟩, ⟨479, false, (205531/500000)⟩, ⟨379, false, (175417/500000)⟩, ⟨357, false, (411809/1000000)⟩, ⟨347, false, (216999/500000)⟩, ⟨79, true, (160071/1000000)⟩, ⟨57, true, (70821/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,7, true⟩, [27, 52, 17, 67, 7, 4], ⟨567, false, (6523/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,5, false⟩, [43, 2, 12, 68, 44, 20], ⟨56, false, (571149/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [44, 20, 8, 16, 66, 59, 50], ⟨457, true, (14559/125000)⟩⟩, ⟨.barycentric ⟨(0,6,5), 7, 1,9, true⟩, [1, 33, 20, 10, 65, 50, 29], ⟨179, true, (152759/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [44, 49, 10, 21, 33, 27, 59], ⟨347, true, (19353/62500)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [45, 50, 11, 22, 33, 27, 25], ⟨357, true, (49529/200000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [45, 29, 65, 66, 64, 0, 3], ⟨567, true, (59049/500000)⟩⟩, ⟨.polynomial 0, [59, 23], ⟨34, true, (740083/1000000)⟩⟩]
def state15 : List Endpoint := [⟨34, true, (740083/1000000)⟩, ⟨567, true, (59049/500000)⟩, ⟨357, true, (49529/200000)⟩, ⟨347, true, (19353/62500)⟩, ⟨179, true, (152759/1000000)⟩, ⟨457, true, (14559/125000)⟩, ⟨56, false, (571149/1000000)⟩, ⟨567, false, (6523/31250)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [60, 1], ⟨35, true, (179487/250000)⟩⟩, ⟨.polynomial 31, [53, 72, 4], ⟨37, false, (429543/1000000)⟩⟩, ⟨.polynomial 3, [2, 29, 75, 74, 53], ⟨49, true, (7067/31250)⟩⟩, ⟨.polynomial 5, [25, 0, 76, 74, 55], ⟨79, true, (160491/1000000)⟩⟩, ⟨.polynomial 33, [4, 64, 79, 7, 2], ⟨346, true, (56819/250000)⟩⟩, ⟨.polynomial 34, [4, 65, 80, 7, 3], ⟨356, true, (209059/1000000)⟩⟩, ⟨.polynomial 35, [81, 32, 79, 66, 4], ⟨369, true, (193143/1000000)⟩⟩, ⟨.polynomial 42, [29, 60, 3, 67, 18], ⟨67, true, (30861/250000)⟩⟩]
def state16 : List Endpoint := [⟨67, true, (30861/250000)⟩, ⟨369, true, (193143/1000000)⟩, ⟨356, true, (209059/1000000)⟩, ⟨346, true, (56819/250000)⟩, ⟨79, true, (160491/1000000)⟩, ⟨49, true, (7067/31250)⟩, ⟨37, false, (429543/1000000)⟩, ⟨35, true, (179487/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨67, true, (30861/250000)⟩, ⟨369, true, (193143/1000000)⟩, ⟨356, true, (209059/1000000)⟩, ⟨346, true, (56819/250000)⟩, ⟨49, true, (7067/31250)⟩, ⟨37, false, (429543/1000000)⟩, ⟨35, true, (179487/250000)⟩, ⟨34, true, (740083/1000000)⟩, ⟨357, true, (49529/200000)⟩, ⟨347, true, (19353/62500)⟩, ⟨179, true, (152759/1000000)⟩, ⟨567, false, (6523/31250)⟩, ⟨467, false, (115911/500000)⟩, ⟨479, false, (205531/500000)⟩, ⟨357, false, (411809/1000000)⟩, ⟨347, false, (216999/500000)⟩, ⟨456, false, (181553/500000)⟩, ⟨49, false, (27221/40000)⟩, ⟨37, true, (305193/1000000)⟩, ⟨46, false, (260817/500000)⟩, ⟨59, true, (55233/500000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨234, false, (41580/63001)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨368, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (660761559/3937562500)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 15, 16, 18, 20, 21, 24, 28, 30, 31, 35, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [48, 31, 20, 38, 17], ⟨359, true, (133299/1000000)⟩⟩, ⟨.polynomial 10, [49, 31, 46, 0, 22], ⟨59, true, (22301/200000)⟩⟩, ⟨.polynomial 13, [37, 6, 30, 9, 3, 48, 21], ⟨379, true, (206699/1000000)⟩⟩, ⟨.polynomial 43, [50, 0, 34, 21, 1, 12, 17], ⟨49, true, (118497/500000)⟩⟩, ⟨.polynomial 20, [11, 32, 42, 4, 0, 39, 29], ⟨467, true, (143107/1000000)⟩⟩, ⟨.polynomial 44, [38, 33, 35, 0, 36, 34, 16], ⟨149, true, (160221/1000000)⟩⟩, ⟨.polynomial 37, [33, 56, 9], ⟨46, false, (102383/200000)⟩⟩, ⟨.polynomial 23, [57, 7, 42], ⟨37, true, (77361/250000)⟩⟩]
def state17 : List Endpoint := [⟨37, true, (77361/250000)⟩, ⟨46, false, (102383/200000)⟩, ⟨149, true, (160221/1000000)⟩, ⟨467, true, (143107/1000000)⟩, ⟨49, true, (118497/500000)⟩, ⟨379, true, (206699/1000000)⟩, ⟨59, true, (22301/200000)⟩, ⟨359, true, (133299/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 39, [0, 33, 5], ⟨79, false, (323187/1000000)⟩⟩, ⟨.polynomial 45, [55, 9, 4], ⟨46, true, (359551/1000000)⟩⟩, ⟨.polynomial 40, [56, 1, 23], ⟨49, false, (641249/1000000)⟩⟩, ⟨.polynomial 41, [26, 8, 24], ⟨349, false, (638361/1000000)⟩⟩, ⟨.polynomial 46, [48, 9, 22], ⟨139, true, (226229/500000)⟩⟩, ⟨.polynomial 27, [24, 29], ⟨457, false, (323593/1000000)⟩⟩, ⟨.polynomial 28, [26, 0], ⟨456, false, (339079/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,9, true⟩, [42, 18, 5, 65, 40, 53], ⟨369, false, (17821/50000)⟩⟩]
def state18 : List Endpoint := [⟨369, false, (17821/50000)⟩, ⟨456, false, (339079/1000000)⟩, ⟨457, false, (323593/1000000)⟩, ⟨139, true, (226229/500000)⟩, ⟨349, false, (638361/1000000)⟩, ⟨49, false, (641249/1000000)⟩, ⟨46, true, (359551/1000000)⟩, ⟨79, false, (323187/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [43, 25, 62, 8, 22, 63], ⟨57, true, (142631/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [44, 26, 63, 9, 65, 13], ⟨79, true, (165681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [45, 27, 64, 10, 45], ⟨347, false, (429747/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [46, 28, 65, 11, 45, 59], ⟨357, false, (406701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,9, true⟩, [47, 29, 66, 12, 45, 58], ⟨379, false, (43167/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [48, 30, 67, 13, 66, 8, 15], ⟨179, true, (79083/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,9, true⟩, [48, 30, 5, 14, 11, 10, 53], ⟨479, false, (76311/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, false⟩, [28, 58, 23, 73, 48, 14], ⟨69, false, (272929/500000)⟩⟩]
def state19 : List Endpoint := [⟨69, false, (272929/500000)⟩, ⟨479, false, (76311/200000)⟩, ⟨179, true, (79083/500000)⟩, ⟨379, false, (43167/125000)⟩, ⟨357, false, (406701/1000000)⟩, ⟨347, false, (429747/1000000)⟩, ⟨79, true, (165681/1000000)⟩, ⟨57, true, (142631/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,7, true⟩, [29, 59, 24, 74, 7, 4], ⟨567, false, (6241/31250)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [50, 22, 7, 17, 51, 23], ⟨57, false, (74097/250000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [51, 23, 8, 18, 73, 66, 57], ⟨457, true, (29361/250000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [20, 22, 27, 73, 76, 66, 61], ⟨378, true, (36249/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [4, 56, 10, 28, 35, 31, 66], ⟨347, true, (158413/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [5, 57, 11, 29, 35, 31, 28], ⟨357, true, (127951/500000)⟩⟩, ⟨.barycentric ⟨(2,3,4), 6, 5,7, false⟩, [53, 33, 72, 73, 71, 0, 3], ⟨567, true, (119399/1000000)⟩⟩, ⟨.polynomial 0, [66, 26], ⟨34, true, (742957/1000000)⟩⟩]
def state20 : List Endpoint := [⟨34, true, (742957/1000000)⟩, ⟨567, true, (119399/1000000)⟩, ⟨357, true, (127951/500000)⟩, ⟨347, true, (158413/500000)⟩, ⟨378, true, (36249/250000)⟩, ⟨457, true, (29361/250000)⟩, ⟨57, false, (74097/250000)⟩, ⟨567, false, (6241/31250)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨34, true, (742957/1000000)⟩, ⟨567, true, (119399/1000000)⟩, ⟨357, true, (127951/500000)⟩, ⟨347, true, (158413/500000)⟩, ⟨378, true, (36249/250000)⟩, ⟨57, false, (74097/250000)⟩, ⟨567, false, (6241/31250)⟩, ⟨479, false, (76311/200000)⟩, ⟨179, true, (79083/500000)⟩, ⟨379, false, (43167/125000)⟩, ⟨357, false, (406701/1000000)⟩, ⟨347, false, (429747/1000000)⟩, ⟨79, true, (165681/1000000)⟩, ⟨369, false, (17821/50000)⟩, ⟨456, false, (339079/1000000)⟩, ⟨457, false, (323593/1000000)⟩, ⟨49, false, (641249/1000000)⟩, ⟨37, true, (77361/250000)⟩, ⟨46, false, (102383/200000)⟩, ⟨49, true, (118497/500000)⟩, ⟨379, true, (206699/1000000)⟩, ⟨59, true, (22301/200000)⟩, ⟨67, true, (30861/250000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (660761559/3937562500)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 24, 25, 28, 29, 30, 32, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 76, 77, 78, 79, 80, 81, 82] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 29, [35, 1], ⟨35, true, (719249/1000000)⟩⟩, ⟨.polynomial 31, [29, 44, 4], ⟨37, false, (84473/200000)⟩⟩, ⟨.polynomial 47, [24, 14, 31], ⟨69, true, (3057/8000)⟩⟩, ⟨.polynomial 32, [33, 11, 32], ⟨169, true, (172083/500000)⟩⟩, ⟨.polynomial 33, [4, 39, 51, 7, 2], ⟨346, true, (29169/125000)⟩⟩, ⟨.polynomial 34, [4, 40, 52, 7, 3], ⟨356, true, (214717/1000000)⟩⟩, ⟨.polynomial 48, [53, 10, 52, 41, 4], ⟨368, true, (93359/1000000)⟩⟩, ⟨.polynomial 35, [54, 27, 52, 42, 5], ⟨369, true, (198323/1000000)⟩⟩]
def state21 : List Endpoint := [⟨369, true, (198323/1000000)⟩, ⟨368, true, (93359/1000000)⟩, ⟨356, true, (214717/1000000)⟩, ⟨346, true, (29169/125000)⟩, ⟨169, true, (172083/500000)⟩, ⟨69, true, (3057/8000)⟩, ⟨37, false, (84473/200000)⟩, ⟨35, true, (719249/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 49, [55, 4, 5, 45, 21], ⟨16, true, (189509/1000000)⟩⟩, ⟨.polynomial 42, [26, 38, 21, 44, 18], ⟨67, true, (7997/62500)⟩⟩, ⟨.polynomial 36, [55, 42, 31, 48, 26], ⟨359, true, (141847/1000000)⟩⟩, ⟨.polynomial 10, [56, 42, 53, 0, 34], ⟨59, true, (112657/1000000)⟩⟩, ⟨.polynomial 13, [47, 31, 41, 12, 4, 55, 30], ⟨379, true, (214057/1000000)⟩⟩, ⟨.polynomial 43, [57, 0, 45, 30, 1, 16, 23], ⟨49, true, (61711/250000)⟩⟩, ⟨.polynomial 20, [14, 43, 52, 4, 0, 49, 40], ⟨467, true, (14579/100000)⟩⟩, ⟨.polynomial 44, [49, 44, 46, 0, 47, 45, 21], ⟨149, true, (16871/100000)⟩⟩]
def state22 : List Endpoint := [⟨149, true, (16871/100000)⟩, ⟨467, true, (14579/100000)⟩, ⟨49, true, (61711/250000)⟩, ⟨379, true, (214057/1000000)⟩, ⟨59, true, (112657/1000000)⟩, ⟨359, true, (141847/1000000)⟩, ⟨67, true, (7997/62500)⟩, ⟨16, true, (189509/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 37, [44, 63, 11], ⟨46, false, (505839/1000000)⟩⟩, ⟨.polynomial 50, [64, 8, 54], ⟨13, true, (375509/1000000)⟩⟩, ⟨.polynomial 23, [65, 8, 53], ⟨37, true, (9811/31250)⟩⟩, ⟨.polynomial 51, [66, 60, 12], ⟨38, true, (279359/1000000)⟩⟩, ⟨.polynomial 39, [1, 46, 7], ⟨79, false, (311321/1000000)⟩⟩, ⟨.polynomial 52, [64, 26, 36], ⟨45, false, (526981/1000000)⟩⟩, ⟨.polynomial 40, [65, 1, 29], ⟨49, false, (149969/250000)⟩⟩, ⟨.polynomial 41, [34, 10, 30], ⟨349, false, (119449/200000)⟩⟩]
def state23 : List Endpoint := [⟨349, false, (119449/200000)⟩, ⟨49, false, (149969/250000)⟩, ⟨45, false, (526981/1000000)⟩, ⟨79, false, (311321/1000000)⟩, ⟨38, true, (279359/1000000)⟩, ⟨37, true, (9811/31250)⟩, ⟨13, true, (375509/1000000)⟩, ⟨46, false, (505839/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 46, [60, 11, 32], ⟨139, true, (465223/1000000)⟩⟩, ⟨.polynomial 27, [31, 39], ⟨457, false, (298727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [54, 29, 69, 7, 25, 70], ⟨57, true, (71843/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [55, 30, 70, 8, 72, 13], ⟨79, true, (170681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [56, 31, 71, 9, 56], ⟨347, false, (425239/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [57, 32, 72, 10, 56, 69], ⟨357, false, (100321/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,9, true⟩, [58, 33, 73, 11, 56, 68], ⟨379, false, (169753/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [59, 34, 74, 12, 73, 6, 15], ⟨179, true, (163159/1000000)⟩⟩]
def state24 : List Endpoint := [⟨179, true, (163159/1000000)⟩, ⟨379, false, (169753/500000)⟩, ⟨357, false, (100321/250000)⟩, ⟨347, false, (425239/1000000)⟩, ⟨79, true, (170681/1000000)⟩, ⟨57, true, (71843/500000)⟩, ⟨457, false, (298727/1000000)⟩, ⟨139, true, (465223/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,9, true⟩, [59, 34, 5, 13, 9, 8, 64], ⟨479, false, (351263/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, false⟩, [31, 68, 23, 80, 59, 12], ⟨69, false, (269129/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [32, 69, 24, 81, 14, 38], ⟨368, true, (46719/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,7, true⟩, [33, 70, 25, 82, 8, 5], ⟨567, false, (19293/100000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [62, 23, 8, 17, 63, 24], ⟨57, false, (141483/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [63, 24, 9, 18, 81, 77, 69], ⟨457, true, (59141/500000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [21, 23, 28, 81, 18, 77, 3], ⟨378, true, (146791/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [5, 68, 11, 29, 39, 34, 77], ⟨347, true, (322249/1000000)⟩⟩]
def state25 : List Endpoint := [⟨347, true, (322249/1000000)⟩, ⟨378, true, (146791/1000000)⟩, ⟨457, true, (59141/500000)⟩, ⟨57, false, (141483/500000)⟩, ⟨567, false, (19293/100000)⟩, ⟨368, true, (46719/500000)⟩, ⟨69, false, (269129/500000)⟩, ⟨479, false, (351263/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨347, true, (322249/1000000)⟩, ⟨378, true, (146791/1000000)⟩, ⟨457, true, (59141/500000)⟩, ⟨57, false, (141483/500000)⟩, ⟨567, false, (19293/100000)⟩, ⟨368, true, (46719/500000)⟩, ⟨69, false, (269129/500000)⟩, ⟨479, false, (351263/1000000)⟩, ⟨179, true, (163159/1000000)⟩, ⟨379, false, (169753/500000)⟩, ⟨357, false, (100321/250000)⟩, ⟨347, false, (425239/1000000)⟩, ⟨79, true, (170681/1000000)⟩, ⟨57, true, (71843/500000)⟩, ⟨457, false, (298727/1000000)⟩, ⟨45, false, (526981/1000000)⟩, ⟨37, true, (9811/31250)⟩, ⟨13, true, (375509/1000000)⟩, ⟨46, false, (505839/1000000)⟩, ⟨467, true, (14579/100000)⟩, ⟨49, true, (61711/250000)⟩, ⟨379, true, (214057/1000000)⟩, ⟨59, true, (112657/1000000)⟩, ⟨359, true, (141847/1000000)⟩, ⟨67, true, (7997/62500)⟩, ⟨356, true, (214717/1000000)⟩, ⟨35, true, (719249/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (660761559/3937562500)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 21, 22, 23, 25, 26, 27, 28, 29, 30, 34, 39, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 87] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [6, 33, 12, 24, 26, 25, 23], ⟨357, true, (264717/1000000)⟩⟩, ⟨.polynomial 0, [40, 20], ⟨34, true, (18641/25000)⟩⟩, ⟨.polynomial 31, [34, 49, 2], ⟨37, false, (208471/500000)⟩⟩, ⟨.polynomial 1, [19, 16, 2], ⟨35, true, (144471/200000)⟩⟩, ⟨.polynomial 53, [53, 49, 9], ⟨38, true, (139719/500000)⟩⟩, ⟨.polynomial 54, [21, 17, 26], ⟨39, true, (69869/100000)⟩⟩, ⟨.polynomial 55, [46, 27, 14], ⟨139, true, (58777/125000)⟩⟩, ⟨.polynomial 5, [23, 27, 1, 54, 39], ⟨79, true, (34241/200000)⟩⟩]
def state26 : List Endpoint := [⟨79, true, (34241/200000)⟩, ⟨139, true, (58777/125000)⟩, ⟨39, true, (69869/100000)⟩, ⟨38, true, (139719/500000)⟩, ⟨35, true, (144471/200000)⟩, ⟨37, false, (208471/500000)⟩, ⟨34, true, (18641/25000)⟩, ⟨357, true, (264717/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 33, [6, 47, 57, 8, 5], ⟨346, true, (47639/200000)⟩⟩, ⟨.polynomial 48, [58, 10, 4, 48, 6], ⟨368, true, (95071/1000000)⟩⟩, ⟨.polynomial 35, [59, 31, 4, 49, 7], ⟨369, true, (20359/100000)⟩⟩, ⟨.polynomial 8, [7, 47, 33, 55, 26], ⟨359, true, (153881/1000000)⟩⟩, ⟨.polynomial 56, [28, 14, 59, 11, 23], ⟨57, true, (7261/50000)⟩⟩, ⟨.polynomial 42, [29, 46, 5, 52, 22], ⟨67, true, (132897/1000000)⟩⟩, ⟨.polynomial 10, [8, 49, 60, 2, 41], ⟨59, true, (114911/1000000)⟩⟩, ⟨.polynomial 13, [54, 35, 48, 13, 4, 62, 33], ⟨379, true, (219901/1000000)⟩⟩]
def state27 : List Endpoint := [⟨379, true, (219901/1000000)⟩, ⟨59, true, (114911/1000000)⟩, ⟨67, true, (132897/1000000)⟩, ⟨57, true, (7261/50000)⟩, ⟨359, true, (153881/1000000)⟩, ⟨369, true, (20359/100000)⟩, ⟨368, true, (95071/1000000)⟩, ⟨346, true, (47639/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 43, [64, 0, 52, 32, 1, 16, 26], ⟨49, true, (256997/1000000)⟩⟩, ⟨.polynomial 57, [5, 64, 2, 17, 11, 19, 48], ⟨479, true, (76431/500000)⟩⟩, ⟨.polynomial 58, [35, 0, 11, 65, 64, 18, 48], ⟨147, true, (39049/250000)⟩⟩, ⟨.polynomial 20, [17, 52, 61, 5, 2, 58, 49], ⟨467, true, (2322/15625)⟩⟩, ⟨.polynomial 44, [58, 53, 55, 0, 56, 54, 24], ⟨149, true, (175999/1000000)⟩⟩, ⟨.polynomial 37, [53, 70, 12], ⟨46, false, (125249/250000)⟩⟩, ⟨.polynomial 59, [38, 9, 21], ⟨35, true, (723889/1000000)⟩⟩, ⟨.polynomial 23, [72, 9, 62], ⟨37, true, (318897/1000000)⟩⟩]
def state28 : List Endpoint := [⟨37, true, (318897/1000000)⟩, ⟨35, true, (723889/1000000)⟩, ⟨46, false, (125249/250000)⟩, ⟨149, true, (175999/1000000)⟩, ⟨467, true, (2322/15625)⟩, ⟨147, true, (39049/250000)⟩, ⟨479, true, (76431/500000)⟩, ⟨49, true, (256997/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 51, [73, 69, 14], ⟨38, true, (281071/1000000)⟩⟩, ⟨.polynomial 39, [1, 55, 9], ⟨79, false, (75133/250000)⟩⟩, ⟨.polynomial 39, [2, 18, 10], ⟨39, true, (710003/1000000)⟩⟩, ⟨.polynomial 52, [74, 30, 41], ⟨45, false, (488693/1000000)⟩⟩, ⟨.polynomial 45, [75, 14, 8], ⟨46, true, (74901/200000)⟩⟩, ⟨.polynomial 40, [76, 3, 36], ⟨49, false, (111759/200000)⟩⟩, ⟨.polynomial 41, [41, 14, 37], ⟨349, false, (556601/1000000)⟩⟩, ⟨.polynomial 46, [71, 15, 39], ⟨139, true, (23803/50000)⟩⟩]
def state29 : List Endpoint := [⟨139, true, (23803/50000)⟩, ⟨349, false, (556601/1000000)⟩, ⟨49, false, (111759/200000)⟩, ⟨46, true, (74901/200000)⟩, ⟨45, false, (488693/1000000)⟩, ⟨39, true, (710003/1000000)⟩, ⟨79, false, (75133/250000)⟩, ⟨38, true, (281071/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨139, true, (23803/50000)⟩, ⟨349, false, (556601/1000000)⟩, ⟨49, false, (111759/200000)⟩, ⟨46, true, (74901/200000)⟩, ⟨45, false, (488693/1000000)⟩, ⟨39, true, (710003/1000000)⟩, ⟨79, false, (75133/250000)⟩, ⟨38, true, (281071/1000000)⟩, ⟨37, true, (318897/1000000)⟩, ⟨35, true, (723889/1000000)⟩, ⟨46, false, (125249/250000)⟩, ⟨149, true, (175999/1000000)⟩, ⟨467, true, (2322/15625)⟩, ⟨147, true, (39049/250000)⟩, ⟨49, true, (256997/1000000)⟩, ⟨379, true, (219901/1000000)⟩, ⟨59, true, (114911/1000000)⟩, ⟨67, true, (132897/1000000)⟩, ⟨57, true, (7261/50000)⟩, ⟨359, true, (153881/1000000)⟩, ⟨346, true, (47639/200000)⟩, ⟨37, false, (208471/500000)⟩, ⟨34, true, (18641/25000)⟩, ⟨357, true, (264717/1000000)⟩, ⟨347, true, (322249/1000000)⟩, ⟨378, true, (146791/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (660761559/3937562500)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 23, 29, 30, 31, 32, 33, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,4), 6, 3,9, true⟩, [31, 20, 3, 47, 29, 40], ⟨369, false, (170669/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [32, 25, 46, 9, 6, 15], ⟨79, true, (88913/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [33, 26, 47, 10, 33], ⟨347, false, (210147/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [34, 27, 48, 11, 33, 45], ⟨357, false, (395341/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,9, true⟩, [35, 28, 49, 12, 33, 44], ⟨379, false, (333111/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [36, 29, 50, 13, 49, 5, 16], ⟨179, true, (167613/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,9, true⟩, [36, 29, 24, 14, 8, 7, 41], ⟨479, false, (40161/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, false⟩, [28, 44, 24, 54, 36, 13], ⟨69, false, (106387/200000)⟩⟩]
def state30 : List Endpoint := [⟨69, false, (106387/200000)⟩, ⟨479, false, (40161/125000)⟩, ⟨179, true, (167613/1000000)⟩, ⟨379, false, (333111/1000000)⟩, ⟨357, false, (395341/1000000)⟩, ⟨347, false, (210147/500000)⟩, ⟨79, true, (88913/500000)⟩, ⟨369, false, (170669/500000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [29, 45, 25, 55, 17, 31], ⟨356, true, (220511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [30, 46, 26, 56, 16, 34], ⟨368, true, (19087/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,7, true⟩, [31, 47, 27, 57, 28, 6], ⟨567, false, (93293/500000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [40, 26, 9, 19, 41, 27], ⟨57, false, (13509/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [41, 27, 10, 20, 58, 54, 47], ⟨457, true, (119063/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [23, 25, 30, 58, 20, 54, 3], ⟨378, true, (74619/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [6, 46, 12, 31, 36, 34, 54], ⟨347, true, (326287/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [7, 47, 13, 32, 24, 6, 34], ⟨357, true, (275811/1000000)⟩⟩]
def state31 : List Endpoint := [⟨357, true, (275811/1000000)⟩, ⟨347, true, (326287/1000000)⟩, ⟨378, true, (74619/500000)⟩, ⟨457, true, (119063/1000000)⟩, ⟨57, false, (13509/50000)⟩, ⟨567, false, (93293/500000)⟩, ⟨368, true, (19087/200000)⟩, ⟨356, true, (220511/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 0, [53, 28], ⟨34, true, (374229/500000)⟩⟩, ⟨.polynomial 31, [48, 62, 2], ⟨37, false, (51613/125000)⟩⟩, ⟨.polynomial 1, [26, 36, 2], ⟨35, true, (92491/125000)⟩⟩, ⟨.polynomial 53, [66, 62, 9], ⟨38, true, (56287/200000)⟩⟩, ⟨.polynomial 54, [28, 18, 35], ⟨39, true, (44789/62500)⟩⟩, ⟨.polynomial 47, [38, 19, 53], ⟨69, true, (403723/1000000)⟩⟩, ⟨.polynomial 60, [7, 60, 35], ⟨134, true, (575483/1000000)⟩⟩, ⟨.polynomial 32, [56, 17, 55], ⟨169, true, (353613/1000000)⟩⟩]
def state32 : List Endpoint := [⟨169, true, (353613/1000000)⟩, ⟨134, true, (575483/1000000)⟩, ⟨69, true, (403723/1000000)⟩, ⟨39, true, (44789/62500)⟩, ⟨38, true, (56287/200000)⟩, ⟨35, true, (92491/125000)⟩, ⟨37, false, (51613/125000)⟩, ⟨34, true, (374229/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 5, [32, 38, 3, 69, 55], ⟨79, true, (89283/500000)⟩⟩, ⟨.polynomial 33, [8, 62, 72, 10, 7], ⟨346, true, (242069/1000000)⟩⟩, ⟨.polynomial 48, [73, 12, 6, 63, 8], ⟨368, true, (48501/500000)⟩⟩, ⟨.polynomial 35, [74, 42, 6, 64, 9], ⟨369, true, (210937/1000000)⟩⟩, ⟨.polynomial 61, [11, 63, 42, 70, 29], ⟨45, true, (91041/500000)⟩⟩, ⟨.polynomial 62, [71, 40, 6, 64, 30], ⟨145, true, (135207/1000000)⟩⟩, ⟨.polynomial 8, [11, 65, 46, 72, 34], ⟨359, true, (42463/250000)⟩⟩, ⟨.polynomial 49, [78, 7, 9, 70, 30], ⟨16, true, (206341/1000000)⟩⟩]
def state33 : List Endpoint := [⟨16, true, (206341/1000000)⟩, ⟨359, true, (42463/250000)⟩, ⟨145, true, (135207/1000000)⟩, ⟨45, true, (91041/500000)⟩, ⟨369, true, (210937/1000000)⟩, ⟨368, true, (48501/500000)⟩, ⟨346, true, (242069/1000000)⟩, ⟨79, true, (89283/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨16, true, (206341/1000000)⟩, ⟨359, true, (42463/250000)⟩, ⟨145, true, (135207/1000000)⟩, ⟨45, true, (91041/500000)⟩, ⟨369, true, (210937/1000000)⟩, ⟨368, true, (48501/500000)⟩, ⟨346, true, (242069/1000000)⟩, ⟨79, true, (89283/500000)⟩, ⟨39, true, (44789/62500)⟩, ⟨37, false, (51613/125000)⟩, ⟨34, true, (374229/500000)⟩, ⟨357, true, (275811/1000000)⟩, ⟨347, true, (326287/1000000)⟩, ⟨378, true, (74619/500000)⟩, ⟨457, true, (119063/1000000)⟩, ⟨57, false, (13509/50000)⟩, ⟨567, false, (93293/500000)⟩, ⟨479, false, (40161/125000)⟩, ⟨179, true, (167613/1000000)⟩, ⟨379, false, (333111/1000000)⟩, ⟨357, false, (395341/1000000)⟩, ⟨347, false, (210147/500000)⟩, ⟨37, true, (318897/1000000)⟩, ⟨46, false, (125249/250000)⟩, ⟨49, true, (256997/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 11, 14, 15, 16, 17, 18, 19, 20, 21, 25, 26, 27, 28, 29, 40, 42, 46, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 79] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 56, [22, 14, 43, 11, 21], ⟨57, true, (18921/125000)⟩⟩, ⟨.polynomial 42, [23, 32, 8, 37, 20], ⟨67, true, (34721/250000)⟩⟩, ⟨.polynomial 10, [10, 35, 44, 3, 27], ⟨59, true, (119481/1000000)⟩⟩, ⟨.polynomial 13, [39, 27, 34, 13, 7, 46, 26], ⟨379, true, (225799/1000000)⟩⟩, ⟨.polynomial 63, [44, 11, 38, 26, 5, 47, 19], ⟨349, true, (249861/1000000)⟩⟩, ⟨.polynomial 43, [8, 1, 39, 27, 2, 17, 25], ⟨49, true, (34703/125000)⟩⟩, ⟨.polynomial 20, [16, 37, 1, 4, 0, 42, 34], ⟨467, true, (155037/1000000)⟩⟩, ⟨.polynomial 44, [9, 38, 40, 0, 41, 39, 23], ⟨149, true, (9551/50000)⟩⟩]
def state34 : List Endpoint := [⟨149, true, (9551/50000)⟩, ⟨467, true, (155037/1000000)⟩, ⟨49, true, (34703/125000)⟩, ⟨349, true, (249861/1000000)⟩, ⟨379, true, (225799/1000000)⟩, ⟨59, true, (119481/1000000)⟩, ⟨67, true, (34721/250000)⟩, ⟨57, true, (18921/125000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 59, [30, 7, 19], ⟨35, true, (186519/250000)⟩⟩, ⟨.polynomial 50, [53, 9, 47], ⟨13, true, (392341/1000000)⟩⟩, ⟨.polynomial 23, [54, 8, 46], ⟨37, true, (81221/250000)⟩⟩, ⟨.polynomial 51, [55, 52, 16], ⟨38, true, (141501/500000)⟩⟩, ⟨.polynomial 39, [1, 40, 8], ⟨79, false, (288647/1000000)⟩⟩, ⟨.polynomial 39, [2, 20, 9], ⟨39, true, (729249/1000000)⟩⟩, ⟨.polynomial 45, [57, 12, 7], ⟨46, true, (386921/1000000)⟩⟩, ⟨.polynomial 24, [13, 22, 46], ⟨69, true, (8209/20000)⟩⟩]
def state35 : List Endpoint := [⟨69, true, (8209/20000)⟩, ⟨46, true, (386921/1000000)⟩, ⟨39, true, (729249/1000000)⟩, ⟨79, false, (288647/1000000)⟩, ⟨38, true, (141501/500000)⟩, ⟨37, true, (81221/250000)⟩, ⟨13, true, (392341/1000000)⟩, ⟨35, true, (186519/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 41, [37, 12, 33], ⟨349, false, (515783/1000000)⟩⟩, ⟨.polynomial 46, [54, 13, 35], ⟨139, true, (121603/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,9, true⟩, [48, 24, 3, 62, 46, 13], ⟨369, false, (327369/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [49, 31, 62, 8, 10, 22], ⟨57, true, (7723/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [50, 32, 63, 9, 6, 14], ⟨79, true, (189879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [51, 33, 64, 10, 51], ⟨347, false, (414307/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,5, true⟩, [52, 34, 65, 11, 51, 62], ⟨357, false, (388147/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [53, 35, 66, 12, 65, 5, 15], ⟨179, true, (175231/1000000)⟩⟩]
def state36 : List Endpoint := [⟨179, true, (175231/1000000)⟩, ⟨357, false, (388147/1000000)⟩, ⟨347, false, (414307/1000000)⟩, ⟨79, true, (189879/1000000)⟩, ⟨57, true, (7723/50000)⟩, ⟨369, false, (327369/1000000)⟩, ⟨139, true, (121603/250000)⟩, ⟨349, false, (515783/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [53, 35, 4, 13, 52, 25], ⟨379, false, (317353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, false⟩, [34, 61, 23, 69, 53, 12], ⟨69, false, (131563/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [35, 62, 24, 70, 17, 37], ⟨356, true, (230163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [36, 63, 25, 71, 15, 40], ⟨368, true, (19471/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [37, 64, 26, 72, 14, 24], ⟨369, true, (215109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 0,4, false⟩, [57, 0, 13, 73, 59, 23], ⟨46, false, (495941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 0,5, false⟩, [58, 26, 9, 19, 59, 27], ⟨57, false, (12759/50000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 7, 4,5, false⟩, [59, 27, 10, 20, 34, 71, 65], ⟨457, true, (61933/500000)⟩⟩]
def state37 : List Endpoint := [⟨457, true, (61933/500000)⟩, ⟨57, false, (12759/50000)⟩, ⟨46, false, (495941/1000000)⟩, ⟨369, true, (215109/1000000)⟩, ⟨368, true, (19471/200000)⟩, ⟨356, true, (230163/1000000)⟩, ⟨69, false, (131563/250000)⟩, ⟨379, false, (317353/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,6,4), 7, 3,8, false⟩, [2, 25, 30, 75, 20, 71, 4], ⟨378, true, (153213/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [7, 64, 12, 31, 43, 39, 28], ⟨347, true, (66723/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [8, 65, 13, 32, 25, 7, 35], ⟨357, true, (73361/250000)⟩⟩, ⟨.polynomial 0, [71, 28], ⟨34, true, (754887/1000000)⟩⟩, ⟨.polynomial 31, [66, 79, 2], ⟨37, false, (50697/125000)⟩⟩, ⟨.polynomial 1, [26, 17, 2], ⟨35, true, (193197/250000)⟩⟩, ⟨.polynomial 53, [82, 79, 10], ⟨38, true, (56671/200000)⟩⟩, ⟨.polynomial 54, [28, 18, 35], ⟨39, true, (370281/500000)⟩⟩]
def state38 : List Endpoint := [⟨39, true, (370281/500000)⟩, ⟨38, true, (56671/200000)⟩, ⟨35, true, (193197/250000)⟩, ⟨37, false, (50697/125000)⟩, ⟨34, true, (754887/1000000)⟩, ⟨357, true, (73361/250000)⟩, ⟨347, true, (66723/200000)⟩, ⟨378, true, (153213/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨39, true, (370281/500000)⟩, ⟨38, true, (56671/200000)⟩, ⟨35, true, (193197/250000)⟩, ⟨37, false, (50697/125000)⟩, ⟨34, true, (754887/1000000)⟩, ⟨357, true, (73361/250000)⟩, ⟨347, true, (66723/200000)⟩, ⟨378, true, (153213/1000000)⟩, ⟨457, true, (61933/500000)⟩, ⟨57, false, (12759/50000)⟩, ⟨46, false, (495941/1000000)⟩, ⟨379, false, (317353/1000000)⟩, ⟨179, true, (175231/1000000)⟩, ⟨357, false, (388147/1000000)⟩, ⟨347, false, (414307/1000000)⟩, ⟨79, true, (189879/1000000)⟩, ⟨369, false, (327369/1000000)⟩, ⟨349, false, (515783/1000000)⟩, ⟨37, true, (81221/250000)⟩, ⟨13, true, (392341/1000000)⟩, ⟨49, true, (34703/125000)⟩, ⟨379, true, (225799/1000000)⟩, ⟨59, true, (119481/1000000)⟩, ⟨67, true, (34721/250000)⟩, ⟨139, false, (69/100)⟩, ⟨135, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 15, 16, 17, 18, 19, 21, 23, 29, 30, 34, 36, 37, 38, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 47, [23, 15, 30], ⟨69, true, (421763/1000000)⟩⟩, ⟨.polynomial 32, [32, 13, 31], ⟨169, true, (361231/1000000)⟩⟩, ⟨.polynomial 2, [31, 11, 4, 43, 20], ⟨45, false, (432429/1000000)⟩⟩, ⟨.polynomial 4, [7, 43, 22, 23, 30], ⟨14, true, (213417/1000000)⟩⟩, ⟨.polynomial 5, [22, 24, 4, 45, 33], ⟨79, true, (191143/1000000)⟩⟩, ⟨.polynomial 33, [9, 40, 47, 11, 8], ⟨346, true, (249597/1000000)⟩⟩, ⟨.polynomial 48, [48, 13, 7, 41, 9], ⟨368, true, (50053/500000)⟩⟩, ⟨.polynomial 35, [49, 28, 7, 42, 10], ⟨369, true, (221589/1000000)⟩⟩]
def state39 : List Endpoint := [⟨369, true, (221589/1000000)⟩, ⟨368, true, (50053/500000)⟩, ⟨346, true, (249597/1000000)⟩, ⟨79, true, (191143/1000000)⟩, ⟨14, true, (213417/1000000)⟩, ⟨45, false, (432429/1000000)⟩, ⟨169, true, (361231/1000000)⟩, ⟨69, true, (421763/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 61, [12, 41, 28, 46, 25], ⟨45, true, (20259/100000)⟩⟩, ⟨.polynomial 8, [11, 42, 31, 47, 6], ⟨359, true, (200323/1000000)⟩⟩, ⟨.polynomial 49, [52, 8, 9, 46, 26], ⟨16, true, (44487/200000)⟩⟩, ⟨.polynomial 56, [29, 19, 52, 16, 25], ⟨57, true, (163/1000)⟩⟩, ⟨.polynomial 42, [30, 42, 7, 47, 23], ⟨67, true, (151221/1000000)⟩⟩, ⟨.polynomial 10, [13, 45, 53, 3, 37], ⟨59, true, (63407/500000)⟩⟩, ⟨.polynomial 13, [49, 34, 44, 18, 6, 55, 24], ⟨379, true, (235171/1000000)⟩⟩, ⟨.polynomial 63, [53, 10, 48, 33, 5, 56, 24], ⟨349, true, (283923/1000000)⟩⟩]
def state40 : List Endpoint := [⟨349, true, (283923/1000000)⟩, ⟨379, true, (235171/1000000)⟩, ⟨59, true, (63407/500000)⟩, ⟨67, true, (151221/1000000)⟩, ⟨57, true, (163/1000)⟩, ⟨16, true, (44487/200000)⟩, ⟨359, true, (200323/1000000)⟩, ⟨45, true, (20259/100000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 43, [7, 1, 49, 34, 2, 22, 29], ⟨49, true, (61917/200000)⟩⟩, ⟨.polynomial 20, [21, 47, 1, 4, 0, 52, 44], ⟨467, true, (1691/10000)⟩⟩, ⟨.polynomial 21, [20, 48, 8, 5, 4, 53, 45], ⟨567, true, (13577/100000)⟩⟩, ⟨.polynomial 59, [37, 7, 24], ⟨35, true, (48833/62500)⟩⟩, ⟨.polynomial 50, [62, 9, 56], ⟨13, true, (81687/200000)⟩⟩, ⟨.polynomial 23, [63, 8, 56], ⟨37, true, (337221/1000000)⟩⟩, ⟨.polynomial 51, [64, 61, 15], ⟨38, true, (143053/500000)⟩⟩, ⟨.polynomial 39, [1, 50, 8], ⟨79, false, (133469/500000)⟩⟩]
def state41 : List Endpoint := [⟨79, false, (133469/500000)⟩, ⟨38, true, (143053/500000)⟩, ⟨37, true, (337221/1000000)⟩, ⟨13, true, (81687/200000)⟩, ⟨35, true, (48833/62500)⟩, ⟨567, true, (13577/100000)⟩, ⟨467, true, (1691/10000)⟩, ⟨49, true, (61917/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 39, [2, 19, 9], ⟨39, true, (152707/200000)⟩⟩, ⟨.polynomial 45, [66, 12, 7], ⟨46, true, (413321/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,1, true⟩, [55, 20, 0, 68, 5, 22], ⟨16, true, (113353/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 3,9, true⟩, [56, 21, 1, 69, 54, 11], ⟨369, false, (37117/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,5, true⟩, [57, 34, 69, 6, 8, 19], ⟨57, true, (169409/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [58, 35, 70, 7, 4, 12], ⟨79, true, (210777/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [59, 36, 71, 8, 59], ⟨347, false, (40197/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [60, 37, 72, 9, 17, 21, 64], ⟨579, true, (118549/1000000)⟩⟩]
def state42 : List Endpoint := [⟨579, true, (118549/1000000)⟩, ⟨347, false, (40197/100000)⟩, ⟨79, true, (210777/1000000)⟩, ⟨57, true, (169409/1000000)⟩, ⟨369, false, (37117/125000)⟩, ⟨16, true, (113353/500000)⟩, ⟨46, true, (413321/1000000)⟩, ⟨39, true, (152707/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨579, true, (118549/1000000)⟩, ⟨347, false, (40197/100000)⟩, ⟨79, true, (210777/1000000)⟩, ⟨57, true, (169409/1000000)⟩, ⟨369, false, (37117/125000)⟩, ⟨16, true, (113353/500000)⟩, ⟨46, true, (413321/1000000)⟩, ⟨79, false, (133469/500000)⟩, ⟨38, true, (143053/500000)⟩, ⟨37, true, (337221/1000000)⟩, ⟨35, true, (48833/62500)⟩, ⟨567, true, (13577/100000)⟩, ⟨467, true, (1691/10000)⟩, ⟨49, true, (61917/200000)⟩, ⟨349, true, (283923/1000000)⟩, ⟨379, true, (235171/1000000)⟩, ⟨59, true, (63407/500000)⟩, ⟨67, true, (151221/1000000)⟩, ⟨359, true, (200323/1000000)⟩, ⟨45, true, (20259/100000)⟩, ⟨346, true, (249597/1000000)⟩, ⟨37, false, (50697/125000)⟩, ⟨34, true, (754887/1000000)⟩, ⟨357, true, (73361/250000)⟩, ⟨378, true, (153213/1000000)⟩, ⟨457, true, (61933/500000)⟩, ⟨135, false, (220/251)⟩, ⟨58, false, (220/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 26, 35, 36, 37, 39, 40, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 3,5, true⟩, [29, 23, 3, 9, 29], ⟨357, false, (73973/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 3,9, true⟩, [30, 24, 4, 10, 29, 19], ⟨379, false, (27711/100000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,9, false⟩, [23, 37, 19, 44, 30, 9], ⟨69, false, (515617/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [24, 38, 20, 45, 13, 26], ⟨356, true, (15403/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,8, false⟩, [25, 39, 21, 46, 12, 28], ⟨368, true, (100737/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,5, false⟩, [26, 40, 22, 47, 24, 43, 30], ⟨456, true, (70861/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,7, true⟩, [27, 41, 23, 48, 47, 7], ⟨467, false, (196299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,7, true⟩, [28, 42, 24, 49, 10, 6], ⟨567, false, (161397/1000000)⟩⟩]
def state43 : List Endpoint := [⟨567, false, (161397/1000000)⟩, ⟨467, false, (196299/1000000)⟩, ⟨456, true, (70861/500000)⟩, ⟨368, true, (100737/1000000)⟩, ⟨356, true, (15403/62500)⟩, ⟨69, false, (515617/1000000)⟩, ⟨379, false, (27711/100000)⟩, ⟨357, false, (73973/200000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [5, 39, 10, 25, 30, 28, 22], ⟨347, true, (350801/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [6, 40, 11, 26, 19, 5, 27], ⟨357, true, (80993/250000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 4,5, false⟩, [7, 41, 12, 27, 29, 4, 43], ⟨457, true, (132683/1000000)⟩⟩, ⟨.polynomial 31, [20, 52, 2], ⟨34, true, (390511/500000)⟩⟩, ⟨.polynomial 1, [21, 15, 2], ⟨35, true, (415301/500000)⟩⟩, ⟨.polynomial 1, [42, 16, 3], ⟨37, false, (191557/500000)⟩⟩, ⟨.polynomial 1, [43, 23, 4], ⟨57, false, (107651/500000)⟩⟩, ⟨.polynomial 64, [57, 20, 51], ⟨13, true, (206353/500000)⟩⟩]
def state44 : List Endpoint := [⟨13, true, (206353/500000)⟩, ⟨57, false, (107651/500000)⟩, ⟨37, false, (191557/500000)⟩, ⟨35, true, (415301/500000)⟩, ⟨34, true, (390511/500000)⟩, ⟨457, true, (132683/1000000)⟩, ⟨357, true, (80993/250000)⟩, ⟨347, true, (350801/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 65, [2, 58, 51], ⟨67, false, (98557/500000)⟩⟩, ⟨.polynomial 53, [59, 56, 12], ⟨38, true, (286737/1000000)⟩⟩, ⟨.polynomial 66, [21, 35, 29], ⟨56, true, (1141/2500)⟩⟩, ⟨.polynomial 47, [36, 21, 50], ⟨69, true, (227499/500000)⟩⟩, ⟨.polynomial 2, [50, 5, 7, 61, 29], ⟨45, false, (151127/500000)⟩⟩, ⟨.polynomial 67, [8, 61, 5, 37, 49], ⟨15, true, (38597/250000)⟩⟩, ⟨.polynomial 68, [9, 59, 4, 60, 52], ⟨358, true, (135377/1000000)⟩⟩, ⟨.polynomial 33, [11, 58, 65, 14, 9], ⟨346, true, (274747/1000000)⟩⟩]
def state45 : List Endpoint := [⟨346, true, (274747/1000000)⟩, ⟨358, true, (135377/1000000)⟩, ⟨15, true, (38597/250000)⟩, ⟨45, false, (151127/500000)⟩, ⟨69, true, (227499/500000)⟩, ⟨56, true, (1141/2500)⟩, ⟨38, true, (286737/1000000)⟩, ⟨67, false, (98557/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 69, [52, 25, 12, 39, 33], ⟨349, false, (455819/1000000)⟩⟩, ⟨.polynomial 34, [12, 60, 67, 15, 11], ⟨356, true, (28027/100000)⟩⟩, ⟨.polynomial 70, [54, 25, 13, 41, 35], ⟨359, false, (68267/200000)⟩⟩, ⟨.polynomial 61, [15, 60, 40, 65, 2], ⟨45, true, (243233/1000000)⟩⟩, ⟨.polynomial 71, [66, 40, 4, 17, 29], ⟨456, true, (28529/200000)⟩⟩, ⟨.polynomial 72, [16, 63, 1, 6, 56], ⟨345, true, (62849/500000)⟩⟩, ⟨.polynomial 8, [17, 63, 46, 0, 9], ⟨359, true, (19269/62500)⟩⟩, ⟨.polynomial 73, [18, 63, 9, 0, 57], ⟨59, true, (35609/250000)⟩⟩]
def state46 : List Endpoint := [⟨59, true, (35609/250000)⟩, ⟨359, true, (19269/62500)⟩, ⟨345, true, (62849/500000)⟩, ⟨456, true, (28529/200000)⟩, ⟨45, true, (243233/1000000)⟩, ⟨359, false, (68267/200000)⟩, ⟨356, true, (28027/100000)⟩, ⟨349, false, (455819/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨59, true, (35609/250000)⟩, ⟨345, true, (62849/500000)⟩, ⟨456, true, (28529/200000)⟩, ⟨359, false, (68267/200000)⟩, ⟨356, true, (28027/100000)⟩, ⟨45, false, (151127/500000)⟩, ⟨69, true, (227499/500000)⟩, ⟨56, true, (1141/2500)⟩, ⟨67, false, (98557/500000)⟩, ⟨457, true, (132683/1000000)⟩, ⟨357, true, (80993/250000)⟩, ⟨567, false, (161397/1000000)⟩, ⟨467, false, (196299/1000000)⟩, ⟨69, false, (515617/1000000)⟩, ⟨379, false, (27711/100000)⟩, ⟨357, false, (73973/200000)⟩, ⟨579, true, (118549/1000000)⟩, ⟨347, false, (40197/100000)⟩, ⟨369, false, (37117/125000)⟩, ⟨46, true, (413321/1000000)⟩, ⟨37, true, (337221/1000000)⟩, ⟨467, true, (1691/10000)⟩, ⟨379, true, (235171/1000000)⟩, ⟨679, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 2, 3, 5, 6, 11, 12, 13, 15, 21, 22, 24, 25, 29, 30, 31, 32, 33, 36, 38, 41, 44, 47, 63, 65, 67, 73, 74] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 74, [7, 24, 0, 2, 5], ⟨569, true, (207649/1000000)⟩⟩, ⟨.polynomial 75, [2, 0, 5, 25, 4], ⟨456, true, (152829/1000000)⟩⟩, ⟨.polynomial 76, [29, 23, 21, 27, 10], ⟨346, true, (27479/100000)⟩⟩, ⟨.polynomial 77, [30, 26, 9, 28, 21], ⟨67, true, (10727/62500)⟩⟩, ⟨.polynomial 78, [11, 27, 0, 3, 17], ⟨567, true, (75719/500000)⟩⟩, ⟨.polynomial 78, [18, 16, 12, 28, 4], ⟨67, false, (4909/25000)⟩⟩, ⟨.polynomial 79, [3, 1, 31, 4, 18], ⟨356, true, (71099/250000)⟩⟩, ⟨.polynomial 80, [0, 30, 32, 6, 25], ⟨567, true, (154107/1000000)⟩⟩]
def state47 : List Endpoint := [⟨567, true, (154107/1000000)⟩, ⟨356, true, (71099/250000)⟩, ⟨67, false, (4909/25000)⟩, ⟨567, true, (75719/500000)⟩, ⟨67, true, (10727/62500)⟩, ⟨346, true, (27479/100000)⟩, ⟨456, true, (152829/1000000)⟩, ⟨569, true, (207649/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 56, [28, 17, 34, 18, 25], ⟨57, true, (23283/125000)⟩⟩, ⟨.polynomial 81, [29, 25, 0, 31, 24], ⟨79, true, (113259/500000)⟩⟩, ⟨.polynomial 42, [30, 33, 0, 35, 24], ⟨67, true, (94597/500000)⟩⟩, ⟨.polynomial 42, [5, 25, 31, 34, 36], ⟨79, false, (247869/1000000)⟩⟩, ⟨.polynomial 82, [38, 4, 1, 21, 24], ⟨57, true, (200891/1000000)⟩⟩, ⟨.polynomial 83, [0, 36, 2, 29, 24], ⟨79, true, (254723/1000000)⟩⟩]
def state48 : List Endpoint := [⟨79, true, (254723/1000000)⟩, ⟨57, true, (200891/1000000)⟩, ⟨79, false, (247869/1000000)⟩, ⟨67, true, (94597/500000)⟩, ⟨79, true, (113259/500000)⟩, ⟨57, true, (23283/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hbox : BoundsRpmmpm.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBFQ
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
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
  have hkept34 := retain_endpoints hstate33 retainChecked34
  have hstate34 := replayWithCorners_sound hs hx hr hkept34 checked34
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hstate36 := replayWithCorners_sound hs hx hr hstate35 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hkept39 := retain_endpoints hstate38 retainChecked39
  have hstate39 := replayWithCorners_sound hs hx hr hkept39 checked39
  have hstate40 := replayWithCorners_sound hs hx hr hstate39 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  exact false_of_endpoints (index := areaIndex (0,7,9))
    (l := 0) (u := 2) (low := (254723/1000000)) (high := (247869/1000000))
    hstate48 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedPlacement a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 1 6)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hAFP : OrientHolds false (Bracket.eval W (0,5,6)))
    (hAFQ : OrientHolds false (Bracket.eval W (0,5,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAEQ : OrientHolds false (Bracket.eval W (0,4,7)))
    (hAPR : OrientHolds true (Bracket.eval W (0,6,8)))
    (hBFQ : OrientHolds true (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmmpp
