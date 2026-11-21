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

/-! The scalar contradiction of the BC/SH route Rpmmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmmpm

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

def facts : List SFact := [Bracket.fact (2,5,6) false, Bracket.fact (2,4,6) false, Bracket.fact (0,8,7) true, Bracket.fact (2,9,6) false, Bracket.fact (7,9,2) true, Bracket.fact (7,9,0) true, Bracket.fact (7,8,9) true, Bracket.fact (4,7,9) false, Bracket.fact (6,9,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,7) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,8) false, Bracket.fact (2,4,7) true, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,5,6) false, Bracket.fact (0,5,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) false, Bracket.fact (0,6,8) true, Bracket.fact (2,5,7) false] ++ base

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
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,5,6) false :: Bracket.fact (0,5,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,4,7) false :: Bracket.fact (0,6,8) true :: Bracket.fact (2,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,6) false hAFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,5,7) false hAFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,7) false hAEQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) true hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,7) false hBFQ, base_holds p hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb16 := (Bracket.fact (7,9,2) true) :: (Bracket.fact (7,9,0) true) :: (Bracket.fact (7,8,9) true) :: (Bracket.fact (4,7,9) false) :: (Bracket.fact (6,9,8) false) :: (Bracket.fact (1,6,8) true) :: tb10
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    applyExtremeSteps_sound p.toPlacement hP hQ (steps := [⟨3, .central false, .hull 4, .hull 5, false, true⟩, ⟨3, .central false, .hull 3, .hull 5, false, false⟩, ⟨6, .hull 6, .central true, .hull 4, false, false⟩, ⟨6, .hull 5, .central true, .hull 4, false, true⟩, ⟨0, .hull 6, .central true, .hull 4, false, true⟩, ⟨1, .hull 5, .central true, .hull 4, false, true⟩]) ht10 (by rfl)
  have hf16 : SFact.Holds W (Bracket.fact (2,9,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 1) (V 6) (V 7) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 7 ∈ _; simp) hfar
      exact p.cap_triangle_not_two 6 hP hQ (p.interior 2).2.1
        (p.interior 3).2.2.2 (by decide) (by decide) (by decide) hfar hnear
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 9 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (9,1,6)) (sg := true) ht16 (by decide)) (Bracket.read_sound (b := (1,2,6)) (sg := true) ht16 (by decide))
    apply Bracket.fact_intro (2,9,6) false
    exact h
  let tb17 := (Bracket.fact (2,9,6) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (0,8,7) true) := by
    apply Bracket.fact_intro (0,8,7) true
    exact p.entry_cap_outside (k := 0) hc hP hQ
      (p.interior 2).2.1 (p.interior 3).2.2.2 (by decide) (by decide)
  let tb18 := (Bracket.fact (0,8,7) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (2,4,6) false) := by
    have hp : InTriangle (W 7) (W 2) (W 4) (W 0) := ⟨Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (4,0,7)) (sg := true) ht18 (by decide), Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)⟩
    have hout : ¬ InTriangle (W 6) (W 2) (W 4) (W 0) := by
      intro hq
      have hc := p.two_triangle_cost (i := 1) (j := 4) (k := 0) (by decide) (by decide) (by decide) hq hp
      have hcap := p.long_triangle_caps.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,0,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (0,2,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (2,4,6) false
    exact h
  let tb19 := (Bracket.fact (2,4,6) false) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,5,6) false) :=
    Plucker.infer_sound (p := ⟨2,0,4,5,6⟩) ht19
      (by decide : Plucker.infer ⟨2,0,4,5,6⟩ tb19 = some (Bracket.fact (2,5,6) false))
  let tb20 := (Bracket.fact (2,5,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨169, false, (2859080056817/5500000000000)⟩, ⟨149, false, (5709983551/11000000000)⟩, ⟨139, false, (69/100)⟩, ⟨269, false, (63500493/125500000)⟩, ⟨258, false, (13179699341/15750250000)⟩, ⟨256, false, (3613509183243/7843750000000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨45, false, (69/100)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨13, false, (41580/63001)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨169, true, (279/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨145, true, (31/251)⟩, ⟨367, true, (93/1000)⟩, ⟨139, true, (279/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (93/1000)⟩, ⟨135, true, (59960793/125500000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (114310121/251000000)⟩, ⟨345, true, (31/251)⟩, ⟨259, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (279/1000)⟩, ⟨125, true, (18433987914619/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨246, true, (93/1000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (347/500)⟩, ⟨237, true, (279/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨45, true, (660761559/3937562500)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (2570550659/15750250000)⟩, ⟨23, true, (93/1000)⟩]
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
    cap_seed hs (4,1,9) false (5709983551/11000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((5709983551/11000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (69/100) (by decide) (by decide +kernel) (by
      have hh := p.long_triangle_caps.2.2.2.2.2.1
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig,sarea] at hh ⊢
      nlinarith only [hh]),
    cap_seed hs (2,6,9) true (63500493/125500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 6 9 true
              [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7])] ((63500493/125500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (13179699341/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((13179699341/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,6) false (3613509183243/7843750000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 6 false
              [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((3613509183243/7843750000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (189/251) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((189/251))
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
    cost_seed p.domain hs (6,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (3,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (18433987914619/62750000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-18433987914619/62750000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,4) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (2570550659/15750250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRpmmpm.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-2570550659/15750250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def terms : SignedPoly := [((-10137/20000),[]), (1,[(2,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 7
def clause : Clause := [[(1,[34]), (-1,[37]), (-1,[347]), (-1,[47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,2,3,1,9⟩
def clause : Clause := [[(-1,[23, 19]), (-1,[12, 39]), (1,[29, 13])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,4,5,9⟩
def clause : Clause := [[(-1,[34, 59]), (1,[35, 49]), (-1,[39, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨0,3,4,7,9⟩
def clause : Clause := [[(1,[34, 79]), (-1,[37, 49]), (-1,[39, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨2,3,5,7,9⟩
def clause : Clause := [[(1,[235, 279]), (-1,[237, 259]), (-1,[239, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,0,4,1,6⟩
def clause : Clause := [[(-1,[34, 136]), (1,[13, 346]), (-1,[36, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨3,2,5,7,9⟩
def clause : Clause := [[(-1,[235, 379]), (-1,[237, 359]), (1,[239, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨6,3,5,7,9⟩
def clause : Clause := [[(-1,[356, 679]), (-1,[367, 569]), (1,[369, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨7,0,2,3,4⟩
def clause : Clause := [[(1,[27, 347]), (-1,[37, 247]), (-1,[47, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,0,3,6,9⟩
def clause : Clause := [[(-1,[37, 679]), (1,[67, 379]), (-1,[79, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,2,3,6,9⟩
def clause : Clause := [[(-1,[237, 679]), (1,[267, 379]), (-1,[279, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,3,1⟩
def clause : Clause := [[(-1,[29, 139]), (1,[39, 129]), (-1,[19, 239])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,3,5,1⟩
def clause : Clause := [[(-1,[39, 159]), (1,[59, 139]), (-1,[19, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,3,5,1⟩
def clause : Clause := [[(-1,[239, 159]), (1,[259, 139]), (-1,[129, 359])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,3,6,7⟩
def clause : Clause := [[(-1,[239, 679]), (1,[269, 379]), (-1,[279, 369])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 3 7 9
def clause : Clause := [[(-1,[37, 259]), (-1,[379, 25]), (1,[79, 235]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 3 4 6 9
def clause : Clause := [[(-1,[346, 259]), (1,[469, 235]), (-1,[369, 245]), (-1,[349, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 3 6 7 9
def clause : Clause := [[(-1,[367, 259]), (-1,[679, 235]), (1,[379, 256]), (-1,[369, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 5 1 6 7 9
def clause : Clause := [[(-1,[167, 259]), (-1,[679, 125]), (1,[179, 256]), (-1,[169, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 4 0 6 7 9
def clause : Clause := [[(-1,[67, 349]), (-1,[679, 34]), (-1,[79, 346]), (1,[69, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 0 4 5 9
def clause : Clause := [[(-1,[45, 379]), (-1,[459, 37]), (-1,[59, 347]), (1,[49, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 5 2 3 7 9
def clause : Clause := [[(-1,[237, 459]), (-1,[379, 245]), (-1,[279, 345]), (1,[239, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 3 5 9
def clause : Clause := [[(1,[35, 479]), (-1,[359, 47]), (-1,[59, 347]), (-1,[39, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 6 7 0 3 4 9
def clause : Clause := [[(-1,[34, 679]), (-1,[349, 67]), (-1,[49, 367]), (1,[39, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 6 7 0 4 5 9
def clause : Clause := [[(-1,[45, 679]), (-1,[459, 67]), (-1,[59, 467]), (1,[49, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 2 3 5 9
def clause : Clause := [[(-1,[235, 679]), (-1,[359, 267]), (-1,[259, 367]), (1,[239, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 6 7 4 5 1 9
def clause : Clause := [[(-1,[145, 679]), (-1,[159, 467]), (1,[149, 567]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 6 9 0 3 4 7
def clause : Clause := [[(-1,[34, 679]), (1,[347, 69]), (-1,[47, 369]), (-1,[37, 469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 6 9 2 3 5 7
def clause : Clause := [[(-1,[235, 679]), (1,[357, 269]), (-1,[257, 369]), (-1,[237, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(-1,[37]), (-1,[79]), (1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,9)
def clause : Clause := [[(-1,[67]), (-1,[79]), (1,[69]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,4,6)
def clause : Clause := [[(1,[234]), (-1,[246]), (-1,[236]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,6,7)
def clause : Clause := [[(-1,[236]), (-1,[267]), (1,[237]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,5,6,7)
def clause : Clause := [[(1,[256]), (-1,[267]), (-1,[257]), (-1,[567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (-1,[279]), (1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,1,7,9)
def clause : Clause := [[(-1,[137]), (-1,[379]), (1,[139]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (1,6,7,9)
def clause : Clause := [[(-1,[167]), (-1,[179]), (1,[169]), (-1,[679])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportQuad (9,3,2,0) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportQuad (3,2,9,5) [6, 7] false 2
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (9,1,0,2,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[(2,3,1)]),(-1,[(2,3,4)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,4)]), (1,[(3,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(0,3,5)]), (1,[(3,6,7)]), (1,[(5,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,7) 6
def clause : Clause := [[(1,[237]), (-1,[236]), (-1,[367]), (-1,[267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (3,1,9) 7
def clause : Clause := [[(1,[139]), (-1,[137]), (-1,[179]), (-1,[379])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (1,6,9) 7
def clause : Clause := [[(1,[169]), (-1,[167]), (-1,[679]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨3,0,2,6,9⟩
def clause : Clause := [[(-1,[23, 369]), (-1,[36, 239]), (1,[39, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,5,6,7⟩
def clause : Clause := [[(-1,[235, 367]), (-1,[236, 357]), (1,[237, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨3,2,6,7,9⟩
def clause : Clause := [[(-1,[236, 379]), (1,[237, 369]), (-1,[239, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨5,2,3,4,8⟩
def clause : Clause := [[(-1,[235, 458]), (-1,[245, 358]), (1,[258, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨7,0,3,4,5⟩
def clause : Clause := [[(-1,[37, 457]), (-1,[47, 357]), (1,[57, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨7,2,5,6,9⟩
def clause : Clause := [[(-1,[257, 679]), (-1,[267, 579]), (1,[279, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨9,0,3,4,5⟩
def clause : Clause := [[(-1,[39, 459]), (1,[49, 359]), (-1,[59, 349])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨9,3,4,5,1⟩
def clause : Clause := [[(-1,[349, 159]), (1,[359, 149]), (-1,[139, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,3,9) 7
def clause : Clause := [[(1,[39]), (-1,[37]), (-1,[379]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (2,3,5) 6
def clause : Clause := [[(1,[235]), (-1,[236]), (-1,[356]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨0,3,4,5,7⟩
def clause : Clause := [[(1,[34, 57]), (-1,[35, 47]), (-1,[37, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨3,0,2,5,6⟩
def clause : Clause := [[(-1,[23, 356]), (1,[35, 236]), (-1,[36, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨3,0,2,5,7⟩
def clause : Clause := [[(-1,[23, 357]), (1,[35, 237]), (-1,[37, 235])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,0,4,6,7⟩
def clause : Clause := [[(-1,[34, 367]), (-1,[36, 347]), (1,[37, 346])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,3,6,7,9⟩
def clause : Clause := [[(-1,[356, 579]), (1,[357, 569]), (-1,[359, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,0,3,5,9⟩
def clause : Clause := [[(-1,[37, 579]), (-1,[57, 379]), (1,[79, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(-1,[57, 679]), (-1,[67, 579]), (1,[79, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (-1,[257, 379]), (1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 0 7 3 4 5 9
def clause : Clause := [[(-1,[345, 79]), (-1,[459, 37]), (-1,[359, 47]), (1,[349, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 3 6 0 4 5 7
def clause : Clause := [[(-1,[45, 367]), (-1,[457, 36]), (1,[57, 346]), (-1,[47, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 5 7 3 4 6 9
def clause : Clause := [[(-1,[346, 579]), (1,[469, 357]), (-1,[369, 457]), (-1,[349, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : MixedPlacement a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨signed_clause hs C0.terms (by
      have hS := p.triangle_spread (i := 1) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 2) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 2) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,2)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 2) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C0.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (9,3,2,0) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_quad_clause p.domain hs (3,2,9,5) [6, 7] false 2 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,1,0,2,6) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by simpa [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig] using sub_nonneg.mpr p.anchor_orders.2.1) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 0) (W 3) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 0) (j := 2) (k := 5) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 0) (b := 3) (c := 5) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 3)|+|sarea (W 6) (W 7) (W 5)| ≤ sarea (W 0) (W 3) (W 5) at hS
      have hb : sarea (W 6) (W 7) (W 3) < 0 := Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 5) < 0 := Bracket.read_sound (b := (6,7,5)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 3) (W 6) (W 7),sarea_cycle (W 5) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 23], ⟨567, false, (153139/1000000)⟩⟩, ⟨.polynomial 1, [15, 51, 47], ⟨347, false, (460191/1000000)⟩⟩, ⟨.polynomial 2, [10, 43, 36], ⟨357, false, (380989/1000000)⟩⟩, ⟨.polynomial 3, [59, 47, 57, 51, 15], ⟨29, true, (110897/1000000)⟩⟩, ⟨.polynomial 4, [57, 49, 52, 51, 17], ⟨49, true, (103253/500000)⟩⟩, ⟨.polynomial 5, [55, 0, 53, 51, 19], ⟨79, true, (146789/1000000)⟩⟩, ⟨.polynomial 6, [47, 39, 46, 40, 14], ⟨279, true, (120173/1000000)⟩⟩, ⟨.polynomial 7, [60, 33, 58, 38, 19], ⟨346, true, (80983/500000)⟩⟩]
def state0 : List Endpoint := [⟨346, true, (80983/500000)⟩, ⟨279, true, (120173/1000000)⟩, ⟨79, true, (146789/1000000)⟩, ⟨49, true, (103253/500000)⟩, ⟨29, true, (110897/1000000)⟩, ⟨357, false, (380989/1000000)⟩, ⟨347, false, (460191/1000000)⟩, ⟨567, false, (153139/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [60, 34, 59, 36, 20], ⟨356, true, (41279/250000)⟩⟩, ⟨.polynomial 9, [15, 6, 50, 36, 52], ⟨379, false, (75197/200000)⟩⟩, ⟨.polynomial 10, [62, 30, 55, 42, 20], ⟨359, true, (22037/200000)⟩⟩, ⟨.polynomial 11, [2, 26, 34, 29, 10], ⟨369, true, (156751/1000000)⟩⟩, ⟨.polynomial 12, [62, 49, 58, 53, 10], ⟨27, true, (56383/500000)⟩⟩, ⟨.polynomial 13, [63, 28, 7, 36, 3], ⟨67, true, (105319/1000000)⟩⟩, ⟨.polynomial 14, [55, 29, 7, 37, 4], ⟨267, true, (19747/200000)⟩⟩, ⟨.polynomial 15, [11, 39, 59, 55, 26], ⟨129, true, (711/6250)⟩⟩]
def state1 : List Endpoint := [⟨129, true, (711/6250)⟩, ⟨267, true, (19747/200000)⟩, ⟨67, true, (105319/1000000)⟩, ⟨27, true, (56383/500000)⟩, ⟨369, true, (156751/1000000)⟩, ⟨359, true, (22037/200000)⟩, ⟨379, false, (75197/200000)⟩, ⟨356, true, (41279/250000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [64, 35, 60, 5, 18], ⟨59, true, (10839/100000)⟩⟩, ⟨.polynomial 17, [57, 36, 1, 6, 19], ⟨259, true, (22341/200000)⟩⟩, ⟨.polynomial 18, [58, 33, 11, 6, 21], ⟨379, true, (164787/1000000)⟩⟩, ⟨.polynomial 19, [69, 1, 0, 74, 67, 53, 27], ⟨79, true, (8141/50000)⟩⟩, ⟨.polynomial 20, [12, 2, 8, 59, 49, 55, 28], ⟨469, true, (42473/250000)⟩⟩, ⟨.polynomial 21, [44, 3, 36, 64, 9, 55, 26], ⟨379, true, (194293/1000000)⟩⟩, ⟨.polynomial 22, [39, 4, 37, 58, 38, 56, 27], ⟨179, true, (2159/15625)⟩⟩, ⟨.polynomial 23, [12, 10, 6, 64, 71, 57, 36], ⟨279, true, (61157/500000)⟩⟩]
def state2 : List Endpoint := [⟨279, true, (61157/500000)⟩, ⟨179, true, (2159/15625)⟩, ⟨379, true, (194293/1000000)⟩, ⟨469, true, (42473/250000)⟩, ⟨79, true, (8141/50000)⟩, ⟨379, true, (164787/1000000)⟩, ⟨259, true, (22341/200000)⟩, ⟨59, true, (10839/100000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [10, 53, 39, 77, 4, 16, 33], ⟨347, true, (10541/50000)⟩⟩, ⟨.polynomial 25, [72, 3, 45, 75, 8, 0, 22], ⟨49, true, (213659/1000000)⟩⟩, ⟨.polynomial 26, [67, 46, 4, 65, 2, 58, 32], ⟨457, true, (12651/100000)⟩⟩, ⟨.polynomial 27, [16, 73, 10, 2, 75, 0, 40], ⟨479, true, (137931/1000000)⟩⟩, ⟨.polynomial 28, [81, 43, 57, 14, 2, 51, 39], ⟨467, true, (130299/1000000)⟩⟩, ⟨.polynomial 29, [76, 44, 49, 15, 12, 0, 28], ⟨49, true, (64523/250000)⟩⟩, ⟨.polynomial 30, [36, 29, 73, 45, 12, 53, 15], ⟨359, false, (408987/1000000)⟩⟩, ⟨.polynomial 30, [74, 46, 20, 16, 13, 54, 37], ⟨567, true, (56979/500000)⟩⟩]
def state3 : List Endpoint := [⟨567, true, (56979/500000)⟩, ⟨359, false, (408987/1000000)⟩, ⟨49, true, (64523/250000)⟩, ⟨467, true, (130299/1000000)⟩, ⟨479, true, (137931/1000000)⟩, ⟨457, true, (12651/100000)⟩, ⟨49, true, (213659/1000000)⟩, ⟨347, true, (10541/50000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [54, 47, 51, 3, 52, 49, 31], ⟨149, true, (210611/1000000)⟩⟩, ⟨.polynomial 32, [86, 48, 79, 21, 83, 12, 42], ⟨347, true, (115103/500000)⟩⟩, ⟨.polynomial 33, [77, 49, 68, 22, 75, 52, 37], ⟨357, true, (4153/20000)⟩⟩, ⟨.polynomial 34, [86, 21, 58], ⟨37, true, (291319/1000000)⟩⟩, ⟨.polynomial 35, [47, 16, 14], ⟨37, false, (482217/1000000)⟩⟩, ⟨.polynomial 36, [23, 17, 52], ⟨69, true, (361139/1000000)⟩⟩, ⟨.polynomial 37, [80, 76, 30], ⟨234, true, (173983/500000)⟩⟩, ⟨.polynomial 38, [81, 24, 62], ⟨237, true, (56947/200000)⟩⟩]
def state4 : List Endpoint := [⟨237, true, (56947/200000)⟩, ⟨234, true, (173983/500000)⟩, ⟨69, true, (361139/1000000)⟩, ⟨37, false, (482217/1000000)⟩, ⟨37, true, (291319/1000000)⟩, ⟨357, true, (4153/20000)⟩, ⟨347, true, (115103/500000)⟩, ⟨149, true, (210611/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨237, true, (56947/200000)⟩, ⟨234, true, (173983/500000)⟩, ⟨69, true, (361139/1000000)⟩, ⟨37, false, (482217/1000000)⟩, ⟨37, true, (291319/1000000)⟩, ⟨357, true, (4153/20000)⟩, ⟨347, true, (115103/500000)⟩, ⟨149, true, (210611/1000000)⟩, ⟨567, true, (56979/500000)⟩, ⟨359, false, (408987/1000000)⟩, ⟨49, true, (64523/250000)⟩, ⟨467, true, (130299/1000000)⟩, ⟨479, true, (137931/1000000)⟩, ⟨457, true, (12651/100000)⟩, ⟨279, true, (61157/500000)⟩, ⟨179, true, (2159/15625)⟩, ⟨379, true, (194293/1000000)⟩, ⟨259, true, (22341/200000)⟩, ⟨59, true, (10839/100000)⟩, ⟨267, true, (19747/200000)⟩, ⟨67, true, (105319/1000000)⟩, ⟨369, true, (156751/1000000)⟩, ⟨567, false, (153139/1000000)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨149, false, (5709983551/11000000000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (13179699341/15750250000)⟩, ⟨239, false, (189/251)⟩, ⟨123, false, (41580/63001)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (18433987914619/62750000000000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨236, true, (93/1000)⟩, ⟨235, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (347/500)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 22, 23, 25, 26, 28, 39, 40, 41, 42, 44, 46, 47, 48, 49, 51, 53, 54, 55, 57, 59, 60, 61, 63, 65, 66, 69, 70, 72, 74, 76, 77, 80, 82, 83, 84, 86, 88, 89, 91, 92, 93, 96] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [49, 27, 21], ⟨269, false, (251619/500000)⟩⟩, ⟨.polynomial 40, [48, 46, 14], ⟨245, true, (31251/100000)⟩⟩, ⟨.polynomial 41, [49, 16, 14], ⟨249, true, (70649/200000)⟩⟩, ⟨.polynomial 42, [48, 22, 11], ⟨256, true, (305693/1000000)⟩⟩, ⟨.polynomial 43, [23, 18, 38], ⟨269, true, (314049/1000000)⟩⟩, ⟨.polynomial 44, [45, 21, 20], ⟨139, true, (425469/1000000)⟩⟩, ⟨.polynomial 45, [41, 21, 40], ⟨169, true, (20261/62500)⟩⟩, ⟨.polynomial 46, [60, 34], ⟨29, true, (5571/50000)⟩⟩]
def state5 : List Endpoint := [⟨29, true, (5571/50000)⟩, ⟨169, true, (20261/62500)⟩, ⟨139, true, (425469/1000000)⟩, ⟨269, true, (314049/1000000)⟩, ⟨256, true, (305693/1000000)⟩, ⟨249, true, (70649/200000)⟩, ⟨245, true, (31251/100000)⟩, ⟨269, false, (251619/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [58, 35], ⟨359, true, (5571/50000)⟩⟩, ⟨.polynomial 48, [2, 8], ⟨129, true, (82353/500000)⟩⟩, ⟨.polynomial 49, [11], ⟨123, true, (173983/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [44, 17, 63, 15, 64, 21], ⟨79, true, (33581/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [45, 18, 64, 16, 45], ⟨347, false, (6998/15625)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [46, 19, 65, 17, 31, 4, 50], ⟨579, true, (19863/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 1,9, true⟩, [47, 20, 66, 18, 65, 8, 21], ⟨179, true, (6853/40000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [18, 54, 35, 70, 72, 21], ⟨346, true, (178241/1000000)⟩⟩]
def state6 : List Endpoint := [⟨346, true, (178241/1000000)⟩, ⟨179, true, (6853/40000)⟩, ⟨579, true, (19863/200000)⟩, ⟨347, false, (6998/15625)⟩, ⟨79, true, (33581/200000)⟩, ⟨123, true, (173983/500000)⟩, ⟨129, true, (82353/500000)⟩, ⟨359, true, (5571/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 3,5, false⟩, [19, 55, 36, 71, 72, 21], ⟨356, true, (173891/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,9, false⟩, [20, 56, 37, 72, 70, 33], ⟨369, true, (34263/200000)⟩⟩, ⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [49, 0, 20, 73, 76, 66], ⟨236, true, (95879/1000000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [49, 53, 7, 39, 76, 3, 61], ⟨347, true, (6919/25000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [50, 54, 8, 40, 76, 3, 11], ⟨357, true, (229087/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 6, 2,1, true⟩, [50, 4, 17, 2, 10, 67], ⟨126, true, (17867/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [51, 1, 67, 22, 14, 75, 40], ⟨79, true, (181639/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [52, 2, 68, 23, 52], ⟨237, false, (215451/500000)⟩⟩]
def state7 : List Endpoint := [⟨237, false, (215451/500000)⟩, ⟨79, true, (181639/1000000)⟩, ⟨126, true, (17867/100000)⟩, ⟨357, true, (229087/1000000)⟩, ⟨347, true, (6919/25000)⟩, ⟨236, true, (95879/1000000)⟩, ⟨369, true, (34263/200000)⟩, ⟨356, true, (173891/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,9, true⟩, [53, 3, 69, 24, 72, 41], ⟨279, true, (63977/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,5, true⟩, [54, 4, 70, 25, 54], ⟨357, false, (187627/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,9, true⟩, [55, 5, 71, 26, 53, 17], ⟨379, false, (333121/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 68, 5, 8, 24, 69, 34], ⟨469, true, (29729/125000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [4, 67, 47, 9, 78, 7], ⟨356, true, (200757/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,9, false⟩, [5, 68, 48, 10, 77, 45], ⟨369, true, (38603/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [6, 69, 49, 11, 28, 74, 43], ⟨456, true, (82483/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,5, false⟩, [58, 1, 26, 12, 60, 48], ⟨256, false, (449871/1000000)⟩⟩]
def state8 : List Endpoint := [⟨256, false, (449871/1000000)⟩, ⟨456, true, (82483/500000)⟩, ⟨369, true, (38603/200000)⟩, ⟨356, true, (200757/1000000)⟩, ⟨469, true, (29729/125000)⟩, ⟨379, false, (333121/1000000)⟩, ⟨357, false, (187627/500000)⟩, ⟨279, true, (63977/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨256, false, (449871/1000000)⟩, ⟨456, true, (82483/500000)⟩, ⟨369, true, (38603/200000)⟩, ⟨356, true, (200757/1000000)⟩, ⟨469, true, (29729/125000)⟩, ⟨379, false, (333121/1000000)⟩, ⟨357, false, (187627/500000)⟩, ⟨279, true, (63977/500000)⟩, ⟨79, true, (181639/1000000)⟩, ⟨347, true, (6919/25000)⟩, ⟨236, true, (95879/1000000)⟩, ⟨179, true, (6853/40000)⟩, ⟨579, true, (19863/200000)⟩, ⟨347, false, (6998/15625)⟩, ⟨129, true, (82353/500000)⟩, ⟨359, true, (5571/50000)⟩, ⟨269, true, (314049/1000000)⟩, ⟨245, true, (31251/100000)⟩, ⟨37, true, (291319/1000000)⟩, ⟨567, true, (56979/500000)⟩, ⟨359, false, (408987/1000000)⟩, ⟨467, true, (130299/1000000)⟩, ⟨379, true, (194293/1000000)⟩, ⟨259, true, (22341/200000)⟩, ⟨59, true, (10839/100000)⟩, ⟨267, true, (19747/200000)⟩, ⟨567, false, (153139/1000000)⟩, ⟨169, false, (2859080056817/5500000000000)⟩, ⟨149, false, (5709983551/11000000000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (13179699341/15750250000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨167, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨137, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (31/251)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨235, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨39, true, (347/500)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 13, 17, 18, 19, 22, 23, 27, 30, 36, 40, 41, 43, 48, 49, 50, 51, 54, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 90] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [31, 2, 16, 10, 31], ⟨269, false, (92819/200000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,5, false⟩, [0, 38, 8, 26, 51, 4, 16], ⟨357, true, (252793/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [1, 39, 9, 27, 19, 3, 42], ⟨457, true, (156829/1000000)⟩⟩, ⟨.barycentric ⟨(1,6,9), 7, 0,9, false⟩, [30, 40, 14, 41, 54, 36], ⟨79, false, (168153/500000)⟩⟩, ⟨.polynomial 50, [46, 25], ⟨34, true, (730149/1000000)⟩⟩, ⟨.polynomial 51, [47, 24], ⟨35, true, (44613/62500)⟩⟩, ⟨.polynomial 0, [48, 25], ⟨235, true, (44613/62500)⟩⟩, ⟨.polynomial 2, [39, 54, 5], ⟨237, false, (101799/250000)⟩⟩]
def state9 : List Endpoint := [⟨237, false, (101799/250000)⟩, ⟨235, true, (44613/62500)⟩, ⟨35, true, (44613/62500)⟩, ⟨34, true, (730149/1000000)⟩, ⟨79, false, (168153/500000)⟩, ⟨457, true, (156829/1000000)⟩, ⟨357, true, (252793/1000000)⟩, ⟨269, false, (92819/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 52, [18, 33, 50], ⟨237, true, (143807/500000)⟩⟩, ⟨.polynomial 53, [57, 56, 6], ⟨245, true, (342829/1000000)⟩⟩, ⟨.polynomial 54, [53, 32, 21], ⟨139, true, (229309/500000)⟩⟩, ⟨.polynomial 55, [49, 22, 48], ⟨169, true, (14293/40000)⟩⟩, ⟨.polynomial 5, [48, 8, 65, 64, 30], ⟨49, false, (739151/1000000)⟩⟩, ⟨.polynomial 6, [4, 36, 62, 60, 45], ⟨279, true, (128381/1000000)⟩⟩, ⟨.polynomial 56, [70, 16, 69, 63, 48], ⟨236, true, (98283/1000000)⟩⟩, ⟨.polynomial 57, [9, 60, 69, 61, 51], ⟨358, true, (15147/125000)⟩⟩]
def state10 : List Endpoint := [⟨358, true, (15147/125000)⟩, ⟨236, true, (98283/1000000)⟩, ⟨279, true, (128381/1000000)⟩, ⟨49, false, (739151/1000000)⟩, ⟨169, true, (14293/40000)⟩, ⟨139, true, (229309/500000)⟩, ⟨245, true, (342829/1000000)⟩, ⟨237, true, (143807/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 58, [9, 58, 1, 14, 8], ⟨356, true, (112021/500000)⟩⟩, ⟨.polynomial 59, [2, 39, 66, 59, 9], ⟨369, true, (205399/1000000)⟩⟩, ⟨.polynomial 10, [12, 58, 42, 64, 38], ⟨45, true, (39009/200000)⟩⟩, ⟨.polynomial 60, [12, 60, 9, 3, 49], ⟨345, true, (8061/62500)⟩⟩, ⟨.polynomial 61, [38, 17, 72, 18, 33], ⟨57, true, (154501/1000000)⟩⟩, ⟨.polynomial 13, [39, 58, 29, 63, 26], ⟨67, true, (132039/1000000)⟩⟩, ⟨.polynomial 14, [13, 59, 8, 64, 27], ⟨267, true, (14517/125000)⟩⟩, ⟨.polynomial 62, [70, 60, 0, 35, 49], ⟨279, true, (26359/200000)⟩⟩]
def state11 : List Endpoint := [⟨279, true, (26359/200000)⟩, ⟨267, true, (14517/125000)⟩, ⟨67, true, (132039/1000000)⟩, ⟨57, true, (154501/1000000)⟩, ⟨345, true, (8061/62500)⟩, ⟨45, true, (39009/200000)⟩, ⟨369, true, (205399/1000000)⟩, ⟨356, true, (112021/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [77, 64, 48, 68, 11], ⟨359, true, (122061/1000000)⟩⟩, ⟨.polynomial 16, [78, 64, 76, 0, 54], ⟨59, true, (10999/100000)⟩⟩, ⟨.polynomial 17, [75, 65, 40, 1, 55], ⟨259, true, (4907/40000)⟩⟩, ⟨.polynomial 64, [71, 66, 16, 67, 55], ⟨359, true, (31153/250000)⟩⟩, ⟨.polynomial 21, [70, 1, 65, 21, 10, 75, 28], ⟨379, true, (26923/125000)⟩⟩, ⟨.polynomial 25, [10, 0, 69, 47, 3, 38, 35], ⟨49, true, (66317/250000)⟩⟩, ⟨.polynomial 28, [25, 67, 74, 8, 0, 72, 64], ⟨467, true, (73783/500000)⟩⟩, ⟨.polynomial 29, [12, 68, 71, 9, 5, 0, 57], ⟨49, true, (152311/500000)⟩⟩]
def state12 : List Endpoint := [⟨49, true, (152311/500000)⟩, ⟨467, true, (73783/500000)⟩, ⟨49, true, (66317/250000)⟩, ⟨379, true, (26923/125000)⟩, ⟨359, true, (31153/250000)⟩, ⟨259, true, (4907/40000)⟩, ⟨59, true, (10999/100000)⟩, ⟨359, true, (122061/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨49, true, (152311/500000)⟩, ⟨467, true, (73783/500000)⟩, ⟨379, true, (26923/125000)⟩, ⟨359, true, (31153/250000)⟩, ⟨259, true, (4907/40000)⟩, ⟨59, true, (10999/100000)⟩, ⟨279, true, (26359/200000)⟩, ⟨267, true, (14517/125000)⟩, ⟨67, true, (132039/1000000)⟩, ⟨57, true, (154501/1000000)⟩, ⟨345, true, (8061/62500)⟩, ⟨369, true, (205399/1000000)⟩, ⟨356, true, (112021/500000)⟩, ⟨236, true, (98283/1000000)⟩, ⟨169, true, (14293/40000)⟩, ⟨245, true, (342829/1000000)⟩, ⟨235, true, (44613/62500)⟩, ⟨35, true, (44613/62500)⟩, ⟨34, true, (730149/1000000)⟩, ⟨457, true, (156829/1000000)⟩, ⟨469, true, (29729/125000)⟩, ⟨79, true, (181639/1000000)⟩, ⟨37, true, (291319/1000000)⟩, ⟨567, false, (153139/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (13179699341/15750250000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨69, false, (2164052681/3937562500)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨349, true, (817671491227/3451250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 20, 22, 25, 26, 27, 29, 36, 40, 50, 58, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 76, 77, 79, 80, 81, 83, 84, 86, 87, 88] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 30, [26, 23, 16, 32, 4, 36, 7], ⟨359, false, (323061/1000000)⟩⟩, ⟨.polynomial 30, [17, 33, 4, 8, 5, 37, 27], ⟨567, true, (122531/1000000)⟩⟩, ⟨.polynomial 32, [20, 34, 45, 13, 24, 22, 30], ⟨347, true, (35547/125000)⟩⟩, ⟨.polynomial 34, [48, 11, 39], ⟨37, true, (318039/1000000)⟩⟩, ⟨.polynomial 65, [49, 33, 15], ⟨69, false, (540931/1000000)⟩⟩, ⟨.polynomial 35, [34, 26, 7], ⟨37, false, (442307/1000000)⟩⟩, ⟨.polynomial 35, [2, 27, 8], ⟨39, true, (357531/500000)⟩⟩, ⟨.polynomial 36, [15, 28, 39], ⟨69, true, (203339/500000)⟩⟩]
def state13 : List Endpoint := [⟨69, true, (203339/500000)⟩, ⟨39, true, (357531/500000)⟩, ⟨37, false, (442307/1000000)⟩, ⟨69, false, (540931/1000000)⟩, ⟨37, true, (318039/1000000)⟩, ⟨347, true, (35547/125000)⟩, ⟨567, true, (122531/1000000)⟩, ⟨359, false, (323061/1000000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 38, [21, 15, 44], ⟨237, true, (307419/1000000)⟩⟩, ⟨.polynomial 39, [22, 35, 20], ⟨269, false, (449307/1000000)⟩⟩, ⟨.polynomial 43, [17, 16, 42], ⟨269, true, (340931/1000000)⟩⟩, ⟨.polynomial 48, [25, 1], ⟨129, true, (40077/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [43, 9, 55, 8, 5, 12], ⟨79, true, (24541/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 3,4, true⟩, [44, 10, 56, 9, 44], ⟨347, false, (13161/31250)⟩⟩, ⟨.barycentric ⟨(0,3,4), 7, 5,9, false⟩, [45, 11, 57, 10, 19, 17, 48], ⟨579, true, (51169/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 3,4, false⟩, [9, 51, 23, 60, 33, 12], ⟨346, true, (42663/200000)⟩⟩]
def state14 : List Endpoint := [⟨346, true, (42663/200000)⟩, ⟨579, true, (51169/500000)⟩, ⟨347, false, (13161/31250)⟩, ⟨79, true, (24541/125000)⟩, ⟨129, true, (40077/200000)⟩, ⟨269, true, (340931/1000000)⟩, ⟨269, false, (449307/1000000)⟩, ⟨237, true, (307419/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,3,9), 6, 2,3, false⟩, [45, 27, 8, 61, 62, 57], ⟨236, true, (19931/200000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,4, false⟩, [12, 49, 4, 25, 35, 1, 54], ⟨347, true, (153967/500000)⟩⟩, ⟨.barycentric ⟨(0,6,9), 7, 3,5, false⟩, [13, 50, 5, 26, 35, 30, 21], ⟨357, true, (261997/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,3, true⟩, [46, 0, 58, 10, 46], ⟨237, false, (49749/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,9, true⟩, [47, 1, 59, 11, 61, 24], ⟨279, true, (67899/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,5, true⟩, [48, 2, 60, 12, 48], ⟨357, false, (35257/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 3,9, true⟩, [49, 3, 61, 13, 48, 25], ⟨379, false, (60339/200000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 3,5, false⟩, [3, 59, 30, 6, 39, 4], ⟨356, true, (581/2500)⟩⟩]
def state15 : List Endpoint := [⟨356, true, (581/2500)⟩, ⟨379, false, (60339/200000)⟩, ⟨357, false, (35257/100000)⟩, ⟨279, true, (67899/500000)⟩, ⟨237, false, (49749/125000)⟩, ⟨357, true, (261997/1000000)⟩, ⟨347, true, (153967/500000)⟩, ⟨236, true, (19931/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,3,7), 6, 3,9, false⟩, [4, 60, 31, 7, 65, 26], ⟨369, true, (2161/10000)⟩⟩, ⟨.barycentric ⟨(2,3,7), 6, 4,5, false⟩, [5, 61, 32, 8, 40, 35, 44], ⟨456, true, (185921/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 2,9, false⟩, [52, 1, 15, 9, 52], ⟨269, false, (218617/500000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 3,5, false⟩, [0, 59, 6, 34, 43, 3, 30], ⟨357, true, (283411/1000000)⟩⟩, ⟨.barycentric ⟨(2,6,9), 7, 4,5, false⟩, [1, 60, 7, 35, 43, 2, 62], ⟨457, true, (87499/500000)⟩⟩, ⟨.polynomial 50, [65, 30], ⟨34, true, (93427/125000)⟩⟩, ⟨.polynomial 0, [66, 28], ⟨235, true, (722381/1000000)⟩⟩, ⟨.polynomial 66, [27, 40, 3], ⟨35, true, (755951/1000000)⟩⟩]
def state16 : List Endpoint := [⟨35, true, (755951/1000000)⟩, ⟨235, true, (722381/1000000)⟩, ⟨34, true, (93427/125000)⟩, ⟨457, true, (87499/500000)⟩, ⟨357, true, (283411/1000000)⟩, ⟨269, false, (218617/500000)⟩, ⟨456, true, (185921/1000000)⟩, ⟨369, true, (2161/10000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨35, true, (755951/1000000)⟩, ⟨235, true, (722381/1000000)⟩, ⟨34, true, (93427/125000)⟩, ⟨457, true, (87499/500000)⟩, ⟨357, true, (283411/1000000)⟩, ⟨369, true, (2161/10000)⟩, ⟨356, true, (581/2500)⟩, ⟨379, false, (60339/200000)⟩, ⟨357, false, (35257/100000)⟩, ⟨347, true, (153967/500000)⟩, ⟨236, true, (19931/200000)⟩, ⟨579, true, (51169/500000)⟩, ⟨347, false, (13161/31250)⟩, ⟨79, true, (24541/125000)⟩, ⟨129, true, (40077/200000)⟩, ⟨37, true, (318039/1000000)⟩, ⟨567, true, (122531/1000000)⟩, ⟨359, false, (323061/1000000)⟩, ⟨379, true, (26923/125000)⟩, ⟨59, true, (10999/100000)⟩, ⟨267, true, (14517/125000)⟩, ⟨345, true, (8061/62500)⟩, ⟨567, false, (153139/1000000)⟩, ⟨139, false, (69/100)⟩, ⟨258, false, (13179699341/15750250000)⟩, ⟨239, false, (189/251)⟩, ⟨235, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨35, false, (220/251)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨247, true, (93/1000)⟩, ⟨239, true, (347/500)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨38, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 7, 8, 9, 10, 14, 15, 17, 18, 19, 20, 28, 30, 31, 34, 37, 39, 42, 55, 56, 57, 58, 59, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 66, [28, 15, 4], ⟨57, false, (55009/200000)⟩⟩, ⟨.polynomial 67, [28, 43, 6], ⟨69, false, (53023/100000)⟩⟩, ⟨.polynomial 68, [17, 15, 20], ⟨39, true, (729751/1000000)⟩⟩, ⟨.polynomial 69, [29, 13, 9], ⟨256, false, (210467/500000)⟩⟩, ⟨.polynomial 2, [30, 40, 8], ⟨237, false, (188289/500000)⟩⟩, ⟨.polynomial 52, [15, 25, 39], ⟨237, true, (308791/1000000)⟩⟩, ⟨.polynomial 53, [43, 42, 9], ⟨245, true, (180499/500000)⟩⟩, ⟨.polynomial 70, [36, 6, 7, 47, 22], ⟨45, false, (249319/500000)⟩⟩]
def state17 : List Endpoint := [⟨45, false, (249319/500000)⟩, ⟨245, true, (180499/500000)⟩, ⟨237, true, (308791/1000000)⟩, ⟨237, false, (188289/500000)⟩, ⟨256, false, (210467/500000)⟩, ⟨39, true, (729751/1000000)⟩, ⟨69, false, (53023/100000)⟩, ⟨57, false, (55009/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 71, [51, 14, 50, 9, 36], ⟨236, true, (50653/500000)⟩⟩, ⟨.polynomial 72, [37, 4, 52, 13, 10], ⟨37, false, (420431/1000000)⟩⟩, ⟨.polynomial 57, [10, 45, 51, 31, 39], ⟨358, true, (3193/25000)⟩⟩, ⟨.polynomial 73, [13, 45, 53, 20, 1], ⟨346, true, (46689/200000)⟩⟩, ⟨.polynomial 58, [13, 46, 3, 16, 7], ⟨356, true, (127321/500000)⟩⟩, ⟨.polynomial 10, [13, 45, 32, 34, 30], ⟨45, true, (32691/125000)⟩⟩, ⟨.polynomial 10, [14, 46, 33, 35, 6], ⟨359, true, (1059/6250)⟩⟩, ⟨.polynomial 60, [16, 48, 8, 4, 39], ⟨345, true, (135383/1000000)⟩⟩]
def state18 : List Endpoint := [⟨345, true, (135383/1000000)⟩, ⟨359, true, (1059/6250)⟩, ⟨45, true, (32691/125000)⟩, ⟨356, true, (127321/500000)⟩, ⟨346, true, (46689/200000)⟩, ⟨358, true, (3193/25000)⟩, ⟨37, false, (420431/1000000)⟩, ⟨236, true, (50653/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 74, [3, 27, 1, 32, 24], ⟨569, true, (132799/1000000)⟩⟩, ⟨.polynomial 11, [4, 47, 51, 0, 39], ⟨369, true, (235289/1000000)⟩⟩, ⟨.polynomial 61, [33, 21, 58, 22, 30], ⟨57, true, (38947/200000)⟩⟩, ⟨.polynomial 75, [34, 30, 0, 37, 27], ⟨79, true, (211277/1000000)⟩⟩, ⟨.polynomial 13, [35, 50, 0, 54, 27], ⟨67, true, (81583/500000)⟩⟩, ⟨.polynomial 76, [2, 51, 0, 32, 43], ⟨79, true, (227299/1000000)⟩⟩, ⟨.polynomial 77, [16, 33, 58, 40, 30], ⟨279, true, (36611/250000)⟩⟩, ⟨.polynomial 14, [17, 53, 0, 57, 30], ⟨267, true, (140329/1000000)⟩⟩]
def state19 : List Endpoint := [⟨267, true, (140329/1000000)⟩, ⟨279, true, (36611/250000)⟩, ⟨79, true, (227299/1000000)⟩, ⟨67, true, (81583/500000)⟩, ⟨79, true, (211277/1000000)⟩, ⟨57, true, (38947/200000)⟩, ⟨369, true, (235289/1000000)⟩, ⟨569, true, (132799/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 62, [60, 54, 0, 35, 46], ⟨279, true, (30051/200000)⟩⟩, ⟨.polynomial 16, [22, 56, 64, 10, 48], ⟨59, true, (24239/200000)⟩⟩, ⟨.polynomial 17, [64, 57, 40, 11, 49], ⟨259, true, (71373/500000)⟩⟩, ⟨.polynomial 78, [11, 5, 59, 42, 12, 67, 26], ⟨349, true, (27671/100000)⟩⟩, ⟨.polynomial 21, [62, 1, 58, 29, 10, 64, 24], ⟨379, true, (121561/500000)⟩⟩, ⟨.polynomial 24, [8, 1, 59, 31, 7, 17, 27], ⟨347, true, (316317/1000000)⟩⟩, ⟨.polynomial 79, [16, 64, 33, 72, 70, 17, 29], ⟨346, true, (116851/500000)⟩⟩, ⟨.polynomial 25, [17, 2, 63, 46, 5, 1, 39], ⟨49, true, (186483/500000)⟩⟩]
def state20 : List Endpoint := [⟨49, true, (186483/500000)⟩, ⟨346, true, (116851/500000)⟩, ⟨347, true, (316317/1000000)⟩, ⟨379, true, (121561/500000)⟩, ⟨349, true, (27671/100000)⟩, ⟨259, true, (71373/500000)⟩, ⟨59, true, (24239/200000)⟩, ⟨279, true, (30051/200000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨49, true, (186483/500000)⟩, ⟨346, true, (116851/500000)⟩, ⟨379, true, (121561/500000)⟩, ⟨349, true, (27671/100000)⟩, ⟨59, true, (24239/200000)⟩, ⟨279, true, (30051/200000)⟩, ⟨79, true, (227299/1000000)⟩, ⟨67, true, (81583/500000)⟩, ⟨369, true, (235289/1000000)⟩, ⟨345, true, (135383/1000000)⟩, ⟨45, true, (32691/125000)⟩, ⟨245, true, (180499/500000)⟩, ⟨237, true, (308791/1000000)⟩, ⟨69, false, (53023/100000)⟩, ⟨34, true, (93427/125000)⟩, ⟨357, false, (35257/100000)⟩, ⟨579, true, (51169/500000)⟩, ⟨37, true, (318039/1000000)⟩, ⟨567, true, (122531/1000000)⟩, ⟨567, false, (153139/1000000)⟩, ⟨239, false, (189/251)⟩, ⟨39, false, (2908323117/3465055000)⟩, ⟨34, false, (3276800941/3937562500)⟩, ⟨679, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨367, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 3, 4, 6, 7, 10, 11, 14, 16, 18, 25, 26, 30, 34, 40, 43, 47, 48, 54, 57, 59, 61, 62, 64, 66, 72, 74] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 26, [12, 24, 2, 11, 5, 9, 20], ⟨457, true, (18171/100000)⟩⟩, ⟨.polynomial 80, [2, 17, 9, 0, 4, 19, 16], ⟨469, true, (142633/500000)⟩⟩, ⟨.polynomial 28, [16, 25, 5, 9, 2, 27, 23], ⟨467, true, (177933/1000000)⟩⟩, ⟨.polynomial 29, [13, 26, 27, 10, 7, 0, 22], ⟨49, true, (39873/100000)⟩⟩, ⟨.polynomial 32, [18, 27, 30, 12, 21, 2, 17], ⟨347, true, (85867/250000)⟩⟩, ⟨.polynomial 34, [32, 12, 30], ⟨37, true, (174583/500000)⟩⟩, ⟨.polynomial 35, [0, 27, 8], ⟨79, false, (123521/500000)⟩⟩, ⟨.polynomial 35, [1, 13, 9], ⟨39, true, (819587/1000000)⟩⟩]
def state21 : List Endpoint := [⟨39, true, (819587/1000000)⟩, ⟨79, false, (123521/500000)⟩, ⟨37, true, (174583/500000)⟩, ⟨347, true, (85867/250000)⟩, ⟨49, true, (39873/100000)⟩, ⟨467, true, (177933/1000000)⟩, ⟨469, true, (142633/500000)⟩, ⟨457, true, (18171/100000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(0,3,4), 7, 0,9, true⟩, [30, 3, 34, 2, 0, 4], ⟨79, true, (32361/125000)⟩⟩]
def state22 : List Endpoint := [⟨79, true, (32361/125000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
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
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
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
  exact false_of_endpoints (index := areaIndex (0,7,9))
    (l := 0) (u := 2) (low := (32361/125000)) (high := (123521/500000))
    hstate22 (by decide +kernel) (by decide +kernel) (by norm_num)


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
    (hBFQ : OrientHolds false (Bracket.eval W (2,5,7))) : False := by
  have hbox := BoundsRpmmpm.bounds_hold p hc  hEHQ hAFP hAFQ hACP hAEP
  exact Stage0.excluded p hc hbox hEHQ hAFP hAFQ hACP hAEP hAEQ hAPR hBFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.BC_SH.Rpmmpmmpm
