module

public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEF
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SignGeometry
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ExtremeSigns
public import Heilbronn.Ten.SixBoundary.OppositeCaps.LineOrder
public import Heilbronn.Ten.SixBoundary.OppositeCaps.ScalarModel
public import Heilbronn.Ten.SixBoundary.OppositeCaps.SpreadFactors
public import Heilbronn.Ten.SixBoundary.OppositeCaps.Separation
public import Heilbronn.Ten.SixBoundary.OppositeCaps.CaseTree
public import Heilbronn.Ten.OneCorner.CentralPairThreeCaps.PhysicalTerminal
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFRegion
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodBoundsRppmmmmpp

/-! The scalar contradiction of the AB/EF route Rppmmmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmmppm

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

open MixedSigns.AB_EF (base)

namespace Stage0

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (6,9,0) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-7454201171/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((1217591/500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,7,8) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((3378039487/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-105801192731/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (2,1,7) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-25691748857/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((908807777/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,7,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((42002457773/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,9) true) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-82989/500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (3,5,6) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-32837031/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,6,9) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-2123732581/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (4,1,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-13918618557/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((9056885067/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,7,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-35796014647/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-36012073221/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (6,9,0) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨0, .hull 6, .central false, .hull 4, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht14 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (132098660901/250000000000)⟩, ⟨148, false, (714057/1000000)⟩, ⟨146, false, (621061/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨138, false, (149753270057/250000000000)⟩, ⟨359, false, (580177/1000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨134, false, (167941/200000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨123, false, (31049435903/50000000000)⟩, ⟨235, false, (184883/250000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨18, false, (11157/15625)⟩, ⟨16, false, (136773663/488281250)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨14, false, (11157/15625)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨39, false, (166378259871/200000000000)⟩, ⟨37, false, (638932511301/1000000000000)⟩, ⟨13, false, (388163187/625000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨27, false, (96664053099/200000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (48313039103/200000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (47310590711/250000000000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨345, true, (5209/40000)⟩, ⟨289, true, (21725409067/100000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (385668721411/1000000000000)⟩, ⟨249, true, (360897385829/1000000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (83790298497/250000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (132098660901/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((132098660901/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (714057/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((714057/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (621061/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((621061/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (137972343171/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((137972343171/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (149753270057/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((149753270057/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (580177/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((580177/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (34791/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((34791/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (33366793147/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((33366793147/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (167941/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((167941/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (54007775941/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((54007775941/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (158647244267/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((158647244267/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (78079452157/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((78079452157/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (167941/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((167941/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (315403155941/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((315403155941/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (31049435903/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((31049435903/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (184883/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((184883/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (31049435903/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((31049435903/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (11157/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((11157/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (136773663/488281250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((136773663/488281250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (34974033119/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((34974033119/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (714057/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((714057/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (11157/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((11157/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (316416052003/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((316416052003/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (166378259871/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((166378259871/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (638932511301/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((638932511301/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (388163187/625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((388163187/625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (34791/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((34791/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (239570997483/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((239570997483/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (96664053099/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((96664053099/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (627919717221/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((627919717221/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (1229104953/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((1229104953/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (32059/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-32059/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (48313039103/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-48313039103/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (279133/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-279133/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (47310590711/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-47310590711/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (22531139619/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-22531139619/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (5209/40000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-5209/40000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (21725409067/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-21725409067/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (385668721411/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-385668721411/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (360897385829/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-360897385829/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (83790298497/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmmmpp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-83790298497/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.supportPent (7,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (8,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := earSupportTerms (1,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,2,3,5,8⟩
def clause : Clause := [[(-1,[23, 58]), (-1,[25, 38]), (1,[28, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 8 3 5 1 9
def clause : Clause := [[(1,[135, 289]), (-1,[159, 238]), (-1,[139, 258]), (-1,[359, 128])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 5 0 2 8 9
def clause : Clause := [[(-1,[28, 359]), (1,[289, 35]), (-1,[89, 235]), (-1,[29, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C74

namespace C75
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C75

namespace C76
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 6 9 0 2 5 8
def clause : Clause := [[(1,[25, 689]), (-1,[258, 69]), (-1,[58, 269]), (-1,[28, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel false (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (7,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 1 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (1,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel false (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [87, 82, 55], ⟨34, true, (187621/500000)⟩⟩, ⟨.polynomial 1, [90, 76, 89, 78, 24], ⟨15, true, (4351/40000)⟩⟩, ⟨.polynomial 2, [86, 75, 84, 80, 22], ⟨56, true, (5069/40000)⟩⟩, ⟨.polynomial 3, [69, 62, 68, 65, 12], ⟨246, true, (3633/20000)⟩⟩, ⟨.polynomial 4, [100, 55, 93, 71, 19], ⟨38, true, (98969/1000000)⟩⟩, ⟨.polynomial 5, [74, 59, 72, 61, 9], ⟨234, true, (8173/62500)⟩⟩, ⟨.polynomial 6, [76, 54, 75, 56, 12], ⟨239, true, (166983/1000000)⟩⟩, ⟨.polynomial 7, [6, 47, 88, 63, 28], ⟨347, true, (30559/250000)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (30559/250000)⟩, ⟨239, true, (166983/1000000)⟩, ⟨234, true, (8173/62500)⟩, ⟨38, true, (98969/1000000)⟩, ⟨246, true, (3633/20000)⟩, ⟨56, true, (5069/40000)⟩, ⟨15, true, (4351/40000)⟩, ⟨34, true, (187621/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [74, 47, 4, 48, 10], ⟨247, true, (131123/1000000)⟩⟩, ⟨.polynomial 9, [103, 61, 98, 72, 24], ⟨57, true, (122359/1000000)⟩⟩, ⟨.polynomial 10, [99, 46, 8, 60, 16], ⟨59, true, (109097/1000000)⟩⟩, ⟨.polynomial 11, [81, 47, 75, 61, 17], ⟨259, true, (153543/1000000)⟩⟩, ⟨.polynomial 12, [78, 48, 73, 57, 22], ⟨149, true, (8609/62500)⟩⟩, ⟨.polynomial 13, [8, 56, 91, 67, 33], ⟨358, true, (103277/1000000)⟩⟩, ⟨.polynomial 14, [48, 110, 73, 103, 2, 101, 37], ⟨256, true, (52573/500000)⟩⟩, ⟨.polynomial 15, [85, 96, 67, 110, 78, 14, 37], ⟨237, true, (137147/1000000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (137147/1000000)⟩, ⟨256, true, (52573/500000)⟩, ⟨358, true, (103277/1000000)⟩, ⟨149, true, (8609/62500)⟩, ⟨259, true, (153543/1000000)⟩, ⟨59, true, (109097/1000000)⟩, ⟨57, true, (122359/1000000)⟩, ⟨247, true, (131123/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [78, 95, 75, 99, 77, 98, 46], ⟨169, true, (61847/500000)⟩⟩, ⟨.polynomial 17, [100, 80, 57, 111, 98, 81, 30], ⟨17, true, (1113/8000)⟩⟩, ⟨.polynomial 18, [59, 81, 57, 82, 58, 3, 31], ⟨167, true, (56747/500000)⟩⟩, ⟨.polynomial 19, [72, 78, 55, 87, 69, 81, 22], ⟨256, true, (3919/31250)⟩⟩, ⟨.polynomial 20, [70, 111, 9, 4, 105, 83, 46], ⟨279, true, (71267/500000)⟩⟩, ⟨.polynomial 21, [108, 0, 95, 14, 107, 80, 48], ⟨367, true, (114229/1000000)⟩⟩, ⟨.polynomial 22, [104, 80, 95, 87, 102, 81, 49], ⟨468, true, (16637/100000)⟩⟩, ⟨.polynomial 23, [97, 81, 94, 82, 96, 2, 50], ⟨678, true, (61993/500000)⟩⟩]
def state2 : List Endpoint := [⟨678, true, (61993/500000)⟩, ⟨468, true, (16637/100000)⟩, ⟨367, true, (114229/1000000)⟩, ⟨279, true, (71267/500000)⟩, ⟨256, true, (3919/31250)⟩, ⟨167, true, (56747/500000)⟩, ⟨17, true, (1113/8000)⟩, ⟨169, true, (61847/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [90, 70, 11, 8, 85, 16, 35], ⟨137, true, (30107/200000)⟩⟩, ⟨.polynomial 25, [116, 12, 4, 108, 115, 65, 37], ⟨79, true, (4961/40000)⟩⟩, ⟨.polynomial 26, [92, 58, 13, 89, 87, 70, 37], ⟨157, true, (1323/10000)⟩⟩, ⟨.polynomial 27, [119, 109, 23], ⟨24, true, (7353/20000)⟩⟩, ⟨.polynomial 28, [115, 102, 6], ⟨37, true, (300229/1000000)⟩⟩, ⟨.polynomial 29, [110, 19, 73], ⟨45, true, (308359/1000000)⟩⟩, ⟨.polynomial 30, [111, 12, 70], ⟨14, true, (2601/8000)⟩⟩, ⟨.polynomial 31, [113, 104, 8], ⟨48, true, (35237/100000)⟩⟩]
def state3 : List Endpoint := [⟨48, true, (35237/100000)⟩, ⟨14, true, (2601/8000)⟩, ⟨45, true, (308359/1000000)⟩, ⟨37, true, (300229/1000000)⟩, ⟨24, true, (7353/20000)⟩, ⟨157, true, (1323/10000)⟩, ⟨79, true, (4961/40000)⟩, ⟨137, true, (30107/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨48, true, (35237/100000)⟩, ⟨14, true, (2601/8000)⟩, ⟨45, true, (308359/1000000)⟩, ⟨37, true, (300229/1000000)⟩, ⟨24, true, (7353/20000)⟩, ⟨157, true, (1323/10000)⟩, ⟨79, true, (4961/40000)⟩, ⟨137, true, (30107/200000)⟩, ⟨678, true, (61993/500000)⟩, ⟨279, true, (71267/500000)⟩, ⟨256, true, (3919/31250)⟩, ⟨167, true, (56747/500000)⟩, ⟨17, true, (1113/8000)⟩, ⟨169, true, (61847/500000)⟩, ⟨237, true, (137147/1000000)⟩, ⟨358, true, (103277/1000000)⟩, ⟨149, true, (8609/62500)⟩, ⟨259, true, (153543/1000000)⟩, ⟨59, true, (109097/1000000)⟩, ⟨57, true, (122359/1000000)⟩, ⟨247, true, (131123/1000000)⟩, ⟨347, true, (30559/250000)⟩, ⟨234, true, (8173/62500)⟩, ⟨38, true, (98969/1000000)⟩, ⟨56, true, (5069/40000)⟩, ⟨589, false, (132098660901/250000000000)⟩, ⟨148, false, (714057/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨359, false, (580177/1000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨134, false, (167941/200000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨123, false, (31049435903/50000000000)⟩, ⟨235, false, (184883/250000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨18, false, (11157/15625)⟩, ⟨16, false, (136773663/488281250)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨14, false, (11157/15625)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨37, false, (638932511301/1000000000000)⟩, ⟨13, false, (388163187/625000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨27, false, (96664053099/200000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨178, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨345, true, (5209/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 27, 29, 32, 33, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 84, 85, 86, 88, 89, 91, 92, 94, 95, 98, 99, 104, 105, 106, 107, 108, 110, 113, 114, 119, 120, 121, 122, 124, 125, 128] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [86, 6, 57], ⟨49, true, (12401/40000)⟩⟩, ⟨.polynomial 33, [83, 82, 9], ⟨78, true, (154993/500000)⟩⟩, ⟨.polynomial 34, [16, 79, 71], ⟨235, true, (323147/1000000)⟩⟩, ⟨.polynomial 35, [38, 23, 63], ⟨127, false, (307791/500000)⟩⟩, ⟨.polynomial 36, [24, 13, 61], ⟨249, true, (366657/1000000)⟩⟩, ⟨.polynomial 37, [81, 80, 16], ⟨127, true, (149747/500000)⟩⟩, ⟨.polynomial 38, [82, 80, 19], ⟨129, true, (154847/500000)⟩⟩, ⟨.polynomial 39, [28, 72, 64], ⟨349, true, (77059/250000)⟩⟩]
def state4 : List Endpoint := [⟨349, true, (77059/250000)⟩, ⟨129, true, (154847/500000)⟩, ⟨127, true, (149747/500000)⟩, ⟨249, true, (366657/1000000)⟩, ⟨127, false, (307791/500000)⟩, ⟨235, true, (323147/1000000)⟩, ⟨78, true, (154993/500000)⟩, ⟨49, true, (12401/40000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [68, 67, 19], ⟨146, true, (149747/500000)⟩⟩, ⟨.polynomial 41, [64, 63, 17], ⟨568, true, (154993/500000)⟩⟩, ⟨.polynomial 42, [8, 60], ⟨278, true, (163531/1000000)⟩⟩, ⟨.polynomial 43, [12, 56], ⟨15, true, (124001/1000000)⟩⟩, ⟨.polynomial 44, [5, 8], ⟨179, true, (61669/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [63, 88, 95, 105, 96, 6, 0], ⟨169, true, (140533/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [63, 88, 94, 106, 104, 11, 82], ⟨356, true, (368119/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [64, 89, 95, 107, 18, 29, 80], ⟨367, true, (141791/1000000)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (141791/1000000)⟩, ⟨356, true, (368119/1000000)⟩, ⟨169, true, (140533/1000000)⟩, ⟨179, true, (61669/500000)⟩, ⟨15, true, (124001/1000000)⟩, ⟨278, true, (163531/1000000)⟩, ⟨568, true, (154993/500000)⟩, ⟨146, true, (149747/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 1, 40, 104, 16, 87, 78], ⟨468, true, (101387/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [64, 84, 101, 105, 15, 83, 70], ⟨678, true, (31373/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [64, 2, 100, 106, 6, 88, 23], ⟨156, true, (94209/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [63, 79, 31, 105, 62, 59], ⟨78, false, (124211/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [64, 80, 32, 106, 24, 98], ⟨247, true, (4321/31250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [64, 4, 102, 108, 23, 106], ⟨56, true, (32637/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [65, 5, 103, 109, 70, 95, 37], ⟨356, false, (306401/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 13, 104, 1, 117, 20, 102], ⟨236, true, (117479/1000000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (117479/1000000)⟩, ⟨356, false, (306401/500000)⟩, ⟨56, true, (32637/250000)⟩, ⟨247, true, (4321/31250)⟩, ⟨78, false, (124211/200000)⟩, ⟨156, true, (94209/500000)⟩, ⟨678, true, (31373/250000)⟩, ⟨468, true, (101387/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 78, 22, 43, 118, 21, 103], ⟨237, true, (87297/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [62, 92, 101, 1, 42, 93, 81], ⟨569, true, (64961/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [62, 89, 103, 5, 117, 25, 44], ⟨79, true, (20471/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [63, 90, 104, 6, 101, 85, 1], ⟨679, true, (25703/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 88, 22, 7, 45, 89, 84], ⟨579, true, (19941/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [61, 15, 103, 105, 107, 24], ⟨246, true, (91321/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [62, 16, 104, 106, 52, 102, 22], ⟨346, true, (58951/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [63, 17, 105, 107, 66, 47], ⟨146, false, (131699/250000)⟩⟩]
def state7 : List Endpoint := [⟨146, false, (131699/250000)⟩, ⟨346, true, (58951/250000)⟩, ⟨246, true, (91321/500000)⟩, ⟨579, true, (19941/200000)⟩, ⟨679, true, (25703/200000)⟩, ⟨79, true, (20471/125000)⟩, ⟨569, true, (64961/500000)⟩, ⟨237, true, (87297/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨146, false, (131699/250000)⟩, ⟨346, true, (58951/250000)⟩, ⟨246, true, (91321/500000)⟩, ⟨579, true, (19941/200000)⟩, ⟨679, true, (25703/200000)⟩, ⟨79, true, (20471/125000)⟩, ⟨237, true, (87297/500000)⟩, ⟨236, true, (117479/1000000)⟩, ⟨356, false, (306401/500000)⟩, ⟨56, true, (32637/250000)⟩, ⟨78, false, (124211/200000)⟩, ⟨156, true, (94209/500000)⟩, ⟨678, true, (31373/250000)⟩, ⟨468, true, (101387/500000)⟩, ⟨367, true, (141791/1000000)⟩, ⟨169, true, (140533/1000000)⟩, ⟨15, true, (124001/1000000)⟩, ⟨278, true, (163531/1000000)⟩, ⟨146, true, (149747/500000)⟩, ⟨14, true, (2601/8000)⟩, ⟨157, true, (1323/10000)⟩, ⟨137, true, (30107/200000)⟩, ⟨256, true, (3919/31250)⟩, ⟨358, true, (103277/1000000)⟩, ⟨149, true, (8609/62500)⟩, ⟨347, true, (30559/250000)⟩, ⟨38, true, (98969/1000000)⟩, ⟨589, false, (132098660901/250000000000)⟩, ⟨148, false, (714057/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨359, false, (580177/1000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨134, false, (167941/200000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨235, false, (184883/250000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨18, false, (11157/15625)⟩, ⟨16, false, (136773663/488281250)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨37, false, (638932511301/1000000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨345, true, (5209/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 20, 21, 23, 33, 37, 39, 42, 47, 48, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 83, 84, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113, 114, 115, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [34, 15, 68, 69, 70, 20, 3], ⟨567, true, (100921/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [34, 56, 22, 26, 63, 57, 53], ⟨579, true, (71/625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [34, 55, 62, 27, 82, 21, 77], ⟨17, true, (151269/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [35, 56, 63, 28, 10, 5, 71], ⟨267, true, (108903/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [36, 57, 64, 29, 65, 22, 19], ⟨167, true, (130483/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 4, 19, 68, 86, 14], ⟨57, true, (26821/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 1, 60, 61, 72, 7], ⟨347, true, (141069/1000000)⟩⟩, ⟨.polynomial 45, [88, 37], ⟨39, true, (381993/1000000)⟩⟩]
def state8 : List Endpoint := [⟨39, true, (381993/1000000)⟩, ⟨347, true, (141069/1000000)⟩, ⟨57, true, (26821/200000)⟩, ⟨167, true, (130483/1000000)⟩, ⟨267, true, (108903/1000000)⟩, ⟨17, true, (151269/1000000)⟩, ⟨579, true, (71/625)⟩, ⟨567, true, (100921/1000000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [84, 35], ⟨89, true, (409841/1000000)⟩⟩, ⟨.polynomial 47, [80, 37], ⟨128, true, (77499/250000)⟩⟩, ⟨.polynomial 48, [81, 44], ⟨249, true, (201779/500000)⟩⟩, ⟨.polynomial 49, [94, 20, 33], ⟨25, true, (87239/250000)⟩⟩, ⟨.polynomial 50, [95, 86, 8], ⟨27, true, (294903/1000000)⟩⟩, ⟨.polynomial 51, [92, 87, 27], ⟨37, true, (327791/1000000)⟩⟩, ⟨.polynomial 52, [91, 8, 72], ⟨45, true, (64021/200000)⟩⟩, ⟨.polynomial 53, [92, 12, 70], ⟨14, true, (337269/1000000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (337269/1000000)⟩, ⟨45, true, (64021/200000)⟩, ⟨37, true, (327791/1000000)⟩, ⟨27, true, (294903/1000000)⟩, ⟨25, true, (87239/250000)⟩, ⟨249, true, (201779/500000)⟩, ⟨128, true, (77499/250000)⟩, ⟨89, true, (409841/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [94, 89, 29], ⟨48, true, (194387/500000)⟩⟩, ⟨.polynomial 55, [94, 22, 70], ⟨49, true, (43721/125000)⟩⟩, ⟨.polynomial 56, [92, 91, 30], ⟨78, true, (77873/250000)⟩⟩, ⟨.polynomial 57, [25, 89, 82], ⟨235, true, (180297/500000)⟩⟩, ⟨.polynomial 58, [27, 89, 81], ⟨123, true, (303479/1000000)⟩⟩, ⟨.polynomial 59, [43, 90, 32], ⟨125, true, (203413/500000)⟩⟩, ⟨.polynomial 60, [92, 39, 73], ⟨258, true, (349531/1000000)⟩⟩, ⟨.polynomial 61, [92, 91, 38], ⟨129, true, (326533/1000000)⟩⟩]
def state10 : List Endpoint := [⟨129, true, (326533/1000000)⟩, ⟨258, true, (349531/1000000)⟩, ⟨125, true, (203413/500000)⟩, ⟨123, true, (303479/1000000)⟩, ⟨235, true, (180297/500000)⟩, ⟨78, true, (77873/250000)⟩, ⟨49, true, (43721/125000)⟩, ⟨48, true, (194387/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 62, [17, 84, 77], ⟨349, true, (327069/1000000)⟩⟩, ⟨.polynomial 63, [88, 85, 23], ⟨359, true, (749/2500)⟩⟩, ⟨.polynomial 64, [81, 80, 21], ⟨146, true, (316483/1000000)⟩⟩, ⟨.polynomial 65, [81, 80, 31], ⟨469, true, (62903/200000)⟩⟩, ⟨.polynomial 66, [113, 104, 16, 54, 75], ⟨28, true, (14239/125000)⟩⟩, ⟨.polynomial 2, [14, 102, 107, 105, 73], ⟨56, true, (66039/500000)⟩⟩, ⟨.polynomial 3, [101, 98, 19, 99, 64], ⟨246, true, (47249/250000)⟩⟩, ⟨.polynomial 4, [116, 54, 112, 103, 70], ⟨38, true, (100261/1000000)⟩⟩]
def state11 : List Endpoint := [⟨38, true, (100261/1000000)⟩, ⟨246, true, (47249/250000)⟩, ⟨56, true, (66039/500000)⟩, ⟨28, true, (14239/125000)⟩, ⟨469, true, (62903/200000)⟩, ⟨146, true, (316483/1000000)⟩, ⟨359, true, (749/2500)⟩, ⟨349, true, (327069/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def kept12 : List Endpoint := [⟨38, true, (100261/1000000)⟩, ⟨246, true, (47249/250000)⟩, ⟨56, true, (66039/500000)⟩, ⟨28, true, (14239/125000)⟩, ⟨469, true, (62903/200000)⟩, ⟨146, true, (316483/1000000)⟩, ⟨359, true, (749/2500)⟩, ⟨349, true, (327069/1000000)⟩, ⟨129, true, (326533/1000000)⟩, ⟨258, true, (349531/1000000)⟩, ⟨125, true, (203413/500000)⟩, ⟨123, true, (303479/1000000)⟩, ⟨235, true, (180297/500000)⟩, ⟨78, true, (77873/250000)⟩, ⟨49, true, (43721/125000)⟩, ⟨48, true, (194387/500000)⟩, ⟨14, true, (337269/1000000)⟩, ⟨37, true, (327791/1000000)⟩, ⟨27, true, (294903/1000000)⟩, ⟨25, true, (87239/250000)⟩, ⟨128, true, (77499/250000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨39, true, (381993/1000000)⟩, ⟨347, true, (141069/1000000)⟩, ⟨579, true, (71/625)⟩, ⟨567, true, (100921/1000000)⟩, ⟨146, false, (131699/250000)⟩, ⟨237, true, (87297/500000)⟩, ⟨236, true, (117479/1000000)⟩, ⟨356, false, (306401/500000)⟩, ⟨78, false, (124211/200000)⟩, ⟨15, true, (124001/1000000)⟩, ⟨149, true, (8609/62500)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨134, false, (167941/200000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨235, false, (184883/250000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨18, false, (11157/15625)⟩, ⟨16, false, (136773663/488281250)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨37, false, (638932511301/1000000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨345, true, (5209/40000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked12 : references state11 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24, 25, 30, 31, 32, 38, 39, 40, 42, 48, 56, 61, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117] = some kept12 := by decide +kernel

def steps12 : List Step := [⟨.polynomial 8, [73, 57, 1, 58, 26], ⟨247, true, (155883/1000000)⟩⟩, ⟨.polynomial 10, [82, 56, 32, 7, 35], ⟨59, true, (58459/500000)⟩⟩, ⟨.polynomial 67, [83, 27, 4, 67, 31], ⟨57, true, (134337/1000000)⟩⟩, ⟨.polynomial 68, [14, 35, 11, 71, 43], ⟨139, true, (134411/500000)⟩⟩, ⟨.polynomial 12, [77, 59, 12, 66, 42], ⟨149, true, (2947/20000)⟩⟩, ⟨.polynomial 13, [5, 65, 82, 72, 52], ⟨358, true, (20689/200000)⟩⟩, ⟨.polynomial 16, [77, 20, 76, 22, 14, 85, 59], ⟨169, true, (37447/250000)⟩⟩, ⟨.polynomial 17, [23, 79, 65, 26, 85, 17, 48], ⟨17, true, (40287/250000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (40287/250000)⟩, ⟨169, true, (37447/250000)⟩, ⟨358, true, (20689/200000)⟩, ⟨149, true, (2947/20000)⟩, ⟨139, true, (134411/500000)⟩, ⟨57, true, (134337/1000000)⟩, ⟨59, true, (58459/500000)⟩, ⟨247, true, (155883/1000000)⟩] ++ kept12
theorem checked12 : replayWithCorners facts clauses kept12 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [87, 16, 12, 92, 22, 79, 48], ⟨69, true, (13717/125000)⟩⟩, ⟨.polynomial 19, [75, 79, 64, 37, 15, 80, 42], ⟨256, true, (26297/200000)⟩⟩, ⟨.polynomial 20, [16, 28, 8, 37, 32, 82, 60], ⟨279, true, (33179/200000)⟩⟩, ⟨.polynomial 70, [66, 85, 7, 20, 17, 31, 45], ⟨289, true, (112377/500000)⟩⟩, ⟨.polynomial 23, [88, 0, 25, 82, 87, 1, 63], ⟨678, true, (136283/1000000)⟩⟩, ⟨.polynomial 71, [16, 19, 34, 25, 95, 7, 63], ⟨289, true, (242333/1000000)⟩⟩, ⟨.polynomial 24, [87, 77, 9, 41, 22, 37, 53], ⟨137, true, (87303/500000)⟩⟩, ⟨.polynomial 26, [88, 39, 10, 87, 23, 76, 54], ⟨157, true, (31483/200000)⟩⟩]
def state13 : List Endpoint := [⟨157, true, (31483/200000)⟩, ⟨137, true, (87303/500000)⟩, ⟨289, true, (242333/1000000)⟩, ⟨678, true, (136283/1000000)⟩, ⟨289, true, (112377/500000)⟩, ⟨279, true, (33179/200000)⟩, ⟨256, true, (26297/200000)⟩, ⟨69, true, (13717/125000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [99, 7, 86], ⟨29, true, (36967/125000)⟩⟩, ⟨.polynomial 29, [95, 14, 78], ⟨45, true, (320337/1000000)⟩⟩, ⟨.polynomial 73, [97, 63, 44], ⟨14, false, (713909/1000000)⟩⟩, ⟨.polynomial 30, [97, 11, 77], ⟨14, true, (86787/250000)⟩⟩, ⟨.polynomial 33, [96, 95, 7], ⟨78, true, (322283/1000000)⟩⟩, ⟨.polynomial 36, [20, 10, 77], ⟨249, true, (207389/500000)⟩⟩, ⟨.polynomial 38, [93, 92, 15], ⟨129, true, (83947/250000)⟩⟩, ⟨.polynomial 41, [48, 77, 10], ⟨568, true, (82551/250000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (82551/250000)⟩, ⟨129, true, (83947/250000)⟩, ⟨249, true, (207389/500000)⟩, ⟨78, true, (322283/1000000)⟩, ⟨14, true, (86787/250000)⟩, ⟨14, false, (713909/1000000)⟩, ⟨45, true, (320337/1000000)⟩, ⟨29, true, (36967/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 74, [42, 54], ⟨28, true, (115869/1000000)⟩⟩, ⟨.polynomial 43, [5, 73], ⟨15, true, (331/2500)⟩⟩, ⟨.polynomial 75, [38, 67], ⟨234, true, (138243/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [78, 97, 18, 110, 108, 39, 33], ⟨356, true, (390121/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [79, 98, 19, 111, 45, 55, 91], ⟨367, true, (157259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 1, 31, 109, 44, 96, 89], ⟨468, true, (225663/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [79, 1, 106, 110, 4, 96, 14], ⟨156, true, (49507/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [80, 2, 107, 111, 29, 37, 55], ⟨569, true, (141489/1000000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (141489/1000000)⟩, ⟨156, true, (49507/250000)⟩, ⟨468, true, (225663/1000000)⟩, ⟨367, true, (157259/1000000)⟩, ⟨356, true, (390121/1000000)⟩, ⟨234, true, (138243/1000000)⟩, ⟨15, true, (331/2500)⟩, ⟨28, true, (115869/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [13, 90, 24, 110, 79, 76], ⟨78, false, (621037/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [80, 3, 108, 112, 15, 110], ⟨56, true, (33027/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [81, 4, 109, 113, 84, 103, 28], ⟨356, false, (30639/50000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [81, 11, 110, 1, 120, 47, 109], ⟨236, true, (60731/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [82, 90, 15, 33, 121, 48, 110], ⟨237, true, (95817/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [78, 98, 109, 36, 20, 51, 35], ⟨79, true, (17761/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [79, 99, 110, 37, 108, 42, 6], ⟨679, true, (3441/25000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [76, 32, 109, 110, 112, 17], ⟨246, true, (11933/62500)⟩⟩]
def state16 : List Endpoint := [⟨246, true, (11933/62500)⟩, ⟨679, true, (3441/25000)⟩, ⟨79, true, (17761/100000)⟩, ⟨237, true, (95817/500000)⟩, ⟨236, true, (60731/500000)⟩, ⟨356, false, (30639/50000)⟩, ⟨56, true, (33027/250000)⟩, ⟨78, false, (621037/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨246, true, (11933/62500)⟩, ⟨679, true, (3441/25000)⟩, ⟨79, true, (17761/100000)⟩, ⟨237, true, (95817/500000)⟩, ⟨236, true, (60731/500000)⟩, ⟨356, false, (30639/50000)⟩, ⟨56, true, (33027/250000)⟩, ⟨78, false, (621037/1000000)⟩, ⟨156, true, (49507/250000)⟩, ⟨468, true, (225663/1000000)⟩, ⟨367, true, (157259/1000000)⟩, ⟨234, true, (138243/1000000)⟩, ⟨15, true, (331/2500)⟩, ⟨28, true, (115869/1000000)⟩, ⟨129, true, (83947/250000)⟩, ⟨78, true, (322283/1000000)⟩, ⟨14, true, (86787/250000)⟩, ⟨29, true, (36967/125000)⟩, ⟨157, true, (31483/200000)⟩, ⟨137, true, (87303/500000)⟩, ⟨289, true, (242333/1000000)⟩, ⟨279, true, (33179/200000)⟩, ⟨256, true, (26297/200000)⟩, ⟨169, true, (37447/250000)⟩, ⟨358, true, (20689/200000)⟩, ⟨149, true, (2947/20000)⟩, ⟨146, true, (316483/1000000)⟩, ⟨359, true, (749/2500)⟩, ⟨349, true, (327069/1000000)⟩, ⟨123, true, (303479/1000000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨347, true, (141069/1000000)⟩, ⟨579, true, (71/625)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨134, false, (167941/200000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨235, false, (184883/250000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 17, 19, 20, 23, 24, 25, 26, 29, 30, 33, 34, 35, 45, 46, 47, 51, 61, 63, 64, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [37, 23, 66, 67, 11, 65, 28], ⟨346, true, (60987/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [38, 24, 67, 68, 41, 26], ⟨146, false, (262571/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [39, 25, 68, 69, 70, 20, 34], ⟨567, true, (107639/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [39, 58, 22, 34, 30, 59, 55], ⟨579, true, (115881/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [39, 57, 64, 35, 33, 73, 18], ⟨127, true, (364731/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [40, 58, 65, 36, 9, 5, 71], ⟨267, true, (110613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 59, 66, 37, 67, 32, 29], ⟨167, true, (136149/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 4, 17, 69, 84, 13], ⟨57, true, (28391/200000)⟩⟩]
def state17 : List Endpoint := [⟨57, true, (28391/200000)⟩, ⟨167, true, (136149/1000000)⟩, ⟨267, true, (110613/1000000)⟩, ⟨127, true, (364731/1000000)⟩, ⟨579, true, (115881/1000000)⟩, ⟨567, true, (107639/1000000)⟩, ⟨146, false, (262571/500000)⟩, ⟨346, true, (60987/250000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 62, 63, 77, 8], ⟨247, true, (39179/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 2, 63, 64, 74, 8], ⟨347, true, (28591/200000)⟩⟩, ⟨.polynomial 49, [88, 16, 32], ⟨25, true, (356593/1000000)⟩⟩, ⟨.polynomial 50, [89, 83, 5], ⟨27, true, (296613/1000000)⟩⟩, ⟨.polynomial 51, [88, 84, 22], ⟨37, true, (343259/1000000)⟩⟩, ⟨.polynomial 52, [87, 5, 71], ⟨45, true, (65591/200000)⟩⟩, ⟨.polynomial 54, [89, 85, 23], ⟨48, true, (411663/1000000)⟩⟩, ⟨.polynomial 55, [89, 17, 68], ⟨49, true, (36361/100000)⟩⟩]
def state18 : List Endpoint := [⟨49, true, (36361/100000)⟩, ⟨48, true, (411663/1000000)⟩, ⟨45, true, (65591/200000)⟩, ⟨37, true, (343259/1000000)⟩, ⟨27, true, (296613/1000000)⟩, ⟨25, true, (356593/1000000)⟩, ⟨347, true, (28591/200000)⟩, ⟨247, true, (39179/250000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 57, [19, 84, 78], ⟨235, true, (188817/500000)⟩⟩, ⟨.polynomial 58, [21, 84, 78], ⟨123, true, (153731/500000)⟩⟩, ⟨.polynomial 76, [9, 39, 71], ⟨249, true, (415611/1000000)⟩⟩, ⟨.polynomial 59, [41, 86, 27], ⟨125, true, (422513/1000000)⟩⟩, ⟨.polynomial 62, [10, 80, 73], ⟨349, true, (65791/200000)⟩⟩, ⟨.polynomial 63, [83, 81, 17], ⟨359, true, (301881/1000000)⟩⟩, ⟨.polynomial 64, [77, 76, 15], ⟨146, true, (322149/1000000)⟩⟩, ⟨.polynomial 65, [77, 76, 24], ⟨469, true, (8091/25000)⟩⟩]
def state19 : List Endpoint := [⟨469, true, (8091/25000)⟩, ⟨146, true, (322149/1000000)⟩, ⟨359, true, (301881/1000000)⟩, ⟨349, true, (65791/200000)⟩, ⟨125, true, (422513/1000000)⟩, ⟨249, true, (415611/1000000)⟩, ⟨123, true, (153731/500000)⟩, ⟨235, true, (188817/500000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 2, [10, 95, 99, 97, 69], ⟨56, true, (133101/1000000)⟩⟩, ⟨.polynomial 3, [94, 91, 6, 92, 62], ⟨246, true, (5971/31250)⟩⟩, ⟨.polynomial 4, [106, 50, 103, 96, 68], ⟨38, true, (50141/500000)⟩⟩, ⟨.polynomial 8, [96, 81, 1, 82, 25], ⟨247, true, (156741/1000000)⟩⟩, ⟨.polynomial 10, [105, 80, 40, 6, 62], ⟨59, true, (60079/500000)⟩⟩, ⟨.polynomial 67, [106, 26, 4, 91, 34], ⟨57, true, (71053/500000)⟩⟩, ⟨.polynomial 68, [12, 55, 44, 95, 70], ⟨139, true, (279201/1000000)⟩⟩, ⟨.polynomial 12, [100, 83, 45, 90, 69], ⟨149, true, (7461/50000)⟩⟩]
def state20 : List Endpoint := [⟨149, true, (7461/50000)⟩, ⟨139, true, (279201/1000000)⟩, ⟨57, true, (71053/500000)⟩, ⟨59, true, (60079/500000)⟩, ⟨247, true, (156741/1000000)⟩, ⟨38, true, (50141/500000)⟩, ⟨246, true, (5971/31250)⟩, ⟨56, true, (133101/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 13, [5, 89, 105, 96, 77], ⟨358, true, (12931/125000)⟩⟩, ⟨.polynomial 16, [100, 17, 99, 49, 47, 108, 83], ⟨169, true, (154661/1000000)⟩⟩, ⟨.polynomial 17, [50, 102, 89, 23, 108, 14, 75], ⟨17, true, (41511/250000)⟩⟩, ⟨.polynomial 69, [110, 49, 11, 114, 19, 102, 75], ⟨69, true, (14163/125000)⟩⟩, ⟨.polynomial 19, [99, 102, 88, 40, 14, 103, 69], ⟨256, true, (13233/100000)⟩⟩, ⟨.polynomial 77, [89, 40, 6, 105, 15, 32, 71], ⟨279, true, (88467/500000)⟩⟩, ⟨.polynomial 23, [110, 58, 53, 104, 109, 0, 86], ⟨678, true, (35983/250000)⟩⟩, ⟨.polynomial 71, [52, 17, 69, 22, 56, 6, 86], ⟨289, true, (63333/250000)⟩⟩]
def state21 : List Endpoint := [⟨289, true, (63333/250000)⟩, ⟨678, true, (35983/250000)⟩, ⟨279, true, (88467/500000)⟩, ⟨256, true, (13233/100000)⟩, ⟨69, true, (14163/125000)⟩, ⟨17, true, (41511/250000)⟩, ⟨169, true, (154661/1000000)⟩, ⟨358, true, (12931/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨289, true, (63333/250000)⟩, ⟨678, true, (35983/250000)⟩, ⟨279, true, (88467/500000)⟩, ⟨256, true, (13233/100000)⟩, ⟨69, true, (14163/125000)⟩, ⟨17, true, (41511/250000)⟩, ⟨169, true, (154661/1000000)⟩, ⟨358, true, (12931/125000)⟩, ⟨149, true, (7461/50000)⟩, ⟨57, true, (71053/500000)⟩, ⟨59, true, (60079/500000)⟩, ⟨247, true, (156741/1000000)⟩, ⟨38, true, (50141/500000)⟩, ⟨56, true, (133101/1000000)⟩, ⟨469, true, (8091/25000)⟩, ⟨146, true, (322149/1000000)⟩, ⟨359, true, (301881/1000000)⟩, ⟨349, true, (65791/200000)⟩, ⟨123, true, (153731/500000)⟩, ⟨235, true, (188817/500000)⟩, ⟨49, true, (36361/100000)⟩, ⟨48, true, (411663/1000000)⟩, ⟨37, true, (343259/1000000)⟩, ⟨27, true, (296613/1000000)⟩, ⟨347, true, (28591/200000)⟩, ⟨579, true, (115881/1000000)⟩, ⟨567, true, (107639/1000000)⟩, ⟨237, true, (95817/500000)⟩, ⟨356, false, (30639/50000)⟩, ⟨78, false, (621037/1000000)⟩, ⟨129, true, (83947/250000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨134, false, (167941/200000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨235, false, (184883/250000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 30, 36, 37, 43, 45, 47, 54, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 24, [68, 59, 8, 27, 30, 24, 38], ⟨137, true, (45191/250000)⟩⟩, ⟨.polynomial 26, [69, 26, 9, 68, 31, 58, 39], ⟨157, true, (2512/15625)⟩⟩, ⟨.polynomial 72, [79, 6, 67], ⟨29, true, (37413/125000)⟩⟩, ⟨.polynomial 78, [49, 12, 64], ⟨37, false, (634669/1000000)⟩⟩, ⟨.polynomial 29, [77, 13, 61], ⟨45, true, (164053/500000)⟩⟩, ⟨.polynomial 30, [78, 10, 59], ⟨14, true, (88011/250000)⟩⟩, ⟨.polynomial 33, [77, 76, 7], ⟨78, true, (82483/250000)⟩⟩, ⟨.polynomial 36, [18, 9, 59], ⟨249, true, (17067/40000)⟩⟩]
def state22 : List Endpoint := [⟨249, true, (17067/40000)⟩, ⟨78, true, (82483/250000)⟩, ⟨14, true, (88011/250000)⟩, ⟨45, true, (164053/500000)⟩, ⟨37, false, (634669/1000000)⟩, ⟨29, true, (37413/125000)⟩, ⟨157, true, (2512/15625)⟩, ⟨137, true, (45191/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 38, [74, 73, 14], ⟨129, true, (340661/1000000)⟩⟩, ⟨.polynomial 41, [35, 59, 10], ⟨568, true, (344571/1000000)⟩⟩, ⟨.polynomial 74, [33, 39], ⟨28, true, (58273/500000)⟩⟩, ⟨.polynomial 43, [5, 56], ⟨15, true, (33567/250000)⟩⟩, ⟨.polynomial 75, [31, 52], ⟨234, true, (5791/40000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [60, 78, 17, 90, 89, 32, 29], ⟨356, true, (395903/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [61, 79, 18, 91, 36, 41, 73], ⟨367, true, (82449/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [61, 1, 28, 90, 27, 58], ⟨68, false, (163609/500000)⟩⟩]
def state23 : List Endpoint := [⟨68, false, (163609/500000)⟩, ⟨367, true, (82449/500000)⟩, ⟨356, true, (395903/1000000)⟩, ⟨234, true, (5791/40000)⟩, ⟨15, true, (33567/250000)⟩, ⟨28, true, (58273/500000)⟩, ⟨568, true, (344571/1000000)⟩, ⟨129, true, (340661/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 2, 29, 91, 37, 79, 72], ⟨468, true, (7439/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [13, 2, 88, 92, 5, 79, 15], ⟨156, true, (5007/25000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [14, 3, 89, 93, 28, 34, 43], ⟨569, true, (144247/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [63, 2, 89, 93, 14, 91], ⟨56, true, (416/3125)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [63, 10, 90, 0, 99, 39, 89], ⟨236, true, (61637/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [64, 71, 14, 30, 100, 40, 90], ⟨237, true, (40081/200000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [62, 79, 89, 33, 19, 42, 32], ⟨79, true, (182461/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [63, 80, 90, 34, 88, 37, 4], ⟨679, true, (139737/1000000)⟩⟩]
def state24 : List Endpoint := [⟨679, true, (139737/1000000)⟩, ⟨79, true, (182461/1000000)⟩, ⟨237, true, (40081/200000)⟩, ⟨236, true, (61637/500000)⟩, ⟨56, true, (416/3125)⟩, ⟨569, true, (144247/1000000)⟩, ⟨156, true, (5007/25000)⟩, ⟨468, true, (7439/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [60, 30, 89, 90, 92, 16], ⟨246, true, (192977/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [61, 31, 90, 91, 12, 89, 42], ⟨346, true, (49711/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [62, 32, 91, 92, 65, 34], ⟨146, false, (26241/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [63, 33, 92, 93, 94, 25, 52], ⟨567, true, (108609/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [63, 82, 27, 52, 44, 83, 79], ⟨579, true, (58067/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [63, 81, 88, 53, 47, 97, 20], ⟨127, true, (368441/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [64, 82, 89, 54, 9, 5, 95], ⟨267, true, (111151/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [65, 83, 90, 55, 91, 46, 37], ⟨167, true, (138143/1000000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (138143/1000000)⟩, ⟨267, true, (111151/1000000)⟩, ⟨127, true, (368441/1000000)⟩, ⟨579, true, (58067/500000)⟩, ⟨567, true, (108609/1000000)⟩, ⟨146, false, (26241/50000)⟩, ⟨346, true, (49711/200000)⟩, ⟨246, true, (192977/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨167, true, (138143/1000000)⟩, ⟨267, true, (111151/1000000)⟩, ⟨127, true, (368441/1000000)⟩, ⟨579, true, (58067/500000)⟩, ⟨567, true, (108609/1000000)⟩, ⟨146, false, (26241/50000)⟩, ⟨346, true, (49711/200000)⟩, ⟨246, true, (192977/1000000)⟩, ⟨679, true, (139737/1000000)⟩, ⟨79, true, (182461/1000000)⟩, ⟨237, true, (40081/200000)⟩, ⟨236, true, (61637/500000)⟩, ⟨56, true, (416/3125)⟩, ⟨156, true, (5007/25000)⟩, ⟨468, true, (7439/31250)⟩, ⟨68, false, (163609/500000)⟩, ⟨367, true, (82449/500000)⟩, ⟨15, true, (33567/250000)⟩, ⟨28, true, (58273/500000)⟩, ⟨129, true, (340661/1000000)⟩, ⟨78, true, (82483/250000)⟩, ⟨14, true, (88011/250000)⟩, ⟨29, true, (37413/125000)⟩, ⟨289, true, (63333/250000)⟩, ⟨279, true, (88467/500000)⟩, ⟨256, true, (13233/100000)⟩, ⟨358, true, (12931/125000)⟩, ⟨149, true, (7461/50000)⟩, ⟨38, true, (50141/500000)⟩, ⟨356, false, (30639/50000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨134, false, (167941/200000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨235, false, (184883/250000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 20, 21, 23, 25, 26, 29, 32, 34, 35, 39, 40, 44, 60, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [29, 4, 16, 60, 75, 12], ⟨57, true, (143207/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [30, 5, 17, 61, 29, 43, 16], ⟨78, false, (618571/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 2, 54, 55, 69, 9], ⟨247, true, (6287/40000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 3, 55, 56, 66, 9], ⟨347, true, (143859/1000000)⟩⟩, ⟨.polynomial 49, [80, 16, 29], ⟨25, true, (7169/20000)⟩⟩, ⟨.polynomial 50, [81, 75, 6], ⟨27, true, (297151/1000000)⟩⟩, ⟨.polynomial 51, [80, 76, 22], ⟨37, true, (175449/500000)⟩⟩, ⟨.polynomial 52, [79, 6, 63], ⟨45, true, (329207/1000000)⟩⟩]
def state26 : List Endpoint := [⟨45, true, (329207/1000000)⟩, ⟨37, true, (175449/500000)⟩, ⟨27, true, (297151/1000000)⟩, ⟨25, true, (7169/20000)⟩, ⟨347, true, (143859/1000000)⟩, ⟨247, true, (6287/40000)⟩, ⟨78, false, (618571/1000000)⟩, ⟨57, true, (143207/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 54, [81, 77, 22], ⟨48, true, (26503/62500)⟩⟩, ⟨.polynomial 55, [81, 18, 60], ⟨49, true, (368461/1000000)⟩⟩, ⟨.polynomial 57, [20, 76, 70], ⟨235, true, (77281/200000)⟩⟩, ⟨.polynomial 58, [22, 76, 70], ⟨123, true, (154637/500000)⟩⟩, ⟨.polynomial 76, [9, 36, 63], ⟨249, true, (427109/1000000)⟩⟩, ⟨.polynomial 59, [38, 78, 26], ⟨125, true, (42561/100000)⟩⟩, ⟨.polynomial 62, [10, 72, 65], ⟨349, true, (329859/1000000)⟩⟩, ⟨.polynomial 63, [75, 73, 18], ⟨359, true, (151067/500000)⟩⟩]
def state27 : List Endpoint := [⟨359, true, (151067/500000)⟩, ⟨349, true, (329859/1000000)⟩, ⟨125, true, (42561/100000)⟩, ⟨249, true, (427109/1000000)⟩, ⟨123, true, (154637/500000)⟩, ⟨235, true, (77281/200000)⟩, ⟨49, true, (368461/1000000)⟩, ⟨48, true, (26503/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 64, [69, 68, 16], ⟨146, true, (324143/1000000)⟩⟩, ⟨.polynomial 65, [69, 68, 25], ⟨469, true, (325737/1000000)⟩⟩, ⟨.polynomial 2, [10, 87, 91, 89, 61], ⟨56, true, (8329/62500)⟩⟩, ⟨.polynomial 3, [86, 83, 6, 84, 54], ⟨246, true, (48263/250000)⟩⟩, ⟨.polynomial 4, [98, 46, 95, 88, 60], ⟨38, true, (100283/1000000)⟩⟩, ⟨.polynomial 8, [88, 73, 1, 74, 26], ⟨247, true, (39297/250000)⟩⟩, ⟨.polynomial 10, [97, 72, 39, 6, 54], ⟨59, true, (60423/500000)⟩⟩, ⟨.polynomial 67, [98, 27, 4, 83, 52], ⟨57, true, (143229/1000000)⟩⟩]
def state28 : List Endpoint := [⟨57, true, (143229/1000000)⟩, ⟨59, true, (60423/500000)⟩, ⟨247, true, (39297/250000)⟩, ⟨38, true, (100283/1000000)⟩, ⟨246, true, (48263/250000)⟩, ⟨56, true, (8329/62500)⟩, ⟨469, true, (325737/1000000)⟩, ⟨146, true, (324143/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 68, [12, 51, 43, 87, 62], ⟨139, true, (70869/250000)⟩⟩, ⟨.polynomial 12, [92, 75, 44, 82, 61], ⟨149, true, (30041/200000)⟩⟩, ⟨.polynomial 16, [91, 16, 90, 47, 45, 99, 74], ⟨169, true, (78411/500000)⟩⟩, ⟨.polynomial 17, [48, 93, 80, 22, 99, 13, 66], ⟨17, true, (20937/125000)⟩⟩, ⟨.polynomial 69, [101, 47, 10, 105, 18, 93, 66], ⟨69, true, (114613/1000000)⟩⟩, ⟨.polynomial 19, [90, 93, 79, 40, 13, 94, 60], ⟨256, true, (2072/15625)⟩⟩, ⟨.polynomial 77, [80, 40, 5, 96, 14, 32, 62], ⟨279, true, (44931/250000)⟩⟩, ⟨.polynomial 23, [101, 54, 51, 95, 100, 0, 77], ⟨678, true, (148093/1000000)⟩⟩]
def state29 : List Endpoint := [⟨678, true, (148093/1000000)⟩, ⟨279, true, (44931/250000)⟩, ⟨256, true, (2072/15625)⟩, ⟨69, true, (114613/1000000)⟩, ⟨17, true, (20937/125000)⟩, ⟨169, true, (78411/500000)⟩, ⟨149, true, (30041/200000)⟩, ⟨139, true, (70869/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 71, [50, 16, 62, 21, 54, 58, 77], ⟨289, true, (129079/500000)⟩⟩, ⟨.polynomial 24, [100, 91, 7, 43, 52, 29, 70], ⟨137, true, (9199/50000)⟩⟩, ⟨.polynomial 26, [101, 37, 8, 100, 53, 90, 71], ⟨157, true, (161691/1000000)⟩⟩, ⟨.polynomial 72, [111, 6, 99], ⟨29, true, (300613/1000000)⟩⟩, ⟨.polynomial 78, [81, 12, 96], ⟨37, false, (316773/500000)⟩⟩, ⟨.polynomial 29, [109, 13, 93], ⟨45, true, (329229/1000000)⟩⟩, ⟨.polynomial 30, [110, 10, 91], ⟨14, true, (44187/125000)⟩⟩, ⟨.polynomial 33, [109, 108, 7], ⟨78, true, (334093/1000000)⟩⟩]
def state30 : List Endpoint := [⟨78, true, (334093/1000000)⟩, ⟨14, true, (44187/125000)⟩, ⟨45, true, (329229/1000000)⟩, ⟨37, false, (316773/500000)⟩, ⟨29, true, (300613/1000000)⟩, ⟨157, true, (161691/1000000)⟩, ⟨137, true, (9199/50000)⟩, ⟨289, true, (129079/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨78, true, (334093/1000000)⟩, ⟨14, true, (44187/125000)⟩, ⟨45, true, (329229/1000000)⟩, ⟨37, false, (316773/500000)⟩, ⟨29, true, (300613/1000000)⟩, ⟨157, true, (161691/1000000)⟩, ⟨137, true, (9199/50000)⟩, ⟨289, true, (129079/500000)⟩, ⟨678, true, (148093/1000000)⟩, ⟨279, true, (44931/250000)⟩, ⟨256, true, (2072/15625)⟩, ⟨69, true, (114613/1000000)⟩, ⟨169, true, (78411/500000)⟩, ⟨149, true, (30041/200000)⟩, ⟨57, true, (143229/1000000)⟩, ⟨59, true, (60423/500000)⟩, ⟨247, true, (39297/250000)⟩, ⟨38, true, (100283/1000000)⟩, ⟨56, true, (8329/62500)⟩, ⟨469, true, (325737/1000000)⟩, ⟨146, true, (324143/1000000)⟩, ⟨359, true, (151067/500000)⟩, ⟨349, true, (329859/1000000)⟩, ⟨123, true, (154637/500000)⟩, ⟨235, true, (77281/200000)⟩, ⟨49, true, (368461/1000000)⟩, ⟨48, true, (26503/62500)⟩, ⟨37, true, (175449/500000)⟩, ⟨27, true, (297151/1000000)⟩, ⟨347, true, (143859/1000000)⟩, ⟨78, false, (618571/1000000)⟩, ⟨579, true, (58067/500000)⟩, ⟨567, true, (108609/1000000)⟩, ⟨237, true, (40081/200000)⟩, ⟨358, true, (12931/125000)⟩, ⟨356, false, (30639/50000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨134, false, (167941/200000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23, 24, 25, 28, 29, 30, 31, 33, 34, 36, 38, 43, 44, 50, 66, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 36, [16, 9, 56], ⟨249, true, (53739/125000)⟩⟩, ⟨.polynomial 38, [71, 70, 13], ⟨129, true, (171411/500000)⟩⟩, ⟨.polynomial 41, [34, 56, 10], ⟨568, true, (174851/500000)⟩⟩, ⟨.polynomial 74, [31, 33], ⟨28, true, (58737/500000)⟩⟩, ⟨.polynomial 43, [5, 53], ⟨15, true, (134821/1000000)⟩⟩, ⟨.polynomial 75, [29, 50], ⟨234, true, (74069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [57, 75, 17, 87, 86, 30, 27], ⟨356, true, (24897/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [58, 76, 18, 88, 34, 40, 70], ⟨367, true, (42187/250000)⟩⟩]
def state31 : List Endpoint := [⟨367, true, (42187/250000)⟩, ⟨356, true, (24897/62500)⟩, ⟨234, true, (74069/500000)⟩, ⟨15, true, (134821/1000000)⟩, ⟨28, true, (58737/500000)⟩, ⟨568, true, (174851/500000)⟩, ⟨129, true, (171411/500000)⟩, ⟨249, true, (53739/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [58, 1, 26, 87, 25, 55], ⟨68, false, (162287/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 2, 27, 88, 35, 76, 69], ⟨468, true, (122309/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [13, 2, 85, 89, 5, 76, 15], ⟨156, true, (50231/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [14, 3, 86, 90, 26, 32, 42], ⟨569, true, (36173/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [60, 2, 86, 90, 14, 88], ⟨56, true, (133267/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [60, 10, 87, 0, 96, 37, 86], ⟨236, true, (124207/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 68, 14, 28, 97, 38, 87], ⟨237, true, (205111/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [60, 76, 86, 31, 19, 40, 30], ⟨79, true, (36771/200000)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (36771/200000)⟩, ⟨237, true, (205111/1000000)⟩, ⟨236, true, (124207/1000000)⟩, ⟨56, true, (133267/1000000)⟩, ⟨569, true, (36173/250000)⟩, ⟨156, true, (50231/250000)⟩, ⟨468, true, (122309/500000)⟩, ⟨68, false, (162287/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [61, 77, 87, 32, 85, 35, 4], ⟨679, true, (140193/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [58, 29, 86, 87, 89, 16], ⟨246, true, (96767/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [59, 30, 87, 88, 12, 86, 40], ⟨346, true, (62729/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [60, 31, 88, 89, 63, 32], ⟨146, false, (524651/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [61, 32, 89, 90, 91, 25, 51], ⟨567, true, (27203/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [61, 79, 27, 50, 42, 80, 76], ⟨579, true, (58081/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [61, 78, 85, 51, 45, 94, 20], ⟨127, true, (370121/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [62, 79, 86, 52, 9, 5, 92], ⟨267, true, (111359/1000000)⟩⟩]
def state33 : List Endpoint := [⟨267, true, (111359/1000000)⟩, ⟨127, true, (370121/1000000)⟩, ⟨579, true, (58081/500000)⟩, ⟨567, true, (27203/250000)⟩, ⟨146, false, (524651/1000000)⟩, ⟨346, true, (62729/250000)⟩, ⟨246, true, (96767/500000)⟩, ⟨679, true, (140193/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [63, 80, 87, 53, 88, 44, 36], ⟨167, true, (13897/100000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [60, 4, 17, 90, 105, 12], ⟨57, true, (143459/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [61, 5, 18, 91, 43, 73, 17], ⟨78, false, (308923/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 2, 84, 85, 99, 9], ⟨247, true, (39331/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 3, 85, 86, 96, 9], ⟨347, true, (36081/250000)⟩⟩, ⟨.polynomial 49, [110, 16, 39], ⟨25, true, (2871/8000)⟩⟩, ⟨.polynomial 50, [111, 105, 6], ⟨27, true, (297359/1000000)⟩⟩, ⟨.polynomial 51, [110, 106, 23], ⟨37, true, (88687/250000)⟩⟩]
def state34 : List Endpoint := [⟨37, true, (88687/250000)⟩, ⟨27, true, (297359/1000000)⟩, ⟨25, true, (2871/8000)⟩, ⟨347, true, (36081/250000)⟩, ⟨247, true, (39331/250000)⟩, ⟨78, false, (308923/500000)⟩, ⟨57, true, (143459/1000000)⟩, ⟨167, true, (13897/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨37, true, (88687/250000)⟩, ⟨27, true, (297359/1000000)⟩, ⟨25, true, (2871/8000)⟩, ⟨347, true, (36081/250000)⟩, ⟨247, true, (39331/250000)⟩, ⟨78, false, (308923/500000)⟩, ⟨57, true, (143459/1000000)⟩, ⟨167, true, (13897/100000)⟩, ⟨127, true, (370121/1000000)⟩, ⟨579, true, (58081/500000)⟩, ⟨567, true, (27203/250000)⟩, ⟨146, false, (524651/1000000)⟩, ⟨679, true, (140193/1000000)⟩, ⟨79, true, (36771/200000)⟩, ⟨237, true, (205111/1000000)⟩, ⟨236, true, (124207/1000000)⟩, ⟨156, true, (50231/250000)⟩, ⟨468, true, (122309/500000)⟩, ⟨15, true, (134821/1000000)⟩, ⟨28, true, (58737/500000)⟩, ⟨129, true, (171411/500000)⟩, ⟨78, true, (334093/1000000)⟩, ⟨14, true, (44187/125000)⟩, ⟨29, true, (300613/1000000)⟩, ⟨289, true, (129079/500000)⟩, ⟨279, true, (44931/250000)⟩, ⟨256, true, (2072/15625)⟩, ⟨149, true, (30041/200000)⟩, ⟨38, true, (100283/1000000)⟩, ⟨358, true, (12931/125000)⟩, ⟨356, false, (30639/50000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨134, false, (167941/200000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 21, 22, 27, 28, 30, 32, 33, 36, 39, 41, 42, 45, 49, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 52, [72, 6, 56], ⟨45, true, (329459/1000000)⟩⟩, ⟨.polynomial 54, [74, 70, 18], ⟨48, true, (215309/500000)⟩⟩, ⟨.polynomial 55, [74, 15, 53], ⟨49, true, (73971/200000)⟩⟩, ⟨.polynomial 57, [17, 69, 63], ⟨235, true, (391111/1000000)⟩⟩, ⟨.polynomial 58, [19, 69, 63], ⟨123, true, (310207/1000000)⟩⟩, ⟨.polynomial 76, [9, 30, 56], ⟨249, true, (13439/31250)⟩⟩, ⟨.polynomial 59, [32, 71, 22], ⟨125, true, (106633/250000)⟩⟩, ⟨.polynomial 62, [10, 65, 58], ⟨349, true, (82581/250000)⟩⟩]
def state35 : List Endpoint := [⟨349, true, (82581/250000)⟩, ⟨125, true, (106633/250000)⟩, ⟨249, true, (13439/31250)⟩, ⟨123, true, (310207/1000000)⟩, ⟨235, true, (391111/1000000)⟩, ⟨49, true, (73971/200000)⟩, ⟨48, true, (215309/500000)⟩, ⟨45, true, (329459/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 63, [68, 66, 17], ⟨359, true, (151081/500000)⟩⟩, ⟨.polynomial 64, [62, 61, 16], ⟨146, true, (32497/100000)⟩⟩, ⟨.polynomial 65, [62, 61, 22], ⟨469, true, (326193/1000000)⟩⟩, ⟨.polynomial 2, [10, 80, 84, 82, 54], ⟨56, true, (133297/1000000)⟩⟩, ⟨.polynomial 3, [79, 76, 6, 77, 48], ⟨246, true, (96779/500000)⟩⟩, ⟨.polynomial 8, [80, 65, 0, 66, 24], ⟨247, true, (157329/1000000)⟩⟩, ⟨.polynomial 10, [89, 64, 32, 5, 47], ⟨59, true, (60521/500000)⟩⟩, ⟨.polynomial 67, [90, 25, 3, 75, 45], ⟨57, true, (17933/125000)⟩⟩]
def state36 : List Endpoint := [⟨57, true, (17933/125000)⟩, ⟨59, true, (60521/500000)⟩, ⟨247, true, (157329/1000000)⟩, ⟨246, true, (96779/500000)⟩, ⟨56, true, (133297/1000000)⟩, ⟨469, true, (326193/1000000)⟩, ⟨146, true, (32497/100000)⟩, ⟨359, true, (151081/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 68, [11, 43, 36, 79, 55], ⟨139, true, (17841/62500)⟩⟩, ⟨.polynomial 12, [84, 67, 37, 74, 54], ⟨149, true, (150641/1000000)⟩⟩, ⟨.polynomial 16, [83, 15, 82, 40, 38, 91, 66], ⟨169, true, (78781/500000)⟩⟩, ⟨.polynomial 17, [41, 85, 72, 21, 91, 12, 59], ⟨17, true, (41977/250000)⟩⟩, ⟨.polynomial 69, [93, 40, 9, 97, 17, 85, 59], ⟨69, true, (57529/500000)⟩⟩, ⟨.polynomial 19, [82, 85, 71, 36, 12, 86, 53], ⟨256, true, (66369/500000)⟩⟩, ⟨.polynomial 77, [72, 36, 5, 88, 13, 30, 55], ⟨279, true, (90517/500000)⟩⟩, ⟨.polynomial 23, [93, 47, 44, 87, 92, 0, 69], ⟨678, true, (37523/250000)⟩⟩]
def state37 : List Endpoint := [⟨678, true, (37523/250000)⟩, ⟨279, true, (90517/500000)⟩, ⟨256, true, (66369/500000)⟩, ⟨69, true, (57529/500000)⟩, ⟨17, true, (41977/250000)⟩, ⟨169, true, (78781/500000)⟩, ⟨149, true, (150641/1000000)⟩, ⟨139, true, (17841/62500)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 71, [43, 15, 55, 20, 47, 53, 69], ⟨289, true, (260857/1000000)⟩⟩, ⟨.polynomial 24, [92, 83, 7, 39, 45, 28, 63], ⟨137, true, (92801/500000)⟩⟩, ⟨.polynomial 26, [93, 35, 8, 92, 46, 82, 64], ⟨157, true, (6481/40000)⟩⟩, ⟨.polynomial 79, [103, 15, 5], ⟨25, true, (71807/200000)⟩⟩, ⟨.polynomial 72, [104, 7, 92], ⟨29, true, (150529/500000)⟩⟩, ⟨.polynomial 78, [74, 13, 89], ⟨37, false, (633311/1000000)⟩⟩, ⟨.polynomial 30, [102, 10, 83], ⟨14, true, (88477/250000)⟩⟩, ⟨.polynomial 33, [101, 100, 7], ⟨78, true, (84023/250000)⟩⟩]
def state38 : List Endpoint := [⟨78, true, (84023/250000)⟩, ⟨14, true, (88477/250000)⟩, ⟨37, false, (633311/1000000)⟩, ⟨29, true, (150529/500000)⟩, ⟨25, true, (71807/200000)⟩, ⟨157, true, (6481/40000)⟩, ⟨137, true, (92801/500000)⟩, ⟨289, true, (260857/1000000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 36, [18, 9, 83], ⟨249, true, (431363/1000000)⟩⟩, ⟨.polynomial 38, [98, 97, 14], ⟨129, true, (171781/500000)⟩⟩, ⟨.polynomial 41, [44, 83, 10], ⟨568, true, (10997/31250)⟩⟩, ⟨.polynomial 74, [36, 40], ⟨28, true, (117767/1000000)⟩⟩, ⟨.polynomial 43, [5, 80], ⟨15, true, (134979/1000000)⟩⟩, ⟨.polynomial 75, [33, 77], ⟨234, true, (74971/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [84, 102, 17, 114, 113, 34, 29], ⟨356, true, (49947/125000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [85, 103, 18, 115, 39, 53, 97], ⟨367, true, (85363/500000)⟩⟩]
def state39 : List Endpoint := [⟨367, true, (85363/500000)⟩, ⟨356, true, (49947/125000)⟩, ⟨234, true, (74971/500000)⟩, ⟨15, true, (134979/1000000)⟩, ⟨28, true, (117767/1000000)⟩, ⟨568, true, (10997/31250)⟩, ⟨129, true, (171781/500000)⟩, ⟨249, true, (431363/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨367, true, (85363/500000)⟩, ⟨356, true, (49947/125000)⟩, ⟨234, true, (74971/500000)⟩, ⟨15, true, (134979/1000000)⟩, ⟨28, true, (117767/1000000)⟩, ⟨568, true, (10997/31250)⟩, ⟨129, true, (171781/500000)⟩, ⟨249, true, (431363/1000000)⟩, ⟨78, true, (84023/250000)⟩, ⟨14, true, (88477/250000)⟩, ⟨37, false, (633311/1000000)⟩, ⟨29, true, (150529/500000)⟩, ⟨25, true, (71807/200000)⟩, ⟨157, true, (6481/40000)⟩, ⟨137, true, (92801/500000)⟩, ⟨289, true, (260857/1000000)⟩, ⟨279, true, (90517/500000)⟩, ⟨256, true, (66369/500000)⟩, ⟨169, true, (78781/500000)⟩, ⟨149, true, (150641/1000000)⟩, ⟨57, true, (17933/125000)⟩, ⟨59, true, (60521/500000)⟩, ⟨247, true, (157329/1000000)⟩, ⟨56, true, (133297/1000000)⟩, ⟨469, true, (326193/1000000)⟩, ⟨146, true, (32497/100000)⟩, ⟨359, true, (151081/500000)⟩, ⟨349, true, (82581/250000)⟩, ⟨123, true, (310207/1000000)⟩, ⟨235, true, (391111/1000000)⟩, ⟨49, true, (73971/200000)⟩, ⟨48, true, (215309/500000)⟩, ⟨347, true, (36081/250000)⟩, ⟨579, true, (58081/500000)⟩, ⟨38, true, (100283/1000000)⟩, ⟨358, true, (12931/125000)⟩, ⟨356, false, (30639/50000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨134, false, (167941/200000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 24, 25, 26, 28, 29, 30, 31, 32, 35, 36, 37, 38, 43, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [51, 1, 23, 80, 34, 48], ⟨68, false, (161653/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 2, 24, 81, 32, 69, 62], ⟨468, true, (124051/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [12, 2, 78, 82, 5, 69, 15], ⟨156, true, (201109/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [13, 3, 79, 83, 24, 29, 36], ⟨569, true, (144791/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [52, 9, 79, 27, 88, 33, 78], ⟨236, true, (31177/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [53, 60, 13, 25, 89, 34, 79], ⟨237, true, (20759/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [52, 68, 78, 28, 17, 36, 27], ⟨79, true, (23033/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [53, 69, 79, 29, 77, 31, 3], ⟨679, true, (17537/125000)⟩⟩]
def state40 : List Endpoint := [⟨679, true, (17537/125000)⟩, ⟨79, true, (23033/125000)⟩, ⟨237, true, (20759/100000)⟩, ⟨236, true, (31177/250000)⟩, ⟨569, true, (144791/1000000)⟩, ⟨156, true, (201109/1000000)⟩, ⟨468, true, (124051/500000)⟩, ⟨68, false, (161653/500000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [50, 26, 78, 79, 81, 15], ⟨246, true, (24223/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [51, 27, 79, 80, 11, 78, 36], ⟨346, true, (126089/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [52, 28, 80, 81, 55, 29], ⟨146, false, (20983/40000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [53, 29, 81, 82, 83, 24, 44], ⟨567, true, (54437/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [53, 71, 26, 44, 38, 72, 68], ⟨579, true, (23233/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [53, 70, 77, 45, 41, 86, 19], ⟨127, true, (185453/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [54, 71, 78, 46, 9, 5, 84], ⟨267, true, (13933/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [55, 72, 79, 47, 80, 40, 33], ⟨167, true, (13929/100000)⟩⟩]
def state41 : List Endpoint := [⟨167, true, (13929/100000)⟩, ⟨267, true, (13933/125000)⟩, ⟨127, true, (185453/500000)⟩, ⟨579, true, (23233/200000)⟩, ⟨567, true, (54437/500000)⟩, ⟨146, false, (20983/40000)⟩, ⟨346, true, (126089/500000)⟩, ⟨246, true, (24223/125000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [52, 4, 16, 82, 97, 39], ⟨57, true, (71767/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [53, 5, 17, 83, 51, 65, 16], ⟨78, false, (123511/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 2, 76, 77, 91, 9], ⟨247, true, (9837/62500)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 3, 77, 78, 88, 9], ⟨347, true, (144569/1000000)⟩⟩, ⟨.polynomial 50, [102, 96, 5], ⟨27, true, (37183/125000)⟩⟩, ⟨.polynomial 51, [101, 97, 21], ⟨37, true, (178363/500000)⟩⟩, ⟨.polynomial 52, [100, 5, 84], ⟨45, true, (164767/500000)⟩⟩, ⟨.polynomial 54, [102, 98, 21], ⟨48, true, (217051/500000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (217051/500000)⟩, ⟨45, true, (164767/500000)⟩, ⟨37, true, (178363/500000)⟩, ⟨27, true, (37183/125000)⟩, ⟨347, true, (144569/1000000)⟩, ⟨247, true, (9837/62500)⟩, ⟨78, false, (123511/200000)⟩, ⟨57, true, (71767/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨48, true, (217051/500000)⟩, ⟨45, true, (164767/500000)⟩, ⟨37, true, (178363/500000)⟩, ⟨27, true, (37183/125000)⟩, ⟨347, true, (144569/1000000)⟩, ⟨247, true, (9837/62500)⟩, ⟨78, false, (123511/200000)⟩, ⟨167, true, (13929/100000)⟩, ⟨127, true, (185453/500000)⟩, ⟨579, true, (23233/200000)⟩, ⟨567, true, (54437/500000)⟩, ⟨146, false, (20983/40000)⟩, ⟨679, true, (17537/125000)⟩, ⟨79, true, (23033/125000)⟩, ⟨237, true, (20759/100000)⟩, ⟨236, true, (31177/250000)⟩, ⟨156, true, (201109/1000000)⟩, ⟨15, true, (134979/1000000)⟩, ⟨28, true, (117767/1000000)⟩, ⟨129, true, (171781/500000)⟩, ⟨78, true, (84023/250000)⟩, ⟨14, true, (88477/250000)⟩, ⟨29, true, (150529/500000)⟩, ⟨25, true, (71807/200000)⟩, ⟨289, true, (260857/1000000)⟩, ⟨279, true, (90517/500000)⟩, ⟨256, true, (66369/500000)⟩, ⟨149, true, (150641/1000000)⟩, ⟨38, true, (100283/1000000)⟩, ⟨358, true, (12931/125000)⟩, ⟨356, false, (30639/50000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨234, false, (31049435903/50000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 16, 17, 18, 19, 21, 27, 28, 30, 32, 33, 35, 36, 39, 40, 41, 43, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 55, [70, 13, 50], ⟨49, true, (46283/125000)⟩⟩, ⟨.polynomial 57, [15, 65, 59], ⟨235, true, (39359/100000)⟩⟩, ⟨.polynomial 58, [17, 65, 59], ⟨123, true, (77677/250000)⟩⟩, ⟨.polynomial 76, [8, 28, 53], ⟨249, true, (215713/500000)⟩⟩, ⟨.polynomial 59, [30, 67, 20], ⟨125, true, (426847/1000000)⟩⟩, ⟨.polynomial 62, [9, 61, 55], ⟨349, true, (330569/1000000)⟩⟩, ⟨.polynomial 63, [64, 62, 15], ⟨359, true, (60433/200000)⟩⟩, ⟨.polynomial 64, [59, 58, 14], ⟨146, true, (32529/100000)⟩⟩]
def state43 : List Endpoint := [⟨146, true, (32529/100000)⟩, ⟨359, true, (60433/200000)⟩, ⟨349, true, (330569/1000000)⟩, ⟨125, true, (426847/1000000)⟩, ⟨249, true, (215713/500000)⟩, ⟨123, true, (77677/250000)⟩, ⟨235, true, (39359/100000)⟩, ⟨49, true, (46283/125000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 65, [59, 58, 20], ⟨469, true, (40787/125000)⟩⟩, ⟨.polynomial 2, [10, 76, 80, 78, 51], ⟨56, true, (66653/500000)⟩⟩, ⟨.polynomial 3, [75, 72, 6, 73, 45], ⟨246, true, (38759/200000)⟩⟩, ⟨.polynomial 5, [8, 71, 77, 72, 51], ⟨138, true, (130889/1000000)⟩⟩, ⟨.polynomial 8, [77, 63, 1, 64, 23], ⟨247, true, (157393/1000000)⟩⟩, ⟨.polynomial 10, [86, 62, 30, 6, 46], ⟨59, true, (121097/1000000)⟩⟩, ⟨.polynomial 67, [87, 24, 4, 72, 44], ⟨57, true, (8971/62500)⟩⟩, ⟨.polynomial 68, [12, 42, 34, 76, 53], ⟨139, true, (286203/1000000)⟩⟩]
def state44 : List Endpoint := [⟨139, true, (286203/1000000)⟩, ⟨57, true, (8971/62500)⟩, ⟨59, true, (121097/1000000)⟩, ⟨247, true, (157393/1000000)⟩, ⟨138, true, (130889/1000000)⟩, ⟨246, true, (38759/200000)⟩, ⟨56, true, (66653/500000)⟩, ⟨469, true, (40787/125000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 12, [81, 65, 35, 71, 52], ⟨149, true, (150791/1000000)⟩⟩, ⟨.polynomial 16, [80, 16, 79, 38, 36, 88, 64], ⟨169, true, (4931/31250)⟩⟩, ⟨.polynomial 17, [39, 82, 70, 41, 88, 13, 57], ⟨17, true, (168039/1000000)⟩⟩, ⟨.polynomial 69, [90, 38, 10, 94, 18, 82, 57], ⟨69, true, (28799/250000)⟩⟩, ⟨.polynomial 19, [79, 82, 69, 35, 13, 83, 52], ⟨256, true, (66403/500000)⟩⟩, ⟨.polynomial 77, [70, 35, 5, 85, 14, 29, 54], ⟨279, true, (181653/1000000)⟩⟩, ⟨.polynomial 23, [90, 46, 42, 84, 89, 0, 67], ⟨678, true, (37781/250000)⟩⟩, ⟨.polynomial 71, [41, 16, 54, 21, 45, 52, 67], ⟨289, true, (13109/50000)⟩⟩]
def state45 : List Endpoint := [⟨289, true, (13109/50000)⟩, ⟨678, true, (37781/250000)⟩, ⟨279, true, (181653/1000000)⟩, ⟨256, true, (66403/500000)⟩, ⟨69, true, (28799/250000)⟩, ⟨17, true, (168039/1000000)⟩, ⟨169, true, (4931/31250)⟩, ⟨149, true, (150791/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 26, [89, 33, 7, 88, 43, 78, 61], ⟨157, true, (81067/500000)⟩⟩, ⟨.polynomial 72, [99, 5, 87], ⟨29, true, (75299/250000)⟩⟩, ⟨.polynomial 78, [70, 11, 84], ⟨37, false, (633239/1000000)⟩⟩, ⟨.polynomial 29, [97, 12, 81], ⟨45, true, (5149/15625)⟩⟩, ⟨.polynomial 30, [98, 9, 80], ⟨14, true, (354039/1000000)⟩⟩, ⟨.polynomial 33, [97, 96, 6], ⟨78, true, (84281/250000)⟩⟩, ⟨.polynomial 36, [17, 8, 80], ⟨249, true, (216023/500000)⟩⟩, ⟨.polynomial 38, [94, 93, 13], ⟨129, true, (21487/62500)⟩⟩]
def state46 : List Endpoint := [⟨129, true, (21487/62500)⟩, ⟨249, true, (216023/500000)⟩, ⟨78, true, (84281/250000)⟩, ⟨14, true, (354039/1000000)⟩, ⟨45, true, (5149/15625)⟩, ⟨37, false, (633239/1000000)⟩, ⟨29, true, (75299/250000)⟩, ⟨157, true, (81067/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 41, [42, 80, 9], ⟨568, true, (176499/500000)⟩⟩, ⟨.polynomial 74, [36, 39], ⟨28, true, (117893/1000000)⟩⟩, ⟨.polynomial 43, [5, 77], ⟨15, true, (33757/250000)⟩⟩, ⟨.polynomial 75, [33, 74], ⟨234, true, (37723/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [81, 98, 16, 110, 109, 34, 29], ⟨356, true, (400199/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [82, 99, 17, 111, 39, 51, 93], ⟨367, true, (85869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [82, 1, 28, 110, 66, 79], ⟨68, false, (32267/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [83, 2, 29, 111, 39, 99, 92], ⟨468, true, (249947/1000000)⟩⟩]
def state47 : List Endpoint := [⟨468, true, (249947/1000000)⟩, ⟨68, false, (32267/100000)⟩, ⟨367, true, (85869/500000)⟩, ⟨356, true, (400199/1000000)⟩, ⟨234, true, (37723/250000)⟩, ⟨15, true, (33757/250000)⟩, ⟨28, true, (117893/1000000)⟩, ⟨568, true, (176499/500000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨468, true, (249947/1000000)⟩, ⟨68, false, (32267/100000)⟩, ⟨367, true, (85869/500000)⟩, ⟨234, true, (37723/250000)⟩, ⟨15, true, (33757/250000)⟩, ⟨28, true, (117893/1000000)⟩, ⟨568, true, (176499/500000)⟩, ⟨129, true, (21487/62500)⟩, ⟨249, true, (216023/500000)⟩, ⟨78, true, (84281/250000)⟩, ⟨14, true, (354039/1000000)⟩, ⟨45, true, (5149/15625)⟩, ⟨37, false, (633239/1000000)⟩, ⟨29, true, (75299/250000)⟩, ⟨157, true, (81067/500000)⟩, ⟨289, true, (13109/50000)⟩, ⟨279, true, (181653/1000000)⟩, ⟨256, true, (66403/500000)⟩, ⟨169, true, (4931/31250)⟩, ⟨149, true, (150791/1000000)⟩, ⟨57, true, (8971/62500)⟩, ⟨59, true, (121097/1000000)⟩, ⟨247, true, (157393/1000000)⟩, ⟨138, true, (130889/1000000)⟩, ⟨246, true, (38759/200000)⟩, ⟨469, true, (40787/125000)⟩, ⟨146, true, (32529/100000)⟩, ⟨359, true, (60433/200000)⟩, ⟨349, true, (330569/1000000)⟩, ⟨123, true, (77677/250000)⟩, ⟨235, true, (39359/100000)⟩, ⟨49, true, (46283/125000)⟩, ⟨347, true, (144569/1000000)⟩, ⟨579, true, (23233/200000)⟩, ⟨38, true, (100283/1000000)⟩, ⟨358, true, (12931/125000)⟩, ⟨356, false, (30639/50000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 22, 23, 25, 26, 27, 28, 29, 31, 32, 33, 34, 37, 38, 39, 44, 49, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [12, 2, 73, 77, 4, 64, 14], ⟨156, true, (201167/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [13, 3, 74, 78, 22, 28, 34], ⟨569, true, (144819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [49, 2, 74, 78, 13, 76], ⟨56, true, (133307/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [49, 9, 75, 0, 84, 33, 74], ⟨236, true, (31243/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [50, 57, 13, 24, 85, 34, 75], ⟨237, true, (104449/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [50, 64, 74, 27, 18, 36, 26], ⟨79, true, (184383/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [51, 65, 75, 28, 73, 31, 4], ⟨679, true, (35081/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [51, 33, 75, 31, 78, 72, 30], ⟨368, true, (6359/62500)⟩⟩]
def state48 : List Endpoint := [⟨368, true, (6359/62500)⟩, ⟨679, true, (35081/250000)⟩, ⟨79, true, (184383/1000000)⟩, ⟨237, true, (104449/500000)⟩, ⟨236, true, (31243/250000)⟩, ⟨56, true, (133307/1000000)⟩, ⟨569, true, (144819/1000000)⟩, ⟨156, true, (201167/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [49, 26, 75, 76, 78, 16], ⟨246, true, (96951/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [50, 27, 76, 77, 12, 75, 37], ⟨346, true, (252843/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [51, 28, 77, 78, 54, 29], ⟨146, false, (10491/20000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [52, 29, 78, 79, 80, 25, 44], ⟨567, true, (108893/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [52, 67, 73, 44, 41, 82, 19], ⟨127, true, (37129/100000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [53, 68, 74, 45, 9, 4, 80], ⟨267, true, (111517/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [54, 69, 75, 46, 76, 40, 32], ⟨167, true, (8713/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [51, 3, 17, 78, 93, 12], ⟨57, true, (143557/1000000)⟩⟩]
def state49 : List Endpoint := [⟨57, true, (143557/1000000)⟩, ⟨167, true, (8713/62500)⟩, ⟨267, true, (111517/1000000)⟩, ⟨127, true, (37129/100000)⟩, ⟨567, true, (108893/1000000)⟩, ⟨146, false, (10491/20000)⟩, ⟨346, true, (252843/1000000)⟩, ⟨246, true, (96951/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [52, 4, 18, 79, 50, 62, 17], ⟨78, false, (617429/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 2, 73, 74, 87, 8], ⟨247, true, (7871/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 3, 74, 75, 84, 8], ⟨347, true, (72347/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,8, false⟩, [8, 4, 75, 76, 84, 42, 11], ⟨378, true, (101267/1000000)⟩⟩, ⟨.polynomial 49, [99, 17, 37], ⟨25, true, (359113/1000000)⟩⟩, ⟨.polynomial 50, [100, 94, 7], ⟨27, true, (297517/1000000)⟩⟩, ⟨.polynomial 51, [99, 95, 24], ⟨37, true, (178869/500000)⟩⟩, ⟨.polynomial 52, [98, 7, 82], ⟨45, true, (329557/1000000)⟩⟩]
def state50 : List Endpoint := [⟨45, true, (329557/1000000)⟩, ⟨37, true, (178869/500000)⟩, ⟨27, true, (297517/1000000)⟩, ⟨25, true, (359113/1000000)⟩, ⟨378, true, (101267/1000000)⟩, ⟨347, true, (72347/500000)⟩, ⟨247, true, (7871/50000)⟩, ⟨78, false, (617429/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 54, [100, 96, 24], ⟨48, true, (435947/1000000)⟩⟩, ⟨.polynomial 55, [100, 19, 80], ⟨49, true, (370383/1000000)⟩⟩, ⟨.polynomial 57, [21, 95, 89], ⟨235, true, (197449/500000)⟩⟩, ⟨.polynomial 58, [23, 95, 89], ⟨123, true, (77743/250000)⟩⟩, ⟨.polynomial 76, [10, 44, 83], ⟨249, true, (432073/1000000)⟩⟩, ⟨.polynomial 59, [46, 97, 28], ⟨125, true, (426973/1000000)⟩⟩, ⟨.polynomial 62, [11, 91, 85], ⟨349, true, (165347/500000)⟩⟩, ⟨.polynomial 64, [88, 87, 16], ⟨146, true, (10169/31250)⟩⟩]
def state51 : List Endpoint := [⟨146, true, (10169/31250)⟩, ⟨349, true, (165347/500000)⟩, ⟨125, true, (426973/1000000)⟩, ⟨249, true, (432073/1000000)⟩, ⟨123, true, (77743/250000)⟩, ⟨235, true, (197449/500000)⟩, ⟨49, true, (370383/1000000)⟩, ⟨48, true, (435947/1000000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def kept52 : List Endpoint := [⟨146, true, (10169/31250)⟩, ⟨349, true, (165347/500000)⟩, ⟨125, true, (426973/1000000)⟩, ⟨249, true, (432073/1000000)⟩, ⟨123, true, (77743/250000)⟩, ⟨235, true, (197449/500000)⟩, ⟨49, true, (370383/1000000)⟩, ⟨48, true, (435947/1000000)⟩, ⟨45, true, (329557/1000000)⟩, ⟨37, true, (178869/500000)⟩, ⟨27, true, (297517/1000000)⟩, ⟨25, true, (359113/1000000)⟩, ⟨378, true, (101267/1000000)⟩, ⟨347, true, (72347/500000)⟩, ⟨78, false, (617429/1000000)⟩, ⟨127, true, (37129/100000)⟩, ⟨567, true, (108893/1000000)⟩, ⟨146, false, (10491/20000)⟩, ⟨679, true, (35081/250000)⟩, ⟨237, true, (104449/500000)⟩, ⟨236, true, (31243/250000)⟩, ⟨15, true, (33757/250000)⟩, ⟨28, true, (117893/1000000)⟩, ⟨129, true, (21487/62500)⟩, ⟨78, true, (84281/250000)⟩, ⟨14, true, (354039/1000000)⟩, ⟨29, true, (75299/250000)⟩, ⟨289, true, (13109/50000)⟩, ⟨149, true, (150791/1000000)⟩, ⟨359, true, (60433/200000)⟩, ⟨579, true, (23233/200000)⟩, ⟨38, true, (100283/1000000)⟩, ⟨358, true, (12931/125000)⟩, ⟨356, false, (30639/50000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked52 : references state51 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 19, 20, 21, 25, 27, 28, 36, 37, 39, 41, 42, 45, 47, 51, 59, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept52 := by decide +kernel

def steps52 : List Step := [⟨.polynomial 65, [53, 52, 18], ⟨469, true, (81581/250000)⟩⟩, ⟨.polynomial 2, [9, 70, 74, 72, 45], ⟨56, true, (133309/1000000)⟩⟩, ⟨.polynomial 3, [69, 66, 5, 67, 40], ⟨246, true, (96953/500000)⟩⟩, ⟨.polynomial 8, [70, 56, 0, 57, 20], ⟨247, true, (157421/1000000)⟩⟩, ⟨.polynomial 10, [79, 55, 25, 33, 40], ⟨59, true, (60557/500000)⟩⟩, ⟨.polynomial 67, [80, 21, 3, 65, 38], ⟨57, true, (71779/500000)⟩⟩, ⟨.polynomial 68, [10, 34, 29, 69, 47], ⟨139, true, (14323/50000)⟩⟩, ⟨.polynomial 12, [74, 58, 30, 64, 46], ⟨149, true, (150837/1000000)⟩⟩]
def state52 : List Endpoint := [⟨149, true, (150837/1000000)⟩, ⟨139, true, (14323/50000)⟩, ⟨57, true, (71779/500000)⟩, ⟨59, true, (60557/500000)⟩, ⟨247, true, (157421/1000000)⟩, ⟨246, true, (96953/500000)⟩, ⟨56, true, (133309/1000000)⟩, ⟨469, true, (81581/250000)⟩] ++ kept52
theorem checked52 : replayWithCorners facts clauses kept52 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 16, [73, 14, 72, 33, 31, 81, 57], ⟨169, true, (157863/1000000)⟩⟩, ⟨.polynomial 17, [34, 75, 63, 20, 81, 11, 51], ⟨17, true, (168089/1000000)⟩⟩, ⟨.polynomial 69, [83, 33, 9, 87, 16, 75, 51], ⟨69, true, (57619/500000)⟩⟩, ⟨.polynomial 19, [72, 75, 62, 31, 40, 76, 46], ⟨256, true, (132841/1000000)⟩⟩, ⟨.polynomial 77, [63, 31, 5, 78, 41, 27, 48], ⟨279, true, (90977/500000)⟩⟩, ⟨.polynomial 23, [83, 40, 37, 77, 82, 0, 60], ⟨678, true, (151639/1000000)⟩⟩, ⟨.polynomial 71, [36, 43, 48, 19, 40, 46, 60], ⟨289, true, (262857/1000000)⟩⟩, ⟨.polynomial 26, [82, 45, 7, 81, 38, 71, 55], ⟨157, true, (81083/500000)⟩⟩]
def state53 : List Endpoint := [⟨157, true, (81083/500000)⟩, ⟨289, true, (262857/1000000)⟩, ⟨678, true, (151639/1000000)⟩, ⟨279, true, (90977/500000)⟩, ⟨256, true, (132841/1000000)⟩, ⟨69, true, (57619/500000)⟩, ⟨17, true, (168089/1000000)⟩, ⟨169, true, (157863/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.polynomial 80, [94, 66, 21, 40, 27, 28, 62], ⟨278, true, (204817/1000000)⟩⟩, ⟨.polynomial 79, [93, 15, 5], ⟨25, true, (7183/20000)⟩⟩, ⟨.polynomial 72, [94, 7, 82], ⟨29, true, (150619/500000)⟩⟩, ⟨.polynomial 78, [65, 13, 79], ⟨37, false, (633217/1000000)⟩⟩, ⟨.polynomial 30, [92, 10, 74], ⟨14, true, (354089/1000000)⟩⟩, ⟨.polynomial 33, [91, 90, 7], ⟨78, true, (337639/1000000)⟩⟩, ⟨.polynomial 36, [18, 9, 74], ⟨249, true, (3459/8000)⟩⟩, ⟨.polynomial 81, [89, 6, 73], ⟨258, true, (390817/1000000)⟩⟩]
def state54 : List Endpoint := [⟨258, true, (390817/1000000)⟩, ⟨249, true, (3459/8000)⟩, ⟨78, true, (337639/1000000)⟩, ⟨14, true, (354089/1000000)⟩, ⟨37, false, (633217/1000000)⟩, ⟨29, true, (150619/500000)⟩, ⟨25, true, (7183/20000)⟩, ⟨278, true, (204817/1000000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 38, [89, 88, 15], ⟨129, true, (343863/1000000)⟩⟩, ⟨.polynomial 41, [41, 75, 11], ⟨568, true, (88383/250000)⟩⟩, ⟨.polynomial 74, [36, 40], ⟨28, true, (117951/1000000)⟩⟩, ⟨.polynomial 43, [6, 72], ⟨15, true, (16881/125000)⟩⟩, ⟨.polynomial 75, [33, 70], ⟨234, true, (75697/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 93, 18, 105, 104, 34, 58], ⟨356, true, (200261/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 94, 19, 106, 39, 49, 88], ⟨367, true, (172259/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [77, 1, 29, 105, 62, 74], ⟨68, false, (161171/500000)⟩⟩]
def state55 : List Endpoint := [⟨68, false, (161171/500000)⟩, ⟨367, true, (172259/1000000)⟩, ⟨356, true, (200261/500000)⟩, ⟨234, true, (75697/500000)⟩, ⟨15, true, (16881/125000)⟩, ⟨28, true, (117951/1000000)⟩, ⟨568, true, (88383/250000)⟩, ⟨129, true, (343863/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [78, 2, 30, 106, 39, 94, 87], ⟨468, true, (250923/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [13, 2, 103, 107, 5, 94, 17], ⟨156, true, (50297/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [14, 3, 104, 108, 29, 63, 64], ⟨569, true, (36207/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [78, 9, 104, 33, 113, 40, 103], ⟨236, true, (125111/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [79, 86, 14, 30, 114, 41, 104], ⟨237, true, (10479/50000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [79, 93, 103, 33, 18, 43, 32], ⟨79, true, (184419/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [80, 94, 104, 34, 102, 37, 3], ⟨679, true, (35083/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [77, 30, 103, 104, 106, 16], ⟨246, true, (96979/500000)⟩⟩]
def state56 : List Endpoint := [⟨246, true, (96979/500000)⟩, ⟨679, true, (35083/250000)⟩, ⟨79, true, (184419/1000000)⟩, ⟨237, true, (10479/50000)⟩, ⟨236, true, (125111/1000000)⟩, ⟨569, true, (36207/250000)⟩, ⟨156, true, (50297/250000)⟩, ⟨468, true, (250923/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨246, true, (96979/500000)⟩, ⟨679, true, (35083/250000)⟩, ⟨79, true, (184419/1000000)⟩, ⟨237, true, (10479/50000)⟩, ⟨236, true, (125111/1000000)⟩, ⟨569, true, (36207/250000)⟩, ⟨156, true, (50297/250000)⟩, ⟨468, true, (250923/1000000)⟩, ⟨68, false, (161171/500000)⟩, ⟨367, true, (172259/1000000)⟩, ⟨234, true, (75697/500000)⟩, ⟨15, true, (16881/125000)⟩, ⟨28, true, (117951/1000000)⟩, ⟨129, true, (343863/1000000)⟩, ⟨258, true, (390817/1000000)⟩, ⟨78, true, (337639/1000000)⟩, ⟨14, true, (354089/1000000)⟩, ⟨29, true, (150619/500000)⟩, ⟨25, true, (7183/20000)⟩, ⟨157, true, (81083/500000)⟩, ⟨289, true, (262857/1000000)⟩, ⟨279, true, (90977/500000)⟩, ⟨256, true, (132841/1000000)⟩, ⟨169, true, (157863/1000000)⟩, ⟨149, true, (150837/1000000)⟩, ⟨56, true, (133309/1000000)⟩, ⟨146, true, (10169/31250)⟩, ⟨349, true, (165347/500000)⟩, ⟨123, true, (77743/250000)⟩, ⟨347, true, (72347/500000)⟩, ⟨359, true, (60433/200000)⟩, ⟨579, true, (23233/200000)⟩, ⟨38, true, (100283/1000000)⟩, ⟨358, true, (12931/125000)⟩, ⟨356, false, (30639/50000)⟩, ⟨89, true, (409841/1000000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨25, false, (627919717221/1000000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 18, 19, 21, 22, 24, 25, 27, 28, 31, 32, 38, 40, 41, 44, 53, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [39, 23, 65, 66, 10, 64, 27], ⟨346, true, (126597/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [40, 24, 66, 67, 43, 25], ⟨146, false, (262271/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [41, 25, 67, 68, 69, 21, 33], ⟨567, true, (108899/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [41, 56, 62, 32, 31, 71, 16], ⟨127, true, (185741/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [42, 57, 63, 33, 8, 4, 69], ⟨267, true, (13943/125000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [43, 58, 64, 34, 65, 31, 28], ⟨167, true, (34863/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [40, 3, 15, 67, 82, 31], ⟨57, true, (35891/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [41, 4, 16, 68, 39, 51, 15], ⟨78, false, (617369/1000000)⟩⟩]
def state57 : List Endpoint := [⟨78, false, (617369/1000000)⟩, ⟨57, true, (35891/250000)⟩, ⟨167, true, (34863/250000)⟩, ⟨267, true, (13943/125000)⟩, ⟨127, true, (185741/500000)⟩, ⟨567, true, (108899/1000000)⟩, ⟨146, false, (262271/500000)⟩, ⟨346, true, (126597/500000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 2, 62, 63, 76, 8], ⟨247, true, (19679/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 3, 63, 64, 73, 8], ⟨347, true, (72379/500000)⟩⟩, ⟨.polynomial 50, [87, 81, 5], ⟨27, true, (37193/125000)⟩⟩, ⟨.polynomial 82, [58, 4, 72], ⟨37, false, (633211/1000000)⟩⟩, ⟨.polynomial 51, [87, 83, 21], ⟨37, true, (358259/1000000)⟩⟩, ⟨.polynomial 52, [86, 6, 70], ⟨45, true, (82391/250000)⟩⟩, ⟨.polynomial 54, [88, 84, 21], ⟨48, true, (436923/1000000)⟩⟩, ⟨.polynomial 55, [88, 17, 68], ⟨49, true, (370419/1000000)⟩⟩]
def state58 : List Endpoint := [⟨49, true, (370419/1000000)⟩, ⟨48, true, (436923/1000000)⟩, ⟨45, true, (82391/250000)⟩, ⟨37, true, (358259/1000000)⟩, ⟨37, false, (633211/1000000)⟩, ⟨27, true, (37193/125000)⟩, ⟨347, true, (72379/500000)⟩, ⟨247, true, (19679/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 57, [19, 83, 77], ⟨235, true, (19779/50000)⟩⟩, ⟨.polynomial 58, [21, 83, 77], ⟨123, true, (311111/1000000)⟩⟩, ⟨.polynomial 76, [9, 39, 71], ⟨249, true, (216193/500000)⟩⟩, ⟨.polynomial 59, [41, 85, 25], ⟨125, true, (427029/1000000)⟩⟩, ⟨.polynomial 62, [10, 79, 73], ⟨349, true, (165379/500000)⟩⟩, ⟨.polynomial 64, [76, 75, 15], ⟨146, true, (81363/250000)⟩⟩, ⟨.polynomial 65, [76, 75, 23], ⟨469, true, (81583/250000)⟩⟩, ⟨.polynomial 2, [9, 93, 97, 95, 68], ⟨56, true, (13331/100000)⟩⟩]
def state59 : List Endpoint := [⟨56, true, (13331/100000)⟩, ⟨469, true, (81583/250000)⟩, ⟨146, true, (81363/250000)⟩, ⟨349, true, (165379/500000)⟩, ⟨125, true, (427029/1000000)⟩, ⟨249, true, (216193/500000)⟩, ⟨123, true, (311111/1000000)⟩, ⟨235, true, (19779/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 3, [92, 89, 5, 90, 63], ⟨246, true, (4849/25000)⟩⟩, ⟨.polynomial 8, [93, 79, 0, 80, 23], ⟨247, true, (157433/1000000)⟩⟩, ⟨.polynomial 10, [102, 78, 37, 56, 63], ⟨59, true, (121121/1000000)⟩⟩, ⟨.polynomial 68, [9, 51, 40, 91, 69], ⟨139, true, (5731/20000)⟩⟩, ⟨.polynomial 12, [96, 80, 41, 86, 68], ⟨149, true, (37713/250000)⟩⟩, ⟨.polynomial 16, [95, 13, 94, 45, 42, 103, 79], ⟨169, true, (78943/500000)⟩⟩, ⟨.polynomial 17, [46, 97, 85, 48, 103, 10, 73], ⟨17, true, (16811/100000)⟩⟩, ⟨.polynomial 69, [105, 44, 8, 109, 15, 97, 73], ⟨69, true, (115251/1000000)⟩⟩]
def state60 : List Endpoint := [⟨69, true, (115251/1000000)⟩, ⟨17, true, (16811/100000)⟩, ⟨169, true, (78943/500000)⟩, ⟨149, true, (37713/250000)⟩, ⟨139, true, (5731/20000)⟩, ⟨59, true, (121121/1000000)⟩, ⟨247, true, (157433/1000000)⟩, ⟨246, true, (4849/25000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 19, [94, 97, 84, 36, 62, 98, 68], ⟨256, true, (6643/50000)⟩⟩, ⟨.polynomial 77, [85, 36, 5, 100, 63, 29, 70], ⟨279, true, (182103/1000000)⟩⟩, ⟨.polynomial 23, [105, 54, 49, 99, 104, 0, 82], ⟨678, true, (1519/10000)⟩⟩, ⟨.polynomial 71, [47, 65, 70, 18, 52, 68, 82], ⟨289, true, (263203/1000000)⟩⟩, ⟨.polynomial 26, [104, 67, 7, 103, 49, 93, 77], ⟨157, true, (162177/1000000)⟩⟩, ⟨.polynomial 83, [51, 5, 109, 102, 49, 42, 86], ⟨689, true, (50431/250000)⟩⟩, ⟨.polynomial 79, [115, 14, 5], ⟨25, true, (35917/100000)⟩⟩, ⟨.polynomial 72, [116, 7, 104], ⟨29, true, (301251/1000000)⟩⟩]
def state61 : List Endpoint := [⟨29, true, (301251/1000000)⟩, ⟨25, true, (35917/100000)⟩, ⟨689, true, (50431/250000)⟩, ⟨157, true, (162177/1000000)⟩, ⟨289, true, (263203/1000000)⟩, ⟨678, true, (1519/10000)⟩, ⟨279, true, (182103/1000000)⟩, ⟨256, true, (6643/50000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨29, true, (301251/1000000)⟩, ⟨25, true, (35917/100000)⟩, ⟨689, true, (50431/250000)⟩, ⟨157, true, (162177/1000000)⟩, ⟨289, true, (263203/1000000)⟩, ⟨678, true, (1519/10000)⟩, ⟨279, true, (182103/1000000)⟩, ⟨256, true, (6643/50000)⟩, ⟨69, true, (115251/1000000)⟩, ⟨17, true, (16811/100000)⟩, ⟨169, true, (78943/500000)⟩, ⟨149, true, (37713/250000)⟩, ⟨59, true, (121121/1000000)⟩, ⟨247, true, (157433/1000000)⟩, ⟨56, true, (13331/100000)⟩, ⟨469, true, (81583/250000)⟩, ⟨146, true, (81363/250000)⟩, ⟨349, true, (165379/500000)⟩, ⟨123, true, (311111/1000000)⟩, ⟨235, true, (19779/50000)⟩, ⟨49, true, (370419/1000000)⟩, ⟨48, true, (436923/1000000)⟩, ⟨37, true, (358259/1000000)⟩, ⟨37, false, (633211/1000000)⟩, ⟨27, true, (37193/125000)⟩, ⟨347, true, (72379/500000)⟩, ⟨78, false, (617369/1000000)⟩, ⟨57, true, (35891/250000)⟩, ⟨567, true, (108899/1000000)⟩, ⟨237, true, (10479/50000)⟩, ⟨359, true, (60433/200000)⟩, ⟨579, true, (23233/200000)⟩, ⟨358, true, (12931/125000)⟩, ⟨356, false, (30639/50000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 37, 43, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 30, [70, 9, 52], ⟨14, true, (35411/100000)⟩⟩, ⟨.polynomial 33, [69, 68, 6], ⟨78, true, (3379/10000)⟩⟩, ⟨.polynomial 84, [69, 10, 4], ⟨89, true, (16399/40000)⟩⟩, ⟨.polynomial 36, [16, 9, 53], ⟨249, true, (54067/125000)⟩⟩, ⟨.polynomial 38, [67, 66, 14], ⟨129, true, (171943/500000)⟩⟩, ⟨.polynomial 41, [33, 53, 10], ⟨568, true, (353799/1000000)⟩⟩, ⟨.polynomial 74, [30, 32], ⟨28, true, (117979/1000000)⟩⟩, ⟨.polynomial 43, [6, 51], ⟨15, true, (8441/62500)⟩⟩]
def state62 : List Endpoint := [⟨15, true, (8441/62500)⟩, ⟨28, true, (117979/1000000)⟩, ⟨568, true, (353799/1000000)⟩, ⟨129, true, (171943/500000)⟩, ⟨249, true, (54067/125000)⟩, ⟨89, true, (16399/40000)⟩, ⟨78, true, (3379/10000)⟩, ⟨14, true, (35411/100000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 75, [27, 49], ⟨234, true, (30331/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 71, 17, 83, 82, 28, 39], ⟨356, true, (25043/62500)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [56, 72, 18, 84, 32, 39, 66], ⟨367, true, (172527/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 1, 25, 83, 32, 71, 64], ⟨468, true, (125719/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [35, 1, 80, 84, 4, 71, 15], ⟨156, true, (50299/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [36, 2, 81, 85, 25, 43, 44], ⟨569, true, (144833/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [56, 8, 81, 28, 90, 33, 80], ⟨236, true, (125183/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [57, 63, 13, 42, 91, 34, 81], ⟨237, true, (104967/500000)⟩⟩]
def state63 : List Endpoint := [⟨237, true, (104967/500000)⟩, ⟨236, true, (125183/1000000)⟩, ⟨569, true, (144833/1000000)⟩, ⟨156, true, (50299/250000)⟩, ⟨468, true, (125719/500000)⟩, ⟨367, true, (172527/1000000)⟩, ⟨356, true, (25043/62500)⟩, ⟨234, true, (30331/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [57, 70, 80, 29, 16, 36, 28], ⟨79, true, (184431/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [58, 71, 81, 30, 79, 32, 3], ⟨679, true, (8771/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [55, 28, 80, 81, 83, 14], ⟨246, true, (96993/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [56, 29, 81, 82, 10, 80, 36], ⟨346, true, (3959/15625)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [57, 30, 82, 83, 60, 31], ⟨146, false, (524539/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [58, 31, 83, 84, 85, 24, 52], ⟨567, true, (108901/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [58, 72, 78, 47, 40, 87, 17], ⟨127, true, (371579/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [59, 73, 79, 48, 80, 39, 33], ⟨167, true, (139469/1000000)⟩⟩]
def state64 : List Endpoint := [⟨167, true, (139469/1000000)⟩, ⟨127, true, (371579/1000000)⟩, ⟨567, true, (108901/1000000)⟩, ⟨146, false, (524539/1000000)⟩, ⟨346, true, (3959/15625)⟩, ⟨246, true, (96993/500000)⟩, ⟨679, true, (8771/62500)⟩, ⟨79, true, (184431/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [57, 2, 13, 82, 97, 38], ⟨57, true, (143567/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [4, 1, 76, 77, 90, 6], ⟨247, true, (78719/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [5, 2, 77, 78, 87, 6], ⟨347, true, (144791/1000000)⟩⟩, ⟨.polynomial 82, [72, 2, 85], ⟨37, false, (79151/125000)⟩⟩, ⟨.polynomial 51, [100, 96, 17], ⟨37, true, (358527/1000000)⟩⟩, ⟨.polynomial 52, [99, 4, 83], ⟨45, true, (329567/1000000)⟩⟩, ⟨.polynomial 54, [101, 97, 18], ⟨48, true, (218719/500000)⟩⟩, ⟨.polynomial 55, [101, 14, 81], ⟨49, true, (370431/1000000)⟩⟩]
def state65 : List Endpoint := [⟨49, true, (370431/1000000)⟩, ⟨48, true, (218719/500000)⟩, ⟨45, true, (329567/1000000)⟩, ⟨37, true, (358527/1000000)⟩, ⟨37, false, (79151/125000)⟩, ⟨347, true, (144791/1000000)⟩, ⟨247, true, (78719/500000)⟩, ⟨57, true, (143567/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨49, true, (370431/1000000)⟩, ⟨48, true, (218719/500000)⟩, ⟨45, true, (329567/1000000)⟩, ⟨37, true, (358527/1000000)⟩, ⟨37, false, (79151/125000)⟩, ⟨347, true, (144791/1000000)⟩, ⟨247, true, (78719/500000)⟩, ⟨57, true, (143567/1000000)⟩, ⟨167, true, (139469/1000000)⟩, ⟨127, true, (371579/1000000)⟩, ⟨567, true, (108901/1000000)⟩, ⟨679, true, (8771/62500)⟩, ⟨237, true, (104967/500000)⟩, ⟨236, true, (125183/1000000)⟩, ⟨156, true, (50299/250000)⟩, ⟨15, true, (8441/62500)⟩, ⟨28, true, (117979/1000000)⟩, ⟨129, true, (171943/500000)⟩, ⟨89, true, (16399/40000)⟩, ⟨78, true, (3379/10000)⟩, ⟨14, true, (35411/100000)⟩, ⟨29, true, (301251/1000000)⟩, ⟨25, true, (35917/100000)⟩, ⟨289, true, (263203/1000000)⟩, ⟨256, true, (6643/50000)⟩, ⟨149, true, (37713/250000)⟩, ⟨359, true, (60433/200000)⟩, ⟨579, true, (23233/200000)⟩, ⟨358, true, (12931/125000)⟩, ⟨139, false, (137972343171/200000000000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨125, false, (158647244267/200000000000)⟩, ⟨249, false, (78079452157/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨58, false, (34974033119/40000000000)⟩, ⟨48, false, (714057/1000000)⟩, ⟨45, false, (316416052003/500000000000)⟩, ⟨35, false, (34791/40000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (32059/200000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (279133/500000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 17, 19, 24, 25, 27, 29, 30, 31, 32, 33, 36, 39, 43, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.polynomial 57, [12, 59, 53], ⟨235, true, (197967/500000)⟩⟩, ⟨.polynomial 58, [14, 59, 53], ⟨123, true, (311183/1000000)⟩⟩, ⟨.polynomial 59, [26, 60, 16], ⟨125, true, (26691/62500)⟩⟩, ⟨.polynomial 62, [8, 54, 48], ⟨349, true, (330791/1000000)⟩⟩, ⟨.polynomial 64, [51, 50, 12], ⟨146, true, (325469/1000000)⟩⟩, ⟨.polynomial 65, [51, 50, 16], ⟨469, true, (5099/15625)⟩⟩, ⟨.polynomial 2, [8, 68, 72, 70, 44], ⟨56, true, (133311/1000000)⟩⟩, ⟨.polynomial 10, [75, 51, 22, 33, 37], ⟨59, true, (30281/250000)⟩⟩]
def state66 : List Endpoint := [⟨59, true, (30281/250000)⟩, ⟨56, true, (133311/1000000)⟩, ⟨469, true, (5099/15625)⟩, ⟨146, true, (325469/1000000)⟩, ⟨349, true, (330791/1000000)⟩, ⟨125, true, (26691/62500)⟩, ⟨123, true, (311183/1000000)⟩, ⟨235, true, (197967/500000)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.polynomial 68, [6, 33, 25, 64, 43], ⟨139, true, (35823/125000)⟩⟩, ⟨.polynomial 12, [69, 53, 26, 59, 42], ⟨149, true, (18857/125000)⟩⟩, ⟨.polynomial 16, [68, 10, 67, 30, 27, 76, 52], ⟨169, true, (31579/200000)⟩⟩, ⟨.polynomial 17, [31, 70, 58, 33, 76, 8, 47], ⟨17, true, (4203/25000)⟩⟩, ⟨.polynomial 69, [78, 29, 6, 82, 12, 70, 47], ⟨69, true, (23051/200000)⟩⟩, ⟨.polynomial 19, [67, 70, 57, 26, 39, 71, 42], ⟨256, true, (13287/100000)⟩⟩, ⟨.polynomial 77, [58, 26, 5, 73, 40, 23, 44], ⟨279, true, (91089/500000)⟩⟩, ⟨.polynomial 23, [78, 38, 34, 72, 77, 0, 56], ⟨678, true, (4751/31250)⟩⟩]
def state67 : List Endpoint := [⟨678, true, (4751/31250)⟩, ⟨279, true, (91089/500000)⟩, ⟨256, true, (13287/100000)⟩, ⟨69, true, (23051/200000)⟩, ⟨17, true, (4203/25000)⟩, ⟨169, true, (31579/200000)⟩, ⟨149, true, (18857/125000)⟩, ⟨139, true, (35823/125000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 71, [32, 42, 34, 15, 37, 44, 56], ⟨289, true, (131721/500000)⟩⟩, ⟨.polynomial 26, [77, 44, 7, 76, 34, 66, 51], ⟨157, true, (8109/50000)⟩⟩, ⟨.polynomial 79, [87, 11, 4], ⟨25, true, (359181/1000000)⟩⟩, ⟨.polynomial 72, [88, 6, 76], ⟨29, true, (60251/200000)⟩⟩, ⟨.polynomial 30, [85, 8, 67], ⟨14, true, (8853/25000)⟩⟩, ⟨.polynomial 33, [84, 83, 5], ⟨78, true, (21127/62500)⟩⟩, ⟨.polynomial 38, [80, 79, 11], ⟨129, true, (68779/200000)⟩⟩, ⟨.polynomial 41, [33, 66, 7], ⟨568, true, (353933/1000000)⟩⟩]
def state68 : List Endpoint := [⟨568, true, (353933/1000000)⟩, ⟨129, true, (68779/200000)⟩, ⟨78, true, (21127/62500)⟩, ⟨14, true, (8853/25000)⟩, ⟨29, true, (60251/200000)⟩, ⟨25, true, (359181/1000000)⟩, ⟨157, true, (8109/50000)⟩, ⟨289, true, (131721/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 43, [3, 63], ⟨15, true, (135059/1000000)⟩⟩, ⟨.polynomial 75, [24, 61], ⟨234, true, (151791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [67, 83, 13, 95, 94, 25, 52], ⟨356, true, (200387/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [68, 84, 14, 96, 30, 39, 78], ⟨367, true, (34533/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 1, 21, 95, 29, 83, 76], ⟨468, true, (251709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [33, 1, 92, 96, 4, 83, 11], ⟨156, true, (201199/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 6, 92, 23, 101, 29, 91], ⟨236, true, (125221/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 74, 9, 38, 102, 30, 92], ⟨237, true, (210117/1000000)⟩⟩]
def state69 : List Endpoint := [⟨237, true, (210117/1000000)⟩, ⟨236, true, (125221/1000000)⟩, ⟨156, true, (201199/1000000)⟩, ⟨468, true, (251709/1000000)⟩, ⟨367, true, (34533/200000)⟩, ⟨356, true, (200387/500000)⟩, ⟨234, true, (151791/1000000)⟩, ⟨15, true, (135059/1000000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨237, true, (210117/1000000)⟩, ⟨236, true, (125221/1000000)⟩, ⟨156, true, (201199/1000000)⟩, ⟨468, true, (251709/1000000)⟩, ⟨234, true, (151791/1000000)⟩, ⟨129, true, (68779/200000)⟩, ⟨78, true, (21127/62500)⟩, ⟨14, true, (8853/25000)⟩, ⟨29, true, (60251/200000)⟩, ⟨25, true, (359181/1000000)⟩, ⟨289, true, (131721/500000)⟩, ⟨256, true, (13287/100000)⟩, ⟨169, true, (31579/200000)⟩, ⟨149, true, (18857/125000)⟩, ⟨59, true, (30281/250000)⟩, ⟨146, true, (325469/1000000)⟩, ⟨349, true, (330791/1000000)⟩, ⟨123, true, (311183/1000000)⟩, ⟨49, true, (370431/1000000)⟩, ⟨347, true, (144791/1000000)⟩, ⟨247, true, (78719/500000)⟩, ⟨359, true, (60433/200000)⟩, ⟨135, false, (34791/40000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨129, false, (54007775941/100000000000)⟩, ⟨124, false, (167941/200000)⟩, ⟨245, false, (315403155941/500000000000)⟩, ⟨29, false, (239570997483/500000000000)⟩, ⟨24, false, (1229104953/1953125000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (22531139619/40000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 6, 9, 10, 11, 12, 13, 15, 18, 21, 22, 24, 27, 28, 30, 32, 37, 38, 58, 62, 63, 64, 67, 68, 73, 74, 76, 77, 78, 79, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 102, 103] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [26, 33, 41, 20, 8, 18, 14], ⟨79, true, (46109/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [25, 13, 40, 41, 5, 39, 17], ⟨346, true, (253471/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [26, 14, 41, 42, 27, 15], ⟨146, false, (262269/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [26, 33, 37, 22, 20, 45, 8], ⟨127, true, (371629/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [27, 34, 38, 23, 39, 19, 16], ⟨167, true, (139477/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [2, 0, 36, 37, 43, 3], ⟨347, true, (18101/125000)⟩⟩, ⟨.polynomial 54, [54, 50, 9], ⟨48, true, (437709/1000000)⟩⟩, ⟨.polynomial 55, [54, 6, 37], ⟨49, true, (92609/250000)⟩⟩]
def state70 : List Endpoint := [⟨49, true, (92609/250000)⟩, ⟨48, true, (437709/1000000)⟩, ⟨347, true, (18101/125000)⟩, ⟨167, true, (139477/1000000)⟩, ⟨127, true, (371629/1000000)⟩, ⟨146, false, (262269/500000)⟩, ⟨346, true, (253471/1000000)⟩, ⟨79, true, (46109/250000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 58, [9, 48, 43], ⟨123, true, (311221/1000000)⟩⟩, ⟨.polynomial 59, [20, 49, 11], ⟨125, true, (427069/1000000)⟩⟩, ⟨.polynomial 68, [1, 23, 15, 48, 35], ⟨139, true, (143299/500000)⟩⟩, ⟨.polynomial 16, [51, 3, 50, 18, 16, 59, 39], ⟨169, true, (78949/500000)⟩⟩, ⟨.polynomial 17, [19, 53, 44, 21, 59, 2, 38], ⟨17, true, (269/1600)⟩⟩, ⟨.polynomial 77, [42, 13, 2, 54, 34, 9, 35], ⟨279, true, (22777/125000)⟩⟩, ⟨.polynomial 23, [59, 24, 20, 53, 58, 0, 41], ⟨678, true, (152111/1000000)⟩⟩, ⟨.polynomial 30, [62, 2, 47], ⟨14, true, (2833/8000)⟩⟩]
def state71 : List Endpoint := [⟨14, true, (2833/8000)⟩, ⟨678, true, (152111/1000000)⟩, ⟨279, true, (22777/125000)⟩, ⟨17, true, (269/1600)⟩, ⟨169, true, (78949/500000)⟩, ⟨139, true, (143299/500000)⟩, ⟨125, true, (427069/1000000)⟩, ⟨123, true, (311221/1000000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def kept72 : List Endpoint := [⟨14, true, (2833/8000)⟩, ⟨678, true, (152111/1000000)⟩, ⟨169, true, (78949/500000)⟩, ⟨123, true, (311221/1000000)⟩, ⟨48, true, (437709/1000000)⟩, ⟨347, true, (18101/125000)⟩, ⟨359, true, (60433/200000)⟩, ⟨349, false, (33366793147/50000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked72 : references state71 [0, 1, 4, 7, 9, 10, 37, 39, 45, 46, 48, 50, 52, 53, 55, 56, 58, 59, 60, 61, 62, 65, 66] = some kept72 := by decide +kernel

def steps72 : List Step := [⟨.polynomial 33, [19, 18, 1], ⟨78, true, (338111/1000000)⟩⟩, ⟨.polynomial 38, [16, 15, 3], ⟨129, true, (171949/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [9, 11, 13, 7, 5, 18, 0], ⟨127, true, (74331/200000)⟩⟩]
def state72 : List Endpoint := [⟨127, true, (74331/200000)⟩, ⟨129, true, (171949/500000)⟩, ⟨78, true, (338111/1000000)⟩] ++ kept72
theorem checked72 : replayWithCorners facts clauses kept72 steps72 = some state72 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-437709/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-2833/8000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-171949/500000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-60433/200000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-338111/1000000),[])]
def factor19 : Polynomial := [(1,[1, 9]), (1,[5, 8]), (-1,[1, 5]), ((-74331/200000),[])]
def factor20 : Polynomial := [(1,[5]),(-1,[3])]
def factor21 : Polynomial := [(1,[2]),(-1,[4])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[6]), (-1,[1])]
def factor28 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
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
  · have he := hb (⟨48, true, (437709/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((437709/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (2833/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((2833/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (171949/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((171949/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨359, true, (60433/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((60433/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (338111/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((338111/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨127, true, (74331/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,7) false hs (by decide) (by decide +kernel)
    change (((74331/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,7)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.order.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((126281/1000000),(477773/1000000)), ((65979/500000),(76277/200000)), ((72239/125000),(217013/250000)), ((7049/12500),(831047/1000000)), ((72239/125000),(217013/250000)), ((607803/1000000),(831047/1000000)), ((33051/200000),(76277/200000)), ((219281/1000000),(61831/125000)), ((461833/1000000),(31009/40000)), ((464393/1000000),(4617/6250)), ((749521/1000000),1), ((31571/250000),(394189/1000000)), ((158803/500000),(141517/250000)), ((171677/200000),1)]

def box0 : Box := [((25151/200000),(24279/50000)), ((130261/1000000),(12259/31250)), ((279133/500000),(34791/40000)), ((563357/1000000),(167941/200000)), ((279133/500000),(34791/40000)), ((119989/200000),(167941/200000)), ((403/2500),(12259/31250)), ((54661/250000),(256849/500000)), ((8983/20000),(777093/1000000)), ((226453/500000),(149597/200000)), ((369253/500000),1), ((62879/500000),(100499/250000)), ((144799/500000),(56829/100000)), ((209463/250000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(25151/200000)⟩, ⟨1,1,true,(130261/1000000)⟩, ⟨2,3,true,(563357/1000000)⟩, ⟨2,11,false,(100499/250000)⟩, ⟨3,10,true,(369253/500000)⟩, ⟨4,0,false,(24279/50000)⟩, ⟨5,11,true,(62879/500000)⟩, ⟨6,5,true,(119989/200000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmmmpp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((25151/200000),(24279/50000)), ((130261/1000000),(12259/31250)), ((279133/500000),(869739/1000000)), ((563357/1000000),(167941/200000)), ((282131/500000),(34791/40000)), ((119989/200000),(833377/1000000)), ((403/2500),(12259/31250)), ((54661/250000),(507707/1000000)), ((8983/20000),(777093/1000000)), ((226453/500000),(149059/200000)), ((369253/500000),1), ((62879/500000),(100499/250000)), ((31163/100000),(56761/100000)), ((212551/250000),1)]
def cutGroup1 : List Cut := [⟨7,12,true,(31163/100000)⟩, ⟨8,2,false,(869739/1000000)⟩, ⟨9,4,true,(282131/500000)⟩, ⟨9,12,false,(56761/100000)⟩, ⟨10,5,false,(833377/1000000)⟩, ⟨10,13,true,(212551/250000)⟩, ⟨11,7,false,(507707/1000000)⟩, ⟨12,9,false,(149059/200000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((25151/200000),(24279/50000)), ((130261/1000000),(12259/31250)), ((279133/500000),(869739/1000000)), ((563357/1000000),(833377/1000000)), ((282131/500000),(34791/40000)), ((119989/200000),(833377/1000000)), ((81249/500000),(388301/1000000)), ((43751/200000),(507707/1000000)), ((45973/100000),(388383/500000)), ((463867/1000000),(149059/200000)), ((369253/500000),1), ((62879/500000),(100499/250000)), ((31163/100000),(56761/100000)), ((212551/250000),1)]
def cutGroup2 : List Cut := [⟨13,7,true,(43751/200000)⟩, ⟨14,6,true,(81249/500000)⟩, ⟨15,6,false,(388301/1000000)⟩, ⟨16,8,false,(388383/500000)⟩, ⟨17,8,true,(56431/125000)⟩, ⟨18,9,true,(463867/1000000)⟩, ⟨19,8,true,(45973/100000)⟩, ⟨20,3,false,(833377/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((25151/200000),(24279/50000)), ((32873/250000),(388301/1000000)), ((282131/500000),(434287/500000)), ((563357/1000000),(416509/500000)), ((282131/500000),(434287/500000)), ((119989/200000),(416509/500000)), ((81249/500000),(388301/1000000)), ((43751/200000),(507707/1000000)), ((45973/100000),(388383/500000)), ((463867/1000000),(149059/200000)), ((369253/500000),1), ((62879/500000),(100499/250000)), ((31163/100000),(56761/100000)), ((212551/250000),1)]
def cutGroup3 : List Cut := [⟨21,2,true,(282131/500000)⟩, ⟨21,4,false,(869739/1000000)⟩, ⟨22,2,false,(434287/500000)⟩, ⟨23,4,false,(434287/500000)⟩, ⟨24,3,false,(416509/500000)⟩, ⟨25,5,false,(416509/500000)⟩, ⟨26,1,true,(32873/250000)⟩, ⟨27,1,false,(388301/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126173/1000000),(478893/1000000)), ((13157/100000),(388301/1000000)), ((282131/500000),(434287/500000)), ((563467/1000000),(416509/500000)), ((282131/500000),(434287/500000)), ((75719/125000),(416509/500000)), ((81249/500000),(388301/1000000)), ((43751/200000),(507707/1000000)), ((45973/100000),(388383/500000)), ((463867/1000000),(149059/200000)), ((741549/1000000),1), ((63093/500000),(395309/1000000)), ((31163/100000),(56761/100000)), ((212551/250000),1)]
def cutGroup4 : List Cut := [⟨0,0,true,(126173/1000000)⟩, ⟨1,1,true,(13157/100000)⟩, ⟨2,3,true,(563467/1000000)⟩, ⟨2,11,false,(395309/1000000)⟩, ⟨3,10,true,(741549/1000000)⟩, ⟨4,0,false,(478893/1000000)⟩, ⟨5,11,true,(63093/500000)⟩, ⟨6,5,true,(75719/125000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126173/1000000),(478893/1000000)), ((13157/100000),(388301/1000000)), ((282131/500000),(217107/250000)), ((563467/1000000),(416509/500000)), ((572893/1000000),(434287/500000)), ((75719/125000),(416001/500000)), ((81249/500000),(388301/1000000)), ((43751/200000),(125403/250000)), ((45973/100000),(388383/500000)), ((463867/1000000),(149059/200000)), ((74191/100000),1), ((63093/500000),(395309/1000000)), ((157499/500000),(566409/1000000)), ((427901/500000),1)]
def cutGroup5 : List Cut := [⟨7,12,true,(157499/500000)⟩, ⟨8,2,false,(217107/250000)⟩, ⟨8,10,true,(74191/100000)⟩, ⟨9,4,true,(572893/1000000)⟩, ⟨9,12,false,(566409/1000000)⟩, ⟨10,5,false,(416001/500000)⟩, ⟨10,13,true,(427901/500000)⟩, ⟨11,7,false,(125403/250000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126173/1000000),(478893/1000000)), ((13157/100000),(388301/1000000)), ((282131/500000),(217107/250000)), ((563467/1000000),(416001/500000)), ((572893/1000000),(434287/500000)), ((75719/125000),(416001/500000)), ((6561/40000),(384643/1000000)), ((8767/40000),(125403/250000)), ((461281/1000000),(775537/1000000)), ((464289/1000000),(46237/62500)), ((74191/100000),1), ((63093/500000),(395309/1000000)), ((157499/500000),(566409/1000000)), ((427901/500000),1)]
def cutGroup6 : List Cut := [⟨12,9,false,(46237/62500)⟩, ⟨13,7,true,(8767/40000)⟩, ⟨14,6,true,(6561/40000)⟩, ⟨15,6,false,(384643/1000000)⟩, ⟨16,8,false,(775537/1000000)⟩, ⟨18,9,true,(464289/1000000)⟩, ⟨19,8,true,(461281/1000000)⟩, ⟨20,3,false,(416001/500000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((126211/1000000),(478893/1000000)), ((13157/100000),(388301/1000000)), ((572893/1000000),(868233/1000000)), ((563467/1000000),(415949/500000)), ((572893/1000000),(868233/1000000)), ((75719/125000),(415949/500000)), ((6561/40000),(384643/1000000)), ((8767/40000),(125403/250000)), ((461281/1000000),(775537/1000000)), ((464289/1000000),(46237/62500)), ((74191/100000),1), ((126211/1000000),(395309/1000000)), ((157499/500000),(566409/1000000)), ((427901/500000),1)]
def cutGroup7 : List Cut := [⟨21,2,true,(572893/1000000)⟩, ⟨21,4,false,(217107/250000)⟩, ⟨28,0,true,(126211/1000000)⟩, ⟨29,11,true,(126211/1000000)⟩, ⟨22,2,false,(868233/1000000)⟩, ⟨23,4,false,(868233/1000000)⟩, ⟨24,3,false,(415949/500000)⟩, ⟨25,5,false,(415949/500000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((126281/1000000),(477773/1000000)), ((131799/1000000),(384643/1000000)), ((572893/1000000),(868233/1000000)), ((7049/12500),(415949/500000)), ((572893/1000000),(868233/1000000)), ((75719/125000),(415949/500000)), ((6561/40000),(384643/1000000)), ((8767/40000),(125403/250000)), ((461281/1000000),(775537/1000000)), ((464289/1000000),(46237/62500)), ((148833/200000),1), ((126211/1000000),(394189/1000000)), ((157499/500000),(566409/1000000)), ((427901/500000),1)]
def cutGroup8 : List Cut := [⟨26,1,true,(65893/500000)⟩, ⟨27,1,false,(384643/1000000)⟩, ⟨0,0,true,(126281/1000000)⟩, ⟨1,1,true,(131799/1000000)⟩, ⟨2,3,true,(7049/12500)⟩, ⟨2,11,false,(394189/1000000)⟩, ⟨3,10,true,(148833/200000)⟩, ⟨4,0,false,(477773/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((126281/1000000),(477773/1000000)), ((131799/1000000),(384643/1000000)), ((572893/1000000),(4341/5000)), ((7049/12500),(415949/500000)), ((72239/125000),(868233/1000000)), ((607803/1000000),(415551/500000)), ((6561/40000),(384643/1000000)), ((8767/40000),(125403/250000)), ((461281/1000000),(775537/1000000)), ((464289/1000000),(46237/62500)), ((749521/1000000),1), ((31571/250000),(394189/1000000)), ((158803/500000),(141517/250000)), ((427901/500000),1)]
def cutGroup9 : List Cut := [⟨5,11,true,(31571/250000)⟩, ⟨6,5,true,(607803/1000000)⟩, ⟨7,12,true,(158803/500000)⟩, ⟨8,2,false,(4341/5000)⟩, ⟨8,10,true,(749521/1000000)⟩, ⟨9,4,true,(72239/125000)⟩, ⟨9,12,false,(141517/250000)⟩, ⟨10,5,false,(415551/500000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((126281/1000000),(477773/1000000)), ((131799/1000000),(384643/1000000)), ((572893/1000000),(4341/5000)), ((7049/12500),(415949/500000)), ((72239/125000),(868233/1000000)), ((607803/1000000),(415551/500000)), ((33051/200000),(76277/200000)), ((219281/1000000),(61831/125000)), ((461537/1000000),(31009/40000)), ((464289/1000000),(4617/6250)), ((749521/1000000),1), ((31571/250000),(394189/1000000)), ((158803/500000),(141517/250000)), ((171677/200000),1)]
def cutGroup10 : List Cut := [⟨10,13,true,(171677/200000)⟩, ⟨11,7,false,(61831/125000)⟩, ⟨12,9,false,(4617/6250)⟩, ⟨13,7,true,(219281/1000000)⟩, ⟨14,6,true,(33051/200000)⟩, ⟨15,6,false,(76277/200000)⟩, ⟨16,8,false,(31009/40000)⟩, ⟨17,8,true,(461537/1000000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((126281/1000000),(477773/1000000)), ((131799/1000000),(384643/1000000)), ((72239/125000),(217013/250000)), ((7049/12500),(831047/1000000)), ((72239/125000),(217013/250000)), ((607803/1000000),(415551/500000)), ((33051/200000),(76277/200000)), ((219281/1000000),(61831/125000)), ((461833/1000000),(31009/40000)), ((464393/1000000),(4617/6250)), ((749521/1000000),1), ((31571/250000),(394189/1000000)), ((158803/500000),(141517/250000)), ((171677/200000),1)]
def cutGroup11 : List Cut := [⟨18,9,true,(464393/1000000)⟩, ⟨19,8,true,(461833/1000000)⟩, ⟨20,3,false,(415551/500000)⟩, ⟨21,2,true,(72239/125000)⟩, ⟨21,4,false,(4341/5000)⟩, ⟨22,2,false,(217013/250000)⟩, ⟨23,4,false,(217013/250000)⟩, ⟨24,3,false,(831047/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨25,5,false,(831047/1000000)⟩, ⟨26,1,true,(65979/500000)⟩, ⟨27,1,false,(76277/200000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRppmmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state72, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck12
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmmmpp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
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
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hkept66 := retain_endpoints hstate65 retainChecked66
  have hstate66 := replayWithCorners_sound hs hx hr hkept66 checked66
  have hstate67 := replayWithCorners_sound hs hx hr hstate66 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hkept70 := retain_endpoints hstate69 retainChecked70
  have hstate70 := replayWithCorners_sound hs hx hr hkept70 checked70
  have hstate71 := replayWithCorners_sound hs hx hr hstate70 checked71
  have hkept72 := retain_endpoints hstate71 retainChecked72
  have hstate72 := replayWithCorners_sound hs hx hr hkept72 checked72
  exact coordinate_bounds p hbox hs hstate72


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-209036802149/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((21884231109/250000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-197045699/7812500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((428616661/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-226009060049/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-14839381/400000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-1964048211/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((421085433/6250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-196527/1000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-39935986607/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-19283736409/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-81442993869/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((2123764033/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-50572204537/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-27602699169/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht15 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨589, false, (124904823339/250000000000)⟩, ⟨146, false, (305883/500000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨138, false, (36161344969/62500000000)⟩, ⟨359, false, (275223/500000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨123, false, (305864355209/500000000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨18, false, (352383/500000)⟩, ⟨16, false, (26878718091/100000000000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨14, false, (352383/500000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨39, false, (25934911203/31250000000)⟩, ⟨37, false, (629525087053/1000000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨27, false, (5873785569/12500000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨569, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (139872235869/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (25422673071/125000000000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨289, true, (243202413273/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (279/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (201505089531/500000000000)⟩, ⟨249, true, (188764791837/500000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (185851906791/500000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (279/1000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (124904823339/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((124904823339/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,6) true (305883/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((305883/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (21390788089/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((21390788089/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (36161344969/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((36161344969/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,9) true (275223/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((275223/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (217013/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((217013/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (319207260191/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((319207260191/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (831047/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((831047/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (534865253101/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((534865253101/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (785828150349/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((785828150349/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (1192736531/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((1192736531/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (831047/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((831047/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (3853497627/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((3853497627/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (305864355209/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((305864355209/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (368047/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((368047/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (352383/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((352383/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,6) false (26878718091/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 6 false
              [(1,[5, 6]), (-1,[0, 6])] ((26878718091/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (109214658283/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((109214658283/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (704763/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((704763/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (352383/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((352383/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (77600271279/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((77600271279/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (25934911203/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((25934911203/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (629525087053/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((629525087053/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (217013/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((217013/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (469621550959/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((469621550959/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (5873785569/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((5873785569/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (61250640449/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((61250640449/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (168953/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-168953/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (139872235869/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-139872235869/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (72239/125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-72239/125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (25422673071/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-25422673071/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (142427568521/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-142427568521/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (32987/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-32987/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (243202413273/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-243202413273/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (201505089531/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-201505089531/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (188764791837/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-188764791837/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (185851906791/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-185851906791/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := earSupportTerms (3,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := earSupportTerms (2,4,5,9,1) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C48

namespace C49
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (0,4,1,6)
def clause : Clause := [[(-1,[14]), (1,[16]), (-1,[46]), (1,[146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C69

namespace C70
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C70

namespace C71
def terms : SignedPoly := earSupportTerms (8,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨2,3,5,1,9⟩
def clause : Clause := [[(-1,[235, 129]), (-1,[123, 259]), (1,[239, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨1,2,3,4,9⟩
def clause : Clause := [[(-1,[123, 149]), (1,[124, 139]), (-1,[129, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 9 0 3 5 8
def clause : Clause := [[(1,[35, 289]), (-1,[358, 29]), (-1,[58, 239]), (-1,[38, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 3 5 0 2 8 9
def clause : Clause := [[(-1,[28, 359]), (1,[289, 35]), (-1,[89, 235]), (-1,[29, 358])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 3 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 2 4 5 9 1 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (2,4,5) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (4,5,9) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C48.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C48.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C49.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel false (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    ear_support_clause hs 8 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [79, 74, 49], ⟨34, true, (389381/1000000)⟩⟩, ⟨.polynomial 1, [82, 69, 81, 70, 22], ⟨15, true, (109033/1000000)⟩⟩, ⟨.polynomial 2, [78, 68, 76, 72, 20], ⟨56, true, (32099/250000)⟩⟩, ⟨.polynomial 3, [63, 56, 62, 59, 11], ⟨246, true, (23289/125000)⟩⟩, ⟨.polynomial 4, [92, 49, 85, 65, 18], ⟨38, true, (99431/1000000)⟩⟩, ⟨.polynomial 5, [68, 53, 66, 55, 8], ⟨234, true, (136419/1000000)⟩⟩, ⟨.polynomial 6, [70, 48, 69, 50, 11], ⟨239, true, (35917/200000)⟩⟩, ⟨.polynomial 7, [6, 42, 80, 57, 26], ⟨347, true, (791/6250)⟩⟩]
def state0 : List Endpoint := [⟨347, true, (791/6250)⟩, ⟨239, true, (35917/200000)⟩, ⟨234, true, (136419/1000000)⟩, ⟨38, true, (99431/1000000)⟩, ⟨246, true, (23289/125000)⟩, ⟨56, true, (32099/250000)⟩, ⟨15, true, (109033/1000000)⟩, ⟨34, true, (389381/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [68, 42, 4, 43, 9], ⟨247, true, (2091/15625)⟩⟩, ⟨.polynomial 9, [95, 55, 90, 66, 23], ⟨57, true, (122931/1000000)⟩⟩, ⟨.polynomial 10, [91, 41, 8, 54, 15], ⟨59, true, (27349/250000)⟩⟩, ⟨.polynomial 11, [75, 42, 69, 55, 16], ⟨259, true, (79711/500000)⟩⟩, ⟨.polynomial 12, [72, 43, 67, 52, 21], ⟨149, true, (142117/1000000)⟩⟩, ⟨.polynomial 13, [8, 51, 83, 61, 31], ⟨358, true, (1047/10000)⟩⟩, ⟨.polynomial 14, [43, 102, 67, 95, 2, 93, 35], ⟨256, true, (21211/200000)⟩⟩, ⟨.polynomial 15, [79, 88, 61, 102, 72, 14, 35], ⟨237, true, (141923/1000000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (141923/1000000)⟩, ⟨256, true, (21211/200000)⟩, ⟨358, true, (1047/10000)⟩, ⟨149, true, (142117/1000000)⟩, ⟨259, true, (79711/500000)⟩, ⟨59, true, (27349/250000)⟩, ⟨57, true, (122931/1000000)⟩, ⟨247, true, (2091/15625)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [72, 87, 69, 91, 71, 90, 42], ⟨169, true, (63543/500000)⟩⟩, ⟨.polynomial 17, [92, 74, 52, 103, 90, 75, 29], ⟨17, true, (28991/200000)⟩⟩, ⟨.polynomial 18, [54, 75, 52, 76, 53, 3, 30], ⟨167, true, (118869/1000000)⟩⟩, ⟨.polynomial 19, [93, 74, 52, 104, 90, 75, 30], ⟨69, true, (46833/500000)⟩⟩, ⟨.polynomial 20, [67, 73, 51, 82, 64, 76, 22], ⟨256, true, (129059/1000000)⟩⟩, ⟨.polynomial 21, [65, 104, 10, 5, 98, 78, 44], ⟨279, true, (73691/500000)⟩⟩, ⟨.polynomial 22, [101, 0, 89, 15, 100, 75, 46], ⟨367, true, (3/25)⟩⟩, ⟨.polynomial 23, [97, 75, 89, 82, 95, 76, 47], ⟨468, true, (7127/40000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (7127/40000)⟩, ⟨367, true, (3/25)⟩, ⟨279, true, (73691/500000)⟩, ⟨256, true, (129059/1000000)⟩, ⟨69, true, (46833/500000)⟩, ⟨167, true, (118869/1000000)⟩, ⟨17, true, (28991/200000)⟩, ⟨169, true, (63543/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [91, 76, 89, 77, 90, 2, 48], ⟨678, true, (132599/1000000)⟩⟩, ⟨.polynomial 25, [85, 66, 12, 9, 80, 17, 35], ⟨137, true, (15723/100000)⟩⟩, ⟨.polynomial 26, [109, 13, 4, 101, 108, 61, 37], ⟨79, true, (32103/250000)⟩⟩, ⟨.polynomial 27, [87, 54, 14, 84, 82, 66, 37], ⟨157, true, (8491/62500)⟩⟩, ⟨.polynomial 28, [112, 102, 24], ⟨24, true, (46539/125000)⟩⟩, ⟨.polynomial 29, [113, 9, 82], ⟨29, true, (139833/500000)⟩⟩, ⟨.polynomial 30, [109, 97, 7], ⟨37, true, (153/500)⟩⟩, ⟨.polynomial 31, [104, 21, 70], ⟨45, true, (308931/1000000)⟩⟩]
def state3 : List Endpoint := [⟨45, true, (308931/1000000)⟩, ⟨37, true, (153/500)⟩, ⟨29, true, (139833/500000)⟩, ⟨24, true, (46539/125000)⟩, ⟨157, true, (8491/62500)⟩, ⟨79, true, (32103/250000)⟩, ⟨137, true, (15723/100000)⟩, ⟨678, true, (132599/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨45, true, (308931/1000000)⟩, ⟨37, true, (153/500)⟩, ⟨29, true, (139833/500000)⟩, ⟨24, true, (46539/125000)⟩, ⟨157, true, (8491/62500)⟩, ⟨79, true, (32103/250000)⟩, ⟨137, true, (15723/100000)⟩, ⟨678, true, (132599/1000000)⟩, ⟨468, true, (7127/40000)⟩, ⟨256, true, (129059/1000000)⟩, ⟨69, true, (46833/500000)⟩, ⟨167, true, (118869/1000000)⟩, ⟨17, true, (28991/200000)⟩, ⟨169, true, (63543/500000)⟩, ⟨237, true, (141923/1000000)⟩, ⟨358, true, (1047/10000)⟩, ⟨149, true, (142117/1000000)⟩, ⟨259, true, (79711/500000)⟩, ⟨59, true, (27349/250000)⟩, ⟨57, true, (122931/1000000)⟩, ⟨247, true, (2091/15625)⟩, ⟨347, true, (791/6250)⟩, ⟨234, true, (136419/1000000)⟩, ⟨246, true, (23289/125000)⟩, ⟨56, true, (32099/250000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨359, false, (275223/500000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨123, false, (305864355209/500000000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨18, false, (352383/500000)⟩, ⟨16, false, (26878718091/100000000000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨14, false, (352383/500000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨37, false, (629525087053/1000000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨27, false, (5873785569/12500000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (139872235869/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨289, true, (243202413273/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 26, 28, 29, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 92, 93, 98, 99, 100, 102, 105, 106, 111, 112, 113, 116, 117, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [80, 12, 55], ⟨14, true, (66191/200000)⟩⟩, ⟨.polynomial 33, [82, 77, 9], ⟨48, true, (14567/40000)⟩⟩, ⟨.polynomial 34, [82, 7, 54], ⟨49, true, (78603/250000)⟩⟩, ⟨.polynomial 35, [80, 79, 10], ⟨78, true, (318599/1000000)⟩⟩, ⟨.polynomial 36, [18, 77, 68], ⟨235, true, (327923/1000000)⟩⟩, ⟨.polynomial 37, [39, 25, 60], ⟨127, false, (604223/1000000)⟩⟩, ⟨.polynomial 38, [78, 77, 17], ⟨127, true, (304869/1000000)⟩⟩, ⟨.polynomial 39, [79, 77, 20], ⟨129, true, (156543/500000)⟩⟩]
def state4 : List Endpoint := [⟨129, true, (156543/500000)⟩, ⟨127, true, (304869/1000000)⟩, ⟨127, false, (604223/1000000)⟩, ⟨235, true, (327923/1000000)⟩, ⟨78, true, (318599/1000000)⟩, ⟨49, true, (78603/250000)⟩, ⟨48, true, (14567/40000)⟩, ⟨14, true, (66191/200000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [29, 68, 60], ⟨349, true, (3907/12500)⟩⟩, ⟨.polynomial 41, [64, 63, 20], ⟨146, true, (304869/1000000)⟩⟩, ⟨.polynomial 42, [60, 59, 17], ⟨568, true, (318599/1000000)⟩⟩, ⟨.polynomial 43, [10, 54], ⟨15, true, (32529/250000)⟩⟩, ⟨.polynomial 44, [4, 6], ⟨179, true, (25633/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [60, 84, 90, 98, 91, 5, 0], ⟨169, true, (143517/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [60, 84, 24, 99, 98, 9, 77], ⟨356, true, (18547/50000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [61, 85, 25, 100, 16, 29, 75], ⟨367, true, (72469/500000)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (72469/500000)⟩, ⟨356, true, (18547/50000)⟩, ⟨169, true, (143517/1000000)⟩, ⟨179, true, (25633/200000)⟩, ⟨15, true, (32529/250000)⟩, ⟨568, true, (318599/1000000)⟩, ⟨146, true, (304869/1000000)⟩, ⟨349, true, (3907/12500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 1, 40, 98, 14, 82, 73], ⟨468, true, (208879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [61, 1, 94, 99, 5, 82, 21], ⟨156, true, (197117/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [60, 73, 30, 98, 59, 56], ⟨78, false, (305883/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [61, 74, 31, 99, 22, 93], ⟨247, true, (140709/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [61, 3, 96, 101, 20, 99], ⟨56, true, (66173/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [62, 4, 97, 102, 66, 89, 36], ⟨356, false, (60773/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [62, 11, 98, 1, 109, 17, 97], ⟨236, true, (23601/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [63, 72, 19, 42, 110, 18, 98], ⟨237, true, (22333/125000)⟩⟩]
def state6 : List Endpoint := [⟨237, true, (22333/125000)⟩, ⟨236, true, (23601/200000)⟩, ⟨356, false, (60773/100000)⟩, ⟨56, true, (66173/500000)⟩, ⟨247, true, (140709/1000000)⟩, ⟨78, false, (305883/500000)⟩, ⟨156, true, (197117/1000000)⟩, ⟨468, true, (208879/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [61, 88, 97, 0, 16, 85, 75], ⟨179, true, (361/2500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [61, 87, 97, 2, 42, 88, 76], ⟨569, true, (1051/8000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [61, 84, 99, 6, 28, 23, 44], ⟨79, true, (166003/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [62, 85, 100, 7, 97, 80, 1], ⟨679, true, (129813/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [62, 83, 21, 8, 45, 84, 79], ⟨579, true, (100433/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [60, 15, 99, 101, 51, 96, 20], ⟨346, true, (15149/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [61, 16, 100, 102, 64, 46], ⟨146, false, (517339/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [62, 17, 101, 103, 104, 35, 2], ⟨567, true, (6359/62500)⟩⟩]
def state7 : List Endpoint := [⟨567, true, (6359/62500)⟩, ⟨146, false, (517339/1000000)⟩, ⟨346, true, (15149/62500)⟩, ⟨579, true, (100433/1000000)⟩, ⟨679, true, (129813/1000000)⟩, ⟨79, true, (166003/1000000)⟩, ⟨569, true, (1051/8000)⟩, ⟨179, true, (361/2500)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨567, true, (6359/62500)⟩, ⟨146, false, (517339/1000000)⟩, ⟨346, true, (15149/62500)⟩, ⟨679, true, (129813/1000000)⟩, ⟨79, true, (166003/1000000)⟩, ⟨179, true, (361/2500)⟩, ⟨237, true, (22333/125000)⟩, ⟨236, true, (23601/200000)⟩, ⟨356, false, (60773/100000)⟩, ⟨56, true, (66173/500000)⟩, ⟨78, false, (305883/500000)⟩, ⟨156, true, (197117/1000000)⟩, ⟨468, true, (208879/1000000)⟩, ⟨367, true, (72469/500000)⟩, ⟨169, true, (143517/1000000)⟩, ⟨15, true, (32529/250000)⟩, ⟨146, true, (304869/1000000)⟩, ⟨78, true, (318599/1000000)⟩, ⟨14, true, (66191/200000)⟩, ⟨137, true, (15723/100000)⟩, ⟨256, true, (129059/1000000)⟩, ⟨358, true, (1047/10000)⟩, ⟨347, true, (791/6250)⟩, ⟨246, true, (23289/125000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨359, false, (275223/500000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨18, false, (352383/500000)⟩, ⟨16, false, (26878718091/100000000000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨37, false, (629525087053/1000000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨289, true, (243202413273/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 20, 22, 28, 31, 38, 41, 47, 53, 55, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 71, 72, 73, 75, 76, 77, 78, 80, 81, 83, 84, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [29, 49, 19, 22, 56, 50, 46], ⟨579, true, (56907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [29, 48, 55, 23, 75, 19, 71], ⟨17, true, (77379/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [30, 49, 56, 24, 9, 25, 65], ⟨267, true, (22047/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [31, 50, 57, 25, 58, 19, 17], ⟨167, true, (66939/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 4, 17, 61, 79, 13], ⟨57, true, (136439/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 1, 53, 54, 65, 7], ⟨347, true, (72993/500000)⟩⟩, ⟨.polynomial 45, [81, 32], ⟨39, true, (198991/500000)⟩⟩, ⟨.polynomial 46, [73, 37], ⟨249, true, (406361/1000000)⟩⟩]
def state8 : List Endpoint := [⟨249, true, (406361/1000000)⟩, ⟨39, true, (198991/500000)⟩, ⟨347, true, (72993/500000)⟩, ⟨57, true, (136439/1000000)⟩, ⟨167, true, (66939/500000)⟩, ⟨267, true, (22047/200000)⟩, ⟨17, true, (77379/500000)⟩, ⟨579, true, (56907/500000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [77, 8], ⟨35, true, (350797/500000)⟩⟩, ⟨.polynomial 48, [78, 9], ⟨58, true, (350797/500000)⟩⟩, ⟨.polynomial 49, [7, 58], ⟨124, true, (142017/200000)⟩⟩, ⟨.polynomial 50, [87, 20, 31], ⟨25, true, (70881/200000)⟩⟩, ⟨.polynomial 51, [88, 81, 9], ⟨27, true, (59247/200000)⟩⟩, ⟨.polynomial 52, [86, 82, 26], ⟨37, true, (165469/500000)⟩⟩, ⟨.polynomial 53, [85, 9, 66], ⟨45, true, (322439/1000000)⟩⟩, ⟨.polynomial 54, [86, 13, 64], ⟨14, true, (170379/500000)⟩⟩]
def state9 : List Endpoint := [⟨14, true, (170379/500000)⟩, ⟨45, true, (322439/1000000)⟩, ⟨37, true, (165469/500000)⟩, ⟨27, true, (59247/200000)⟩, ⟨25, true, (70881/200000)⟩, ⟨124, true, (142017/200000)⟩, ⟨58, true, (350797/500000)⟩, ⟨35, true, (350797/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [88, 84, 28], ⟨48, true, (394879/1000000)⟩⟩, ⟨.polynomial 56, [88, 21, 64], ⟨49, true, (352003/1000000)⟩⟩, ⟨.polynomial 57, [24, 83, 75], ⟨235, true, (45583/125000)⟩⟩, ⟨.polynomial 58, [26, 83, 74], ⟨123, true, (60801/200000)⟩⟩, ⟨.polynomial 59, [40, 84, 31], ⟨125, true, (52397/125000)⟩⟩, ⟨.polynomial 60, [85, 84, 35], ⟨129, true, (329517/1000000)⟩⟩, ⟨.polynomial 61, [16, 76, 69], ⟨349, true, (165993/500000)⟩⟩, ⟨.polynomial 62, [80, 77, 22], ⟨359, true, (149907/500000)⟩⟩]
def state10 : List Endpoint := [⟨359, true, (149907/500000)⟩, ⟨349, true, (165993/500000)⟩, ⟨129, true, (329517/1000000)⟩, ⟨125, true, (52397/125000)⟩, ⟨123, true, (60801/200000)⟩, ⟨235, true, (45583/125000)⟩, ⟨49, true, (352003/1000000)⟩, ⟨48, true, (394879/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 63, [73, 72, 20], ⟨146, true, (159939/500000)⟩⟩, ⟨.polynomial 64, [73, 72, 28], ⟨469, true, (315813/1000000)⟩⟩, ⟨.polynomial 2, [11, 94, 98, 16, 65], ⟨56, true, (13513/100000)⟩⟩, ⟨.polynomial 3, [16, 90, 19, 91, 57], ⟨246, true, (97061/500000)⟩⟩, ⟨.polynomial 4, [106, 49, 19, 95, 63], ⟨38, true, (101869/1000000)⟩⟩, ⟨.polynomial 8, [18, 77, 1, 78, 30], ⟨247, true, (32509/200000)⟩⟩, ⟨.polynomial 10, [21, 76, 45, 6, 57], ⟨59, true, (60053/500000)⟩⟩, ⟨.polynomial 65, [22, 31, 4, 88, 39], ⟨57, true, (138137/1000000)⟩⟩]
def state11 : List Endpoint := [⟨57, true, (138137/1000000)⟩, ⟨59, true, (60053/500000)⟩, ⟨247, true, (32509/200000)⟩, ⟨38, true, (101869/1000000)⟩, ⟨246, true, (97061/500000)⟩, ⟨56, true, (13513/100000)⟩, ⟨469, true, (315813/1000000)⟩, ⟨146, true, (159939/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 11, [13, 78, 11, 8, 59], ⟨259, true, (91923/500000)⟩⟩, ⟨.polynomial 12, [22, 79, 11, 86, 64], ⟨149, true, (77441/500000)⟩⟩, ⟨.polynomial 13, [5, 85, 24, 93, 73], ⟨358, true, (13253/125000)⟩⟩, ⟨.polynomial 16, [99, 17, 98, 19, 13, 107, 79], ⟨169, true, (155217/1000000)⟩⟩, ⟨.polynomial 17, [20, 101, 85, 24, 107, 15, 70], ⟨17, true, (168083/1000000)⟩⟩, ⟨.polynomial 19, [109, 15, 11, 114, 19, 101, 70], ⟨69, true, (13951/125000)⟩⟩, ⟨.polynomial 20, [96, 101, 84, 45, 14, 102, 63], ⟨256, true, (33821/250000)⟩⟩, ⟨.polynomial 21, [15, 26, 8, 45, 32, 104, 81], ⟨279, true, (84837/500000)⟩⟩]
def state12 : List Endpoint := [⟨279, true, (84837/500000)⟩, ⟨256, true, (33821/250000)⟩, ⟨69, true, (13951/125000)⟩, ⟨17, true, (168083/1000000)⟩, ⟨169, true, (155217/1000000)⟩, ⟨358, true, (13253/125000)⟩, ⟨149, true, (77441/500000)⟩, ⟨259, true, (91923/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨279, true, (84837/500000)⟩, ⟨256, true, (33821/250000)⟩, ⟨69, true, (13951/125000)⟩, ⟨17, true, (168083/1000000)⟩, ⟨169, true, (155217/1000000)⟩, ⟨358, true, (13253/125000)⟩, ⟨149, true, (77441/500000)⟩, ⟨259, true, (91923/500000)⟩, ⟨57, true, (138137/1000000)⟩, ⟨59, true, (60053/500000)⟩, ⟨247, true, (32509/200000)⟩, ⟨56, true, (13513/100000)⟩, ⟨469, true, (315813/1000000)⟩, ⟨146, true, (159939/500000)⟩, ⟨359, true, (149907/500000)⟩, ⟨349, true, (165993/500000)⟩, ⟨129, true, (329517/1000000)⟩, ⟨123, true, (60801/200000)⟩, ⟨235, true, (45583/125000)⟩, ⟨48, true, (394879/1000000)⟩, ⟨37, true, (165469/500000)⟩, ⟨27, true, (59247/200000)⟩, ⟨124, true, (142017/200000)⟩, ⟨58, true, (350797/500000)⟩, ⟨35, true, (350797/500000)⟩, ⟨347, true, (72993/500000)⟩, ⟨579, true, (56907/500000)⟩, ⟨567, true, (6359/62500)⟩, ⟨146, false, (517339/1000000)⟩, ⟨179, true, (361/2500)⟩, ⟨237, true, (22333/125000)⟩, ⟨78, false, (305883/500000)⟩, ⟨15, true, (32529/250000)⟩, ⟨78, true, (318599/1000000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨18, false, (352383/500000)⟩, ⟨16, false, (26878718091/100000000000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨37, false, (629525087053/1000000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨289, true, (243202413273/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 20, 21, 23, 26, 27, 29, 30, 31, 34, 39, 40, 41, 45, 46, 50, 55, 57, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 116, 117, 118] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 24, [76, 70, 33, 71, 75, 0, 52], ⟨678, true, (28971/200000)⟩⟩, ⟨.polynomial 25, [23, 64, 7, 31, 17, 26, 42], ⟨137, true, (92889/500000)⟩⟩, ⟨.polynomial 27, [24, 28, 8, 75, 18, 63, 43], ⟨157, true, (164887/1000000)⟩⟩, ⟨.polynomial 66, [27, 32, 35, 66, 83, 29, 39], ⟨79, true, (16723/100000)⟩⟩, ⟨.polynomial 29, [85, 6, 75], ⟨29, true, (37201/125000)⟩⟩, ⟨.polynomial 31, [82, 13, 66], ⟨45, true, (324137/1000000)⟩⟩, ⟨.polynomial 67, [84, 52, 34], ⟨14, false, (693127/1000000)⟩⟩, ⟨.polynomial 32, [84, 10, 65], ⟨14, true, (354083/1000000)⟩⟩]
def state13 : List Endpoint := [⟨14, true, (354083/1000000)⟩, ⟨14, false, (693127/1000000)⟩, ⟨45, true, (324137/1000000)⟩, ⟨29, true, (37201/125000)⟩, ⟨79, true, (16723/100000)⟩, ⟨157, true, (164887/1000000)⟩, ⟨137, true, (92889/500000)⟩, ⟨678, true, (28971/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 34, [85, 4, 64], ⟨49, true, (35323/100000)⟩⟩, ⟨.polynomial 35, [85, 84, 8], ⟨78, true, (66171/200000)⟩⟩, ⟨.polynomial 68, [20, 10, 66], ⟨249, true, (425219/1000000)⟩⟩, ⟨.polynomial 39, [83, 82, 15], ⟨129, true, (341217/1000000)⟩⟩, ⟨.polynomial 42, [39, 66, 11], ⟨568, true, (339599/1000000)⟩⟩, ⟨.polynomial 69, [34, 44], ⟨28, true, (59541/500000)⟩⟩, ⟨.polynomial 43, [6, 63], ⟨15, true, (139209/1000000)⟩⟩, ⟨.polynomial 70, [33, 58], ⟨234, true, (144881/1000000)⟩⟩]
def state14 : List Endpoint := [⟨234, true, (144881/1000000)⟩, ⟨15, true, (139209/1000000)⟩, ⟨28, true, (59541/500000)⟩, ⟨568, true, (339599/1000000)⟩, ⟨129, true, (341217/1000000)⟩, ⟨249, true, (425219/1000000)⟩, ⟨78, true, (66171/200000)⟩, ⟨49, true, (35323/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [68, 87, 18, 97, 40, 34, 30], ⟨356, true, (394791/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [69, 88, 19, 98, 37, 47, 80], ⟨367, true, (160477/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [69, 1, 29, 97, 37, 85, 78], ⟨468, true, (115147/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [69, 1, 95, 98, 4, 85, 16], ⟨156, true, (51953/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [70, 2, 96, 99, 29, 34, 46], ⟨569, true, (28579/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [14, 79, 24, 98, 69, 66], ⟨78, false, (152551/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [70, 3, 97, 100, 16, 45], ⟨56, true, (67677/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [71, 4, 98, 101, 74, 92, 28], ⟨356, false, (121511/200000)⟩⟩]
def state15 : List Endpoint := [⟨356, false, (121511/200000)⟩, ⟨56, true, (67677/500000)⟩, ⟨78, false, (152551/250000)⟩, ⟨569, true, (28579/200000)⟩, ⟨156, true, (51953/250000)⟩, ⟨468, true, (115147/500000)⟩, ⟨367, true, (160477/1000000)⟩, ⟨356, true, (394791/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [71, 11, 99, 1, 107, 42, 98], ⟨236, true, (30479/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [72, 79, 15, 33, 108, 43, 99], ⟨237, true, (6121/31250)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [69, 87, 99, 36, 21, 17, 35], ⟨79, true, (182043/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [70, 88, 100, 37, 98, 39, 6], ⟨679, true, (69881/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [67, 32, 99, 100, 50, 17], ⟨246, true, (197401/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [68, 33, 100, 101, 13, 97, 44], ⟨346, true, (251281/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [69, 34, 101, 102, 72, 36], ⟨146, false, (6439/12500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [70, 35, 102, 103, 104, 28, 57], ⟨567, true, (54559/500000)⟩⟩]
def state16 : List Endpoint := [⟨567, true, (54559/500000)⟩, ⟨146, false, (6439/12500)⟩, ⟨346, true, (251281/1000000)⟩, ⟨246, true, (197401/1000000)⟩, ⟨679, true, (69881/500000)⟩, ⟨79, true, (182043/1000000)⟩, ⟨237, true, (6121/31250)⟩, ⟨236, true, (30479/250000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨567, true, (54559/500000)⟩, ⟨146, false, (6439/12500)⟩, ⟨346, true, (251281/1000000)⟩, ⟨246, true, (197401/1000000)⟩, ⟨679, true, (69881/500000)⟩, ⟨79, true, (182043/1000000)⟩, ⟨237, true, (6121/31250)⟩, ⟨236, true, (30479/250000)⟩, ⟨356, false, (121511/200000)⟩, ⟨56, true, (67677/500000)⟩, ⟨78, false, (152551/250000)⟩, ⟨156, true, (51953/250000)⟩, ⟨468, true, (115147/500000)⟩, ⟨367, true, (160477/1000000)⟩, ⟨15, true, (139209/1000000)⟩, ⟨28, true, (59541/500000)⟩, ⟨129, true, (341217/1000000)⟩, ⟨78, true, (66171/200000)⟩, ⟨14, true, (354083/1000000)⟩, ⟨29, true, (37201/125000)⟩, ⟨137, true, (92889/500000)⟩, ⟨279, true, (84837/500000)⟩, ⟨256, true, (33821/250000)⟩, ⟨169, true, (155217/1000000)⟩, ⟨358, true, (13253/125000)⟩, ⟨149, true, (77441/500000)⟩, ⟨259, true, (91923/500000)⟩, ⟨146, true, (159939/500000)⟩, ⟨359, true, (149907/500000)⟩, ⟨123, true, (60801/200000)⟩, ⟨124, true, (142017/200000)⟩, ⟨58, true, (350797/500000)⟩, ⟨35, true, (350797/500000)⟩, ⟨347, true, (72993/500000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨18, false, (352383/500000)⟩, ⟨16, false, (26878718091/100000000000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 17, 18, 20, 22, 24, 27, 30, 32, 33, 36, 37, 38, 39, 45, 46, 49, 54, 55, 56, 57, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [38, 56, 20, 33, 28, 57, 53], ⟨579, true, (116143/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [38, 55, 62, 34, 30, 31, 17], ⟨127, true, (371669/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [39, 56, 63, 35, 9, 5, 70], ⟨267, true, (5621/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [40, 57, 64, 36, 65, 30, 26], ⟨167, true, (140277/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 4, 17, 67, 36, 13], ⟨57, true, (73363/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 60, 61, 35, 8], ⟨247, true, (163837/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 2, 61, 62, 72, 8], ⟨347, true, (74111/500000)⟩⟩, ⟨.polynomial 71, [38, 41], ⟨89, true, (429969/1000000)⟩⟩]
def state17 : List Endpoint := [⟨89, true, (429969/1000000)⟩, ⟨347, true, (74111/500000)⟩, ⟨247, true, (163837/1000000)⟩, ⟨57, true, (73363/500000)⟩, ⟨167, true, (140277/1000000)⟩, ⟨267, true, (5621/50000)⟩, ⟨127, true, (371669/1000000)⟩, ⟨579, true, (116143/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 47, [81, 8], ⟨35, true, (88621/125000)⟩⟩, ⟨.polynomial 48, [82, 9], ⟨58, true, (88621/125000)⟩⟩, ⟨.polynomial 49, [7, 65], ⟨124, true, (71227/100000)⟩⟩, ⟨.polynomial 50, [88, 20, 33], ⟨25, true, (181819/500000)⟩⟩, ⟨.polynomial 51, [89, 85, 9], ⟨27, true, (14921/50000)⟩⟩, ⟨.polynomial 52, [89, 86, 26], ⟨37, true, (346477/1000000)⟩⟩, ⟨.polynomial 53, [88, 9, 73], ⟨45, true, (166363/500000)⟩⟩, ⟨.polynomial 55, [90, 87, 27], ⟨48, true, (208147/500000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (208147/500000)⟩, ⟨45, true, (166363/500000)⟩, ⟨37, true, (346477/1000000)⟩, ⟨27, true, (14921/50000)⟩, ⟨25, true, (181819/500000)⟩, ⟨124, true, (71227/100000)⟩, ⟨58, true, (88621/125000)⟩, ⟨35, true, (88621/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 56, [90, 21, 70], ⟨49, true, (368043/1000000)⟩⟩, ⟨.polynomial 57, [23, 87, 80], ⟨235, true, (23867/62500)⟩⟩, ⟨.polynomial 58, [25, 87, 80], ⟨123, true, (76979/250000)⟩⟩, ⟨.polynomial 72, [13, 40, 73], ⟨249, true, (426511/1000000)⟩⟩, ⟨.polynomial 59, [42, 89, 31], ⟨125, true, (6814/15625)⟩⟩, ⟨.polynomial 61, [14, 82, 75], ⟨349, true, (167111/500000)⟩⟩, ⟨.polynomial 62, [85, 83, 21], ⟨359, true, (302143/1000000)⟩⟩, ⟨.polynomial 63, [79, 78, 19], ⟨146, true, (326277/1000000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (326277/1000000)⟩, ⟨359, true, (302143/1000000)⟩, ⟨349, true, (167111/500000)⟩, ⟨125, true, (6814/15625)⟩, ⟨249, true, (426511/1000000)⟩, ⟨123, true, (76979/250000)⟩, ⟨235, true, (23867/62500)⟩, ⟨49, true, (368043/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 64, [79, 78, 28], ⟨469, true, (162881/500000)⟩⟩, ⟨.polynomial 2, [10, 97, 100, 15, 73], ⟨56, true, (137461/1000000)⟩⟩, ⟨.polynomial 73, [8, 42, 7, 52, 66], ⟨239, true, (237851/1000000)⟩⟩, ⟨.polynomial 3, [16, 95, 7, 96, 66], ⟨246, true, (99003/500000)⟩⟩, ⟨.polynomial 4, [107, 52, 19, 99, 72], ⟨38, true, (12871/125000)⟩⟩, ⟨.polynomial 8, [18, 84, 1, 85, 30], ⟨247, true, (164341/1000000)⟩⟩, ⟨.polynomial 10, [21, 83, 44, 7, 66], ⟨59, true, (12441/100000)⟩⟩, ⟨.polynomial 65, [22, 31, 5, 94, 39], ⟨57, true, (148373/1000000)⟩⟩]
def state20 : List Endpoint := [⟨57, true, (148373/1000000)⟩, ⟨59, true, (12441/100000)⟩, ⟨247, true, (164341/1000000)⟩, ⟨38, true, (12871/125000)⟩, ⟨246, true, (99003/500000)⟩, ⟨239, true, (237851/1000000)⟩, ⟨56, true, (137461/1000000)⟩, ⟨469, true, (162881/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 74, [0, 56, 22, 95, 82], ⟨578, true, (47039/500000)⟩⟩, ⟨.polynomial 11, [15, 86, 12, 10, 69], ⟨259, true, (3011/15625)⟩⟩, ⟨.polynomial 75, [15, 59, 50, 100, 76], ⟨139, true, (291301/1000000)⟩⟩, ⟨.polynomial 12, [24, 88, 51, 95, 75], ⟨149, true, (19707/125000)⟩⟩, ⟨.polynomial 13, [7, 94, 26, 101, 84], ⟨358, true, (53571/500000)⟩⟩, ⟨.polynomial 16, [106, 20, 105, 55, 53, 112, 89], ⟨169, true, (40363/250000)⟩⟩, ⟨.polynomial 17, [56, 108, 94, 26, 112, 17, 81], ⟨17, true, (87019/500000)⟩⟩, ⟨.polynomial 19, [114, 55, 14, 117, 22, 108, 81], ⟨69, true, (57913/500000)⟩⟩]
def state21 : List Endpoint := [⟨69, true, (57913/500000)⟩, ⟨17, true, (87019/500000)⟩, ⟨169, true, (40363/250000)⟩, ⟨358, true, (53571/500000)⟩, ⟨149, true, (19707/125000)⟩, ⟨139, true, (291301/1000000)⟩, ⟨259, true, (3011/15625)⟩, ⟨578, true, (47039/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨69, true, (57913/500000)⟩, ⟨17, true, (87019/500000)⟩, ⟨169, true, (40363/250000)⟩, ⟨358, true, (53571/500000)⟩, ⟨149, true, (19707/125000)⟩, ⟨139, true, (291301/1000000)⟩, ⟨259, true, (3011/15625)⟩, ⟨578, true, (47039/500000)⟩, ⟨57, true, (148373/1000000)⟩, ⟨59, true, (12441/100000)⟩, ⟨247, true, (164341/1000000)⟩, ⟨38, true, (12871/125000)⟩, ⟨239, true, (237851/1000000)⟩, ⟨56, true, (137461/1000000)⟩, ⟨469, true, (162881/500000)⟩, ⟨146, true, (326277/1000000)⟩, ⟨359, true, (302143/1000000)⟩, ⟨349, true, (167111/500000)⟩, ⟨123, true, (76979/250000)⟩, ⟨235, true, (23867/62500)⟩, ⟨49, true, (368043/1000000)⟩, ⟨48, true, (208147/500000)⟩, ⟨37, true, (346477/1000000)⟩, ⟨27, true, (14921/50000)⟩, ⟨124, true, (71227/100000)⟩, ⟨58, true, (88621/125000)⟩, ⟨35, true, (88621/125000)⟩, ⟨89, true, (429969/1000000)⟩, ⟨347, true, (74111/500000)⟩, ⟨127, true, (371669/1000000)⟩, ⟨579, true, (116143/1000000)⟩, ⟨567, true, (54559/500000)⟩, ⟨146, false, (6439/12500)⟩, ⟨237, true, (6121/31250)⟩, ⟨236, true, (30479/250000)⟩, ⟨78, false, (152551/250000)⟩, ⟨28, true, (59541/500000)⟩, ⟨129, true, (341217/1000000)⟩, ⟨78, true, (66171/200000)⟩, ⟨29, true, (37201/125000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨18, false, (352383/500000)⟩, ⟨16, false, (26878718091/100000000000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 21, 22, 23, 24, 26, 27, 29, 30, 31, 32, 33, 38, 39, 40, 41, 46, 47, 50, 55, 56, 57, 59, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.polynomial 20, [70, 74, 59, 34, 16, 75, 41], ⟨256, true, (34033/250000)⟩⟩, ⟨.polynomial 76, [60, 34, 6, 77, 17, 30, 43], ⟨279, true, (4539/25000)⟩⟩, ⟨.polynomial 77, [5, 41, 27, 14, 13, 8, 58], ⟨289, true, (63463/250000)⟩⟩, ⟨.polynomial 24, [82, 0, 41, 77, 81, 1, 60], ⟨678, true, (30349/200000)⟩⟩, ⟨.polynomial 78, [40, 20, 31, 23, 43, 7, 60], ⟨289, true, (267333/1000000)⟩⟩, ⟨.polynomial 25, [29, 72, 9, 38, 42, 33, 52], ⟨137, true, (38697/200000)⟩⟩, ⟨.polynomial 27, [30, 36, 10, 82, 43, 71, 53], ⟨157, true, (169149/1000000)⟩⟩, ⟨.polynomial 29, [90, 7, 81], ⟨29, true, (150913/500000)⟩⟩]
def state22 : List Endpoint := [⟨29, true, (150913/500000)⟩, ⟨157, true, (169149/1000000)⟩, ⟨137, true, (38697/200000)⟩, ⟨289, true, (267333/1000000)⟩, ⟨678, true, (30349/200000)⟩, ⟨289, true, (63463/250000)⟩, ⟨279, true, (4539/25000)⟩, ⟨256, true, (34033/250000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 79, [64, 16, 77], ⟨37, false, (626679/1000000)⟩⟩, ⟨.polynomial 31, [89, 17, 74], ⟨45, true, (334373/1000000)⟩⟩, ⟨.polynomial 67, [91, 62, 42], ⟨14, false, (172727/250000)⟩⟩, ⟨.polynomial 32, [91, 12, 73], ⟨14, true, (180019/500000)⟩⟩, ⟨.polynomial 35, [91, 90, 8], ⟨78, true, (67549/200000)⟩⟩, ⟨.polynomial 68, [23, 11, 73], ⟨249, true, (438901/1000000)⟩⟩, ⟨.polynomial 39, [89, 88, 16], ⟨129, true, (86863/250000)⟩⟩, ⟨.polynomial 42, [46, 22, 11], ⟨568, true, (354941/1000000)⟩⟩]
def state23 : List Endpoint := [⟨568, true, (354941/1000000)⟩, ⟨129, true, (86863/250000)⟩, ⟨249, true, (438901/1000000)⟩, ⟨78, true, (67549/200000)⟩, ⟨14, true, (180019/500000)⟩, ⟨14, false, (172727/250000)⟩, ⟨45, true, (334373/1000000)⟩, ⟨37, false, (626679/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 69, [39, 51], ⟨28, true, (3763/31250)⟩⟩, ⟨.polynomial 43, [5, 72], ⟨15, true, (2831/20000)⟩⟩, ⟨.polynomial 70, [37, 67], ⟨234, true, (75859/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [76, 93, 19, 102, 45, 38, 35], ⟨356, true, (402371/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [77, 94, 20, 103, 42, 53, 87], ⟨367, true, (21071/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [77, 1, 34, 103, 42, 92, 85], ⟨468, true, (242857/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [78, 91, 30, 44, 47, 25], ⟨578, true, (94269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [14, 2, 102, 105, 5, 93, 16], ⟨156, true, (105201/500000)⟩⟩]
def state24 : List Endpoint := [⟨156, true, (105201/500000)⟩, ⟨578, true, (94269/1000000)⟩, ⟨468, true, (242857/1000000)⟩, ⟨367, true, (21071/125000)⟩, ⟨356, true, (402371/1000000)⟩, ⟨234, true, (75859/500000)⟩, ⟨15, true, (2831/20000)⟩, ⟨28, true, (3763/31250)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [15, 3, 103, 106, 33, 40, 54], ⟨569, true, (145969/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [14, 87, 26, 105, 79, 76], ⟨78, false, (6099/10000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [80, 4, 104, 107, 16, 51], ⟨56, true, (68839/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [81, 5, 105, 108, 83, 100, 30], ⟨356, false, (607407/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [81, 12, 106, 1, 113, 47, 105], ⟨236, true, (30937/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [82, 6, 16, 37, 114, 48, 106], ⟨237, true, (102333/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [79, 95, 106, 40, 22, 50, 39], ⟨79, true, (187919/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [80, 96, 107, 41, 105, 45, 6], ⟨679, true, (142227/1000000)⟩⟩]
def state25 : List Endpoint := [⟨679, true, (142227/1000000)⟩, ⟨79, true, (187919/1000000)⟩, ⟨237, true, (102333/500000)⟩, ⟨236, true, (30937/250000)⟩, ⟨356, false, (607407/1000000)⟩, ⟨56, true, (68839/500000)⟩, ⟨78, false, (6099/10000)⟩, ⟨569, true, (145969/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨679, true, (142227/1000000)⟩, ⟨79, true, (187919/1000000)⟩, ⟨237, true, (102333/500000)⟩, ⟨236, true, (30937/250000)⟩, ⟨356, false, (607407/1000000)⟩, ⟨56, true, (68839/500000)⟩, ⟨78, false, (6099/10000)⟩, ⟨156, true, (105201/500000)⟩, ⟨468, true, (242857/1000000)⟩, ⟨367, true, (21071/125000)⟩, ⟨234, true, (75859/500000)⟩, ⟨15, true, (2831/20000)⟩, ⟨28, true, (3763/31250)⟩, ⟨129, true, (86863/250000)⟩, ⟨249, true, (438901/1000000)⟩, ⟨78, true, (67549/200000)⟩, ⟨14, true, (180019/500000)⟩, ⟨29, true, (150913/500000)⟩, ⟨157, true, (169149/1000000)⟩, ⟨137, true, (38697/200000)⟩, ⟨289, true, (267333/1000000)⟩, ⟨279, true, (4539/25000)⟩, ⟨256, true, (34033/250000)⟩, ⟨169, true, (40363/250000)⟩, ⟨358, true, (53571/500000)⟩, ⟨149, true, (19707/125000)⟩, ⟨146, true, (326277/1000000)⟩, ⟨359, true, (302143/1000000)⟩, ⟨349, true, (167111/500000)⟩, ⟨123, true, (76979/250000)⟩, ⟨124, true, (71227/100000)⟩, ⟨58, true, (88621/125000)⟩, ⟨35, true, (88621/125000)⟩, ⟨347, true, (74111/500000)⟩, ⟨579, true, (116143/1000000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 13, 14, 15, 17, 18, 19, 20, 24, 25, 26, 27, 30, 31, 34, 35, 36, 47, 48, 49, 50, 56, 57, 58, 60, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [40, 23, 67, 68, 30, 14], ⟨246, true, (1251/6250)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [41, 24, 68, 69, 11, 66, 29], ⟨346, true, (256129/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [42, 25, 69, 70, 45, 27], ⟨146, false, (514637/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [43, 26, 70, 71, 72, 21, 37], ⟨567, true, (13783/125000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [43, 59, 23, 37, 31, 60, 56], ⟨579, true, (29101/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [43, 58, 65, 38, 34, 35, 18], ⟨127, true, (187999/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [44, 59, 66, 39, 9, 5, 73], ⟨267, true, (113089/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [45, 60, 67, 40, 68, 33, 30], ⟨167, true, (71437/500000)⟩⟩]
def state26 : List Endpoint := [⟨167, true, (71437/500000)⟩, ⟨267, true, (113089/1000000)⟩, ⟨127, true, (187999/500000)⟩, ⟨579, true, (29101/250000)⟩, ⟨567, true, (13783/125000)⟩, ⟨146, false, (514637/1000000)⟩, ⟨346, true, (256129/1000000)⟩, ⟨246, true, (1251/6250)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 4, 17, 70, 40, 13], ⟨57, true, (7489/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 63, 64, 39, 8], ⟨247, true, (32977/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 2, 64, 65, 75, 8], ⟨347, true, (149237/1000000)⟩⟩, ⟨.polynomial 71, [42, 46], ⟨89, true, (54311/125000)⟩⟩, ⟨.polynomial 47, [84, 8], ⟨35, true, (355057/500000)⟩⟩, ⟨.polynomial 48, [85, 9], ⟨58, true, (355057/500000)⟩⟩, ⟨.polynomial 49, [7, 68], ⟨124, true, (712939/1000000)⟩⟩, ⟨.polynomial 50, [91, 20, 37], ⟨25, true, (36681/100000)⟩⟩]
def state27 : List Endpoint := [⟨25, true, (36681/100000)⟩, ⟨124, true, (712939/1000000)⟩, ⟨58, true, (355057/500000)⟩, ⟨35, true, (355057/500000)⟩, ⟨89, true, (54311/125000)⟩, ⟨347, true, (149237/1000000)⟩, ⟨247, true, (32977/200000)⟩, ⟨57, true, (7489/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 51, [92, 88, 9], ⟨27, true, (299089/1000000)⟩⟩, ⟨.polynomial 52, [92, 89, 26], ⟨37, true, (44321/125000)⟩⟩, ⟨.polynomial 53, [91, 9, 76], ⟨45, true, (16789/50000)⟩⟩, ⟨.polynomial 55, [93, 90, 27], ⟨48, true, (428857/1000000)⟩⟩, ⟨.polynomial 56, [93, 21, 73], ⟨49, true, (373919/1000000)⟩⟩, ⟨.polynomial 57, [23, 90, 83], ⟨235, true, (195333/500000)⟩⟩, ⟨.polynomial 58, [25, 90, 83], ⟨123, true, (77437/250000)⟩⟩, ⟨.polynomial 72, [13, 44, 76], ⟨249, true, (87889/200000)⟩⟩]
def state28 : List Endpoint := [⟨249, true, (87889/200000)⟩, ⟨123, true, (77437/250000)⟩, ⟨235, true, (195333/500000)⟩, ⟨49, true, (373919/1000000)⟩, ⟨48, true, (428857/1000000)⟩, ⟨45, true, (16789/50000)⟩, ⟨37, true, (44321/125000)⟩, ⟨27, true, (299089/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 59, [46, 92, 31], ⟨125, true, (219767/500000)⟩⟩, ⟨.polynomial 61, [14, 85, 78], ⟨349, true, (335237/1000000)⟩⟩, ⟨.polynomial 62, [88, 86, 21], ⟨359, true, (75601/250000)⟩⟩, ⟨.polynomial 63, [82, 81, 19], ⟨146, true, (164437/500000)⟩⟩, ⟨.polynomial 64, [82, 81, 28], ⟨469, true, (328227/1000000)⟩⟩, ⟨.polynomial 2, [10, 100, 103, 15, 76], ⟨56, true, (27603/200000)⟩⟩, ⟨.polynomial 3, [15, 97, 6, 98, 70], ⟨246, true, (200371/1000000)⟩⟩, ⟨.polynomial 4, [109, 55, 18, 101, 76], ⟨38, true, (51627/500000)⟩⟩]
def state29 : List Endpoint := [⟨38, true, (51627/500000)⟩, ⟨246, true, (200371/1000000)⟩, ⟨56, true, (27603/200000)⟩, ⟨469, true, (328227/1000000)⟩, ⟨146, true, (164437/500000)⟩, ⟨359, true, (75601/250000)⟩, ⟨349, true, (335237/1000000)⟩, ⟨125, true, (219767/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 8, [17, 86, 1, 87, 29], ⟨247, true, (41261/250000)⟩⟩, ⟨.polynomial 10, [20, 85, 44, 6, 70], ⟨59, true, (12539/100000)⟩⟩, ⟨.polynomial 65, [21, 30, 4, 96, 38], ⟨57, true, (3751/25000)⟩⟩, ⟨.polynomial 74, [0, 59, 21, 97, 84], ⟨578, true, (47299/500000)⟩⟩, ⟨.polynomial 75, [13, 61, 49, 101, 79], ⟨139, true, (296951/1000000)⟩⟩, ⟨.polynomial 12, [22, 89, 50, 96, 78], ⟨149, true, (6363/40000)⟩⟩, ⟨.polynomial 13, [6, 95, 24, 102, 85], ⟨358, true, (107331/1000000)⟩⟩, ⟨.polynomial 16, [107, 18, 106, 55, 52, 113, 90], ⟨169, true, (32839/200000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (32839/200000)⟩, ⟨358, true, (107331/1000000)⟩, ⟨149, true, (6363/40000)⟩, ⟨139, true, (296951/1000000)⟩, ⟨578, true, (47299/500000)⟩, ⟨57, true, (3751/25000)⟩, ⟨59, true, (12539/100000)⟩, ⟨247, true, (41261/250000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨169, true, (32839/200000)⟩, ⟨358, true, (107331/1000000)⟩, ⟨149, true, (6363/40000)⟩, ⟨139, true, (296951/1000000)⟩, ⟨578, true, (47299/500000)⟩, ⟨57, true, (3751/25000)⟩, ⟨59, true, (12539/100000)⟩, ⟨247, true, (41261/250000)⟩, ⟨38, true, (51627/500000)⟩, ⟨56, true, (27603/200000)⟩, ⟨469, true, (328227/1000000)⟩, ⟨146, true, (164437/500000)⟩, ⟨359, true, (75601/250000)⟩, ⟨349, true, (335237/1000000)⟩, ⟨125, true, (219767/500000)⟩, ⟨123, true, (77437/250000)⟩, ⟨235, true, (195333/500000)⟩, ⟨49, true, (373919/1000000)⟩, ⟨48, true, (428857/1000000)⟩, ⟨37, true, (44321/125000)⟩, ⟨27, true, (299089/1000000)⟩, ⟨25, true, (36681/100000)⟩, ⟨124, true, (712939/1000000)⟩, ⟨58, true, (355057/500000)⟩, ⟨35, true, (355057/500000)⟩, ⟨89, true, (54311/125000)⟩, ⟨347, true, (149237/1000000)⟩, ⟨127, true, (187999/500000)⟩, ⟨579, true, (29101/250000)⟩, ⟨567, true, (13783/125000)⟩, ⟨237, true, (102333/500000)⟩, ⟨236, true, (30937/250000)⟩, ⟨78, false, (6099/10000)⟩, ⟨28, true, (3763/31250)⟩, ⟨129, true, (86863/250000)⟩, ⟨78, true, (67549/200000)⟩, ⟨14, true, (180019/500000)⟩, ⟨29, true, (150913/500000)⟩, ⟨289, true, (267333/1000000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36, 42, 43, 46, 52, 53, 55, 56, 57, 60, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 17, [36, 73, 59, 21, 77, 14, 48], ⟨17, true, (175933/1000000)⟩⟩, ⟨.polynomial 19, [79, 35, 11, 82, 18, 73, 48], ⟨69, true, (117457/1000000)⟩⟩, ⟨.polynomial 20, [69, 73, 58, 33, 14, 74, 42], ⟨256, true, (4263/31250)⟩⟩, ⟨.polynomial 76, [59, 33, 6, 76, 15, 30, 44], ⟨279, true, (23091/125000)⟩⟩, ⟨.polynomial 24, [80, 42, 39, 75, 79, 0, 58], ⟨678, true, (78203/500000)⟩⟩, ⟨.polynomial 78, [38, 17, 30, 21, 42, 6, 58], ⟨289, true, (274809/1000000)⟩⟩, ⟨.polynomial 25, [28, 70, 8, 36, 40, 32, 52], ⟨137, true, (49359/250000)⟩⟩, ⟨.polynomial 27, [29, 35, 9, 80, 41, 69, 53], ⟨157, true, (170427/1000000)⟩⟩]
def state31 : List Endpoint := [⟨157, true, (170427/1000000)⟩, ⟨137, true, (49359/250000)⟩, ⟨289, true, (274809/1000000)⟩, ⟨678, true, (78203/500000)⟩, ⟨279, true, (23091/125000)⟩, ⟨256, true, (4263/31250)⟩, ⟨69, true, (117457/1000000)⟩, ⟨17, true, (175933/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 29, [88, 6, 79], ⟨29, true, (303457/1000000)⟩⟩, ⟨.polynomial 79, [62, 14, 75], ⟨37, false, (156253/250000)⟩⟩, ⟨.polynomial 31, [87, 15, 72], ⟨45, true, (8401/25000)⟩⟩, ⟨.polynomial 32, [88, 10, 70], ⟨14, true, (361933/1000000)⟩⟩, ⟨.polynomial 35, [88, 87, 7], ⟨78, true, (171203/500000)⟩⟩, ⟨.polynomial 68, [20, 9, 70], ⟨249, true, (110693/250000)⟩⟩, ⟨.polynomial 39, [86, 85, 14], ⟨129, true, (70039/200000)⟩⟩, ⟨.polynomial 42, [44, 19, 10], ⟨568, true, (90317/250000)⟩⟩]
def state32 : List Endpoint := [⟨568, true, (90317/250000)⟩, ⟨129, true, (70039/200000)⟩, ⟨249, true, (110693/250000)⟩, ⟨78, true, (171203/500000)⟩, ⟨14, true, (361933/1000000)⟩, ⟨45, true, (8401/25000)⟩, ⟨37, false, (156253/250000)⟩, ⟨29, true, (303457/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 69, [36, 48], ⟨28, true, (4831/40000)⟩⟩, ⟨.polynomial 43, [5, 69], ⟨15, true, (28459/200000)⟩⟩, ⟨.polynomial 70, [34, 66], ⟨234, true, (38803/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [73, 90, 17, 99, 43, 35, 31], ⟨356, true, (202609/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [74, 91, 18, 100, 39, 50, 84], ⟨367, true, (172727/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [74, 1, 30, 100, 29, 71], ⟨68, false, (310523/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 2, 31, 101, 40, 90, 83], ⟨468, true, (124891/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [76, 89, 28, 42, 46, 24], ⟨578, true, (9463/100000)⟩⟩]
def state33 : List Endpoint := [⟨578, true, (9463/100000)⟩, ⟨468, true, (124891/500000)⟩, ⟨68, false, (310523/1000000)⟩, ⟨367, true, (172727/1000000)⟩, ⟨356, true, (202609/500000)⟩, ⟨234, true, (38803/250000)⟩, ⟨15, true, (28459/200000)⟩, ⟨28, true, (4831/40000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [14, 3, 100, 103, 6, 91, 16], ⟨156, true, (211299/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [15, 4, 101, 104, 31, 37, 53], ⟨569, true, (146563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [77, 3, 101, 104, 15, 49], ⟨56, true, (138049/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [78, 4, 102, 105, 80, 97, 28], ⟨356, false, (303691/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [78, 12, 103, 1, 110, 44, 102], ⟨236, true, (31171/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [79, 5, 16, 34, 111, 45, 103], ⟨237, true, (104827/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [78, 92, 103, 37, 21, 47, 36], ⟨79, true, (23717/125000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [79, 93, 104, 38, 102, 41, 5], ⟨679, true, (71409/500000)⟩⟩]
def state34 : List Endpoint := [⟨679, true, (71409/500000)⟩, ⟨79, true, (23717/125000)⟩, ⟨237, true, (104827/500000)⟩, ⟨236, true, (31171/250000)⟩, ⟨356, false, (303691/500000)⟩, ⟨56, true, (138049/1000000)⟩, ⟨569, true, (146563/1000000)⟩, ⟨156, true, (211299/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨679, true, (71409/500000)⟩, ⟨79, true, (23717/125000)⟩, ⟨237, true, (104827/500000)⟩, ⟨236, true, (31171/250000)⟩, ⟨356, false, (303691/500000)⟩, ⟨56, true, (138049/1000000)⟩, ⟨156, true, (211299/1000000)⟩, ⟨468, true, (124891/500000)⟩, ⟨68, false, (310523/1000000)⟩, ⟨367, true, (172727/1000000)⟩, ⟨234, true, (38803/250000)⟩, ⟨15, true, (28459/200000)⟩, ⟨28, true, (4831/40000)⟩, ⟨129, true, (70039/200000)⟩, ⟨249, true, (110693/250000)⟩, ⟨78, true, (171203/500000)⟩, ⟨14, true, (361933/1000000)⟩, ⟨29, true, (303457/1000000)⟩, ⟨157, true, (170427/1000000)⟩, ⟨137, true, (49359/250000)⟩, ⟨289, true, (274809/1000000)⟩, ⟨279, true, (23091/125000)⟩, ⟨256, true, (4263/31250)⟩, ⟨169, true, (32839/200000)⟩, ⟨358, true, (107331/1000000)⟩, ⟨149, true, (6363/40000)⟩, ⟨38, true, (51627/500000)⟩, ⟨146, true, (164437/500000)⟩, ⟨359, true, (75601/250000)⟩, ⟨349, true, (335237/1000000)⟩, ⟨123, true, (77437/250000)⟩, ⟨124, true, (712939/1000000)⟩, ⟨58, true, (355057/500000)⟩, ⟨35, true, (355057/500000)⟩, ⟨347, true, (149237/1000000)⟩, ⟨579, true, (29101/250000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 23, 24, 25, 26, 28, 29, 32, 33, 34, 40, 43, 44, 45, 47, 54, 55, 56, 58, 60, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [41, 23, 68, 69, 31, 14], ⟨246, true, (200949/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [42, 24, 69, 70, 11, 67, 30], ⟨346, true, (51717/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [43, 25, 70, 71, 46, 27], ⟨146, false, (514391/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [44, 26, 71, 72, 73, 21, 38], ⟨567, true, (27633/250000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [44, 60, 23, 38, 32, 61, 57], ⟨579, true, (116433/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [44, 59, 66, 39, 35, 36, 18], ⟨127, true, (377937/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [45, 60, 67, 40, 9, 5, 74], ⟨267, true, (5667/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [46, 61, 68, 41, 69, 34, 30], ⟨167, true, (144003/1000000)⟩⟩]
def state35 : List Endpoint := [⟨167, true, (144003/1000000)⟩, ⟨267, true, (5667/50000)⟩, ⟨127, true, (377937/1000000)⟩, ⟨579, true, (116433/1000000)⟩, ⟨567, true, (27633/250000)⟩, ⟨146, false, (514391/1000000)⟩, ⟨346, true, (51717/200000)⟩, ⟨246, true, (200949/1000000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 4, 17, 71, 41, 13], ⟨57, true, (37591/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 5, 18, 72, 35, 56, 17], ⟨78, false, (609693/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 2, 65, 66, 41, 9], ⟨247, true, (165227/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 3, 66, 67, 77, 9], ⟨347, true, (18719/125000)⟩⟩, ⟨.polynomial 71, [44, 48], ⟨89, true, (435191/1000000)⟩⟩, ⟨.polynomial 47, [86, 9], ⟨35, true, (355191/500000)⟩⟩, ⟨.polynomial 48, [87, 10], ⟨58, true, (355191/500000)⟩⟩, ⟨.polynomial 49, [8, 70], ⟨124, true, (71319/100000)⟩⟩]
def state36 : List Endpoint := [⟨124, true, (71319/100000)⟩, ⟨58, true, (355191/500000)⟩, ⟨35, true, (355191/500000)⟩, ⟨89, true, (435191/1000000)⟩, ⟨347, true, (18719/125000)⟩, ⟨247, true, (165227/1000000)⟩, ⟨78, false, (609693/1000000)⟩, ⟨57, true, (37591/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 50, [93, 21, 38], ⟨25, true, (73493/200000)⟩⟩, ⟨.polynomial 51, [94, 90, 10], ⟨27, true, (14967/50000)⟩⟩, ⟨.polynomial 52, [94, 91, 27], ⟨37, true, (358727/1000000)⟩⟩, ⟨.polynomial 53, [93, 10, 78], ⟨45, true, (84091/250000)⟩⟩, ⟨.polynomial 55, [95, 92, 27], ⟨48, true, (217891/500000)⟩⟩, ⟨.polynomial 56, [95, 22, 75], ⟨49, true, (46967/125000)⟩⟩, ⟨.polynomial 57, [24, 92, 85], ⟨235, true, (197827/500000)⟩⟩, ⟨.polynomial 58, [26, 92, 85], ⟨123, true, (77671/250000)⟩⟩]
def state37 : List Endpoint := [⟨123, true, (77671/250000)⟩, ⟨235, true, (197827/500000)⟩, ⟨49, true, (46967/125000)⟩, ⟨48, true, (217891/500000)⟩, ⟨45, true, (84091/250000)⟩, ⟨37, true, (358727/1000000)⟩, ⟨27, true, (14967/50000)⟩, ⟨25, true, (73493/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 72, [13, 45, 78], ⟨249, true, (88591/200000)⟩⟩, ⟨.polynomial 59, [47, 94, 31], ⟨125, true, (88143/200000)⟩⟩, ⟨.polynomial 61, [14, 87, 80], ⟨349, true, (41969/125000)⟩⟩, ⟨.polynomial 62, [90, 88, 22], ⟨359, true, (302433/1000000)⟩⟩, ⟨.polynomial 63, [84, 83, 20], ⟨146, true, (330003/1000000)⟩⟩, ⟨.polynomial 64, [84, 83, 29], ⟨469, true, (164409/500000)⟩⟩, ⟨.polynomial 2, [10, 102, 105, 15, 78], ⟨56, true, (138127/1000000)⟩⟩, ⟨.polynomial 3, [15, 99, 6, 100, 72], ⟨246, true, (8041/40000)⟩⟩]
def state38 : List Endpoint := [⟨246, true, (8041/40000)⟩, ⟨56, true, (138127/1000000)⟩, ⟨469, true, (164409/500000)⟩, ⟨146, true, (330003/1000000)⟩, ⟨359, true, (302433/1000000)⟩, ⟨349, true, (41969/125000)⟩, ⟨125, true, (88143/200000)⟩, ⟨249, true, (88591/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨246, true, (8041/40000)⟩, ⟨56, true, (138127/1000000)⟩, ⟨469, true, (164409/500000)⟩, ⟨146, true, (330003/1000000)⟩, ⟨359, true, (302433/1000000)⟩, ⟨349, true, (41969/125000)⟩, ⟨125, true, (88143/200000)⟩, ⟨123, true, (77671/250000)⟩, ⟨235, true, (197827/500000)⟩, ⟨49, true, (46967/125000)⟩, ⟨48, true, (217891/500000)⟩, ⟨37, true, (358727/1000000)⟩, ⟨27, true, (14967/50000)⟩, ⟨25, true, (73493/200000)⟩, ⟨124, true, (71319/100000)⟩, ⟨58, true, (355191/500000)⟩, ⟨35, true, (355191/500000)⟩, ⟨89, true, (435191/1000000)⟩, ⟨347, true, (18719/125000)⟩, ⟨78, false, (609693/1000000)⟩, ⟨127, true, (377937/1000000)⟩, ⟨579, true, (116433/1000000)⟩, ⟨567, true, (27633/250000)⟩, ⟨146, false, (514391/1000000)⟩, ⟨237, true, (104827/500000)⟩, ⟨236, true, (31171/250000)⟩, ⟨356, false, (303691/500000)⟩, ⟨15, true, (28459/200000)⟩, ⟨28, true, (4831/40000)⟩, ⟨129, true, (70039/200000)⟩, ⟨78, true, (171203/500000)⟩, ⟨14, true, (361933/1000000)⟩, ⟨29, true, (303457/1000000)⟩, ⟨289, true, (274809/1000000)⟩, ⟨358, true, (107331/1000000)⟩, ⟨149, true, (6363/40000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 27, 28, 29, 34, 35, 36, 43, 44, 45, 47, 48, 49, 52, 56, 57, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 4, [79, 34, 16, 71, 46], ⟨38, true, (103311/1000000)⟩⟩, ⟨.polynomial 8, [15, 56, 1, 57, 24], ⟨247, true, (82643/500000)⟩⟩, ⟨.polynomial 10, [18, 55, 29, 6, 40], ⟨59, true, (125683/1000000)⟩⟩, ⟨.polynomial 65, [19, 25, 4, 66, 29], ⟨57, true, (6017/40000)⟩⟩, ⟨.polynomial 74, [0, 38, 19, 67, 54], ⟨578, true, (94707/1000000)⟩⟩, ⟨.polynomial 75, [12, 40, 34, 71, 49], ⟨139, true, (299539/1000000)⟩⟩, ⟨.polynomial 12, [20, 59, 35, 66, 48], ⟨149, true, (31939/200000)⟩⟩, ⟨.polynomial 13, [6, 65, 22, 72, 55], ⟨358, true, (53687/500000)⟩⟩]
def state39 : List Endpoint := [⟨358, true, (53687/500000)⟩, ⟨149, true, (31939/200000)⟩, ⟨139, true, (299539/1000000)⟩, ⟨578, true, (94707/1000000)⟩, ⟨57, true, (6017/40000)⟩, ⟨59, true, (125683/1000000)⟩, ⟨247, true, (82643/500000)⟩, ⟨38, true, (103311/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 16, [77, 17, 76, 39, 37, 83, 60], ⟨169, true, (6607/40000)⟩⟩, ⟨.polynomial 17, [40, 79, 65, 22, 83, 15, 54], ⟨17, true, (11031/62500)⟩⟩, ⟨.polynomial 19, [85, 39, 12, 88, 19, 79, 54], ⟨69, true, (118033/1000000)⟩⟩, ⟨.polynomial 20, [75, 79, 64, 36, 15, 80, 48], ⟨256, true, (136547/1000000)⟩⟩, ⟨.polynomial 76, [65, 36, 6, 82, 16, 32, 50], ⟨279, true, (186227/1000000)⟩⟩, ⟨.polynomial 24, [86, 46, 43, 81, 85, 0, 64], ⟨678, true, (159107/1000000)⟩⟩, ⟨.polynomial 78, [42, 18, 31, 22, 46, 6, 64], ⟨289, true, (69493/250000)⟩⟩, ⟨.polynomial 25, [29, 76, 8, 39, 44, 33, 58], ⟨137, true, (199449/1000000)⟩⟩]
def state40 : List Endpoint := [⟨137, true, (199449/1000000)⟩, ⟨289, true, (69493/250000)⟩, ⟨678, true, (159107/1000000)⟩, ⟨279, true, (186227/1000000)⟩, ⟨256, true, (136547/1000000)⟩, ⟨69, true, (118033/1000000)⟩, ⟨17, true, (11031/62500)⟩, ⟨169, true, (6607/40000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 27, [30, 37, 9, 86, 45, 75, 59], ⟨157, true, (85451/500000)⟩⟩, ⟨.polynomial 29, [94, 6, 85], ⟨29, true, (304033/1000000)⟩⟩, ⟨.polynomial 79, [68, 14, 81], ⟨37, false, (624627/1000000)⟩⟩, ⟨.polynomial 31, [93, 15, 78], ⟨45, true, (13457/40000)⟩⟩, ⟨.polynomial 32, [94, 10, 76], ⟨14, true, (5664/15625)⟩⟩, ⟨.polynomial 35, [94, 93, 7], ⟨78, true, (345107/1000000)⟩⟩, ⟨.polynomial 68, [20, 9, 76], ⟨249, true, (444513/1000000)⟩⟩, ⟨.polynomial 39, [92, 91, 14], ⟨129, true, (14047/40000)⟩⟩]
def state41 : List Endpoint := [⟨129, true, (14047/40000)⟩, ⟨249, true, (444513/1000000)⟩, ⟨78, true, (345107/1000000)⟩, ⟨14, true, (5664/15625)⟩, ⟨45, true, (13457/40000)⟩, ⟨37, false, (624627/1000000)⟩, ⟨29, true, (304033/1000000)⟩, ⟨157, true, (85451/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 42, [46, 19, 10], ⟨568, true, (182173/500000)⟩⟩, ⟨.polynomial 69, [37, 44], ⟨28, true, (120937/1000000)⟩⟩, ⟨.polynomial 43, [5, 75], ⟨15, true, (142517/1000000)⟩⟩, ⟨.polynomial 70, [35, 72], ⟨234, true, (78597/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [79, 96, 17, 105, 44, 36, 32], ⟨356, true, (406649/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [80, 97, 18, 106, 40, 53, 90], ⟨367, true, (174941/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [80, 1, 31, 106, 29, 77], ⟨68, false, (308947/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 2, 32, 107, 41, 96, 89], ⟨468, true, (12679/50000)⟩⟩]
def state42 : List Endpoint := [⟨468, true, (12679/50000)⟩, ⟨68, false, (308947/1000000)⟩, ⟨367, true, (174941/1000000)⟩, ⟨356, true, (406649/1000000)⟩, ⟨234, true, (78597/500000)⟩, ⟨15, true, (142517/1000000)⟩, ⟨28, true, (120937/1000000)⟩, ⟨568, true, (182173/500000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [82, 95, 28, 43, 47, 24], ⟨578, true, (47357/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [14, 3, 106, 109, 6, 97, 16], ⟨156, true, (13223/62500)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [15, 4, 107, 110, 31, 38, 55], ⟨569, true, (146717/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [83, 3, 107, 110, 15, 50], ⟨56, true, (27627/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [84, 4, 108, 111, 86, 103, 28], ⟨356, false, (607377/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [84, 12, 109, 1, 116, 45, 108], ⟨236, true, (25043/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [85, 5, 16, 34, 117, 46, 109], ⟨237, true, (3321/15625)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [84, 98, 109, 37, 21, 48, 36], ⟨79, true, (95151/500000)⟩⟩]
def state43 : List Endpoint := [⟨79, true, (95151/500000)⟩, ⟨237, true, (3321/15625)⟩, ⟨236, true, (25043/200000)⟩, ⟨356, false, (607377/1000000)⟩, ⟨56, true, (27627/200000)⟩, ⟨569, true, (146717/1000000)⟩, ⟨156, true, (13223/62500)⟩, ⟨578, true, (47357/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨79, true, (95151/500000)⟩, ⟨237, true, (3321/15625)⟩, ⟨236, true, (25043/200000)⟩, ⟨356, false, (607377/1000000)⟩, ⟨56, true, (27627/200000)⟩, ⟨569, true, (146717/1000000)⟩, ⟨156, true, (13223/62500)⟩, ⟨468, true, (12679/50000)⟩, ⟨68, false, (308947/1000000)⟩, ⟨367, true, (174941/1000000)⟩, ⟨234, true, (78597/500000)⟩, ⟨15, true, (142517/1000000)⟩, ⟨28, true, (120937/1000000)⟩, ⟨129, true, (14047/40000)⟩, ⟨249, true, (444513/1000000)⟩, ⟨78, true, (345107/1000000)⟩, ⟨14, true, (5664/15625)⟩, ⟨29, true, (304033/1000000)⟩, ⟨157, true, (85451/500000)⟩, ⟨137, true, (199449/1000000)⟩, ⟨289, true, (69493/250000)⟩, ⟨279, true, (186227/1000000)⟩, ⟨256, true, (136547/1000000)⟩, ⟨169, true, (6607/40000)⟩, ⟨358, true, (53687/500000)⟩, ⟨149, true, (31939/200000)⟩, ⟨247, true, (82643/500000)⟩, ⟨38, true, (103311/1000000)⟩, ⟨469, true, (164409/500000)⟩, ⟨146, true, (330003/1000000)⟩, ⟨359, true, (302433/1000000)⟩, ⟨349, true, (41969/125000)⟩, ⟨123, true, (77671/250000)⟩, ⟨124, true, (71319/100000)⟩, ⟨58, true, (355191/500000)⟩, ⟨35, true, (355191/500000)⟩, ⟨347, true, (18719/125000)⟩, ⟨579, true, (116433/1000000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨134, false, (831047/1000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 22, 23, 24, 25, 27, 28, 31, 32, 33, 38, 39, 42, 43, 44, 45, 47, 54, 55, 56, 58, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [47, 61, 72, 26, 70, 28, 5], ⟨679, true, (14297/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [44, 24, 71, 72, 34, 15], ⟨246, true, (12581/62500)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [45, 25, 72, 73, 12, 70, 33], ⟨346, true, (259967/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [46, 26, 73, 74, 49, 28], ⟨146, false, (514283/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [47, 27, 74, 75, 76, 22, 41], ⟨567, true, (110619/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [47, 63, 24, 41, 35, 64, 60], ⟨579, true, (116437/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [47, 62, 69, 42, 38, 39, 19], ⟨127, true, (5919/15625)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [48, 63, 70, 43, 9, 5, 77], ⟨267, true, (28367/250000)⟩⟩]
def state44 : List Endpoint := [⟨267, true, (28367/250000)⟩, ⟨127, true, (5919/15625)⟩, ⟨579, true, (116437/1000000)⟩, ⟨567, true, (110619/1000000)⟩, ⟨146, false, (514283/1000000)⟩, ⟨346, true, (259967/1000000)⟩, ⟨246, true, (12581/62500)⟩, ⟨679, true, (14297/100000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [49, 64, 71, 44, 72, 37, 31], ⟨167, true, (28891/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 4, 18, 74, 44, 13], ⟨57, true, (150529/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 5, 19, 75, 37, 59, 18], ⟨78, false, (6093/10000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 2, 68, 69, 44, 9], ⟨247, true, (16537/100000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 3, 69, 70, 80, 9], ⟨347, true, (75017/500000)⟩⟩, ⟨.polynomial 71, [47, 51], ⟨89, true, (87071/200000)⟩⟩, ⟨.polynomial 47, [89, 9], ⟨35, true, (710469/1000000)⟩⟩, ⟨.polynomial 48, [90, 10], ⟨58, true, (710469/1000000)⟩⟩]
def state45 : List Endpoint := [⟨58, true, (710469/1000000)⟩, ⟨35, true, (710469/1000000)⟩, ⟨89, true, (87071/200000)⟩, ⟨347, true, (75017/500000)⟩, ⟨247, true, (16537/100000)⟩, ⟨78, false, (6093/10000)⟩, ⟨57, true, (150529/1000000)⟩, ⟨167, true, (28891/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 49, [8, 73], ⟨124, true, (356659/500000)⟩⟩, ⟨.polynomial 50, [96, 21, 39], ⟨25, true, (183841/500000)⟩⟩, ⟨.polynomial 51, [97, 93, 10], ⟨27, true, (74867/250000)⟩⟩, ⟨.polynomial 52, [97, 94, 28], ⟨37, true, (360941/1000000)⟩⟩, ⟨.polynomial 53, [96, 10, 81], ⟨45, true, (336529/1000000)⟩⟩, ⟨.polynomial 55, [98, 95, 28], ⟨48, true, (21979/50000)⟩⟩, ⟨.polynomial 56, [98, 22, 78], ⟨49, true, (188151/500000)⟩⟩, ⟨.polynomial 57, [24, 95, 88], ⟨235, true, (24909/62500)⟩⟩]
def state46 : List Endpoint := [⟨235, true, (24909/62500)⟩, ⟨49, true, (188151/500000)⟩, ⟨48, true, (21979/50000)⟩, ⟨45, true, (336529/1000000)⟩, ⟨37, true, (360941/1000000)⟩, ⟨27, true, (74867/250000)⟩, ⟨25, true, (183841/500000)⟩, ⟨124, true, (356659/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 58, [26, 95, 88], ⟨123, true, (62243/200000)⟩⟩, ⟨.polynomial 72, [13, 46, 81], ⟨249, true, (444597/1000000)⟩⟩, ⟨.polynomial 59, [48, 97, 32], ⟨125, true, (88223/200000)⟩⟩, ⟨.polynomial 61, [14, 90, 83], ⟨349, true, (168017/500000)⟩⟩, ⟨.polynomial 62, [93, 91, 22], ⟨359, true, (302437/1000000)⟩⟩, ⟨.polynomial 63, [87, 86, 20], ⟨146, true, (66091/200000)⟩⟩, ⟨.polynomial 64, [87, 86, 29], ⟨469, true, (32897/100000)⟩⟩, ⟨.polynomial 2, [10, 105, 108, 15, 81], ⟨56, true, (138161/1000000)⟩⟩]
def state47 : List Endpoint := [⟨56, true, (138161/1000000)⟩, ⟨469, true, (32897/100000)⟩, ⟨146, true, (66091/200000)⟩, ⟨359, true, (302437/1000000)⟩, ⟨349, true, (168017/500000)⟩, ⟨125, true, (88223/200000)⟩, ⟨249, true, (444597/1000000)⟩, ⟨123, true, (62243/200000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨56, true, (138161/1000000)⟩, ⟨469, true, (32897/100000)⟩, ⟨146, true, (66091/200000)⟩, ⟨359, true, (302437/1000000)⟩, ⟨349, true, (168017/500000)⟩, ⟨125, true, (88223/200000)⟩, ⟨249, true, (444597/1000000)⟩, ⟨123, true, (62243/200000)⟩, ⟨235, true, (24909/62500)⟩, ⟨49, true, (188151/500000)⟩, ⟨48, true, (21979/50000)⟩, ⟨37, true, (360941/1000000)⟩, ⟨27, true, (74867/250000)⟩, ⟨25, true, (183841/500000)⟩, ⟨124, true, (356659/500000)⟩, ⟨58, true, (710469/1000000)⟩, ⟨35, true, (710469/1000000)⟩, ⟨89, true, (87071/200000)⟩, ⟨347, true, (75017/500000)⟩, ⟨78, false, (6093/10000)⟩, ⟨127, true, (5919/15625)⟩, ⟨579, true, (116437/1000000)⟩, ⟨567, true, (110619/1000000)⟩, ⟨146, false, (514283/1000000)⟩, ⟨237, true, (3321/15625)⟩, ⟨236, true, (25043/200000)⟩, ⟨356, false, (607377/1000000)⟩, ⟨15, true, (142517/1000000)⟩, ⟨28, true, (120937/1000000)⟩, ⟨129, true, (14047/40000)⟩, ⟨78, true, (345107/1000000)⟩, ⟨14, true, (5664/15625)⟩, ⟨29, true, (304033/1000000)⟩, ⟨289, true, (69493/250000)⟩, ⟨358, true, (53687/500000)⟩, ⟨149, true, (31939/200000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 25, 26, 27, 28, 33, 34, 35, 43, 44, 45, 47, 48, 49, 52, 56, 57, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 3, [14, 66, 6, 67, 40], ⟨246, true, (201333/1000000)⟩⟩, ⟨.polynomial 4, [78, 35, 17, 70, 46], ⟨38, true, (3229/31250)⟩⟩, ⟨.polynomial 8, [16, 56, 1, 57, 25], ⟨247, true, (827/5000)⟩⟩, ⟨.polynomial 10, [19, 55, 30, 6, 41], ⟨59, true, (125771/1000000)⟩⟩, ⟨.polynomial 65, [20, 26, 4, 65, 30], ⟨57, true, (150549/1000000)⟩⟩, ⟨.polynomial 74, [0, 39, 20, 66, 54], ⟨578, true, (94739/1000000)⟩⟩, ⟨.polynomial 75, [13, 41, 35, 70, 49], ⟨139, true, (60109/200000)⟩⟩, ⟨.polynomial 12, [21, 59, 36, 65, 48], ⟨149, true, (159921/1000000)⟩⟩]
def state48 : List Endpoint := [⟨149, true, (159921/1000000)⟩, ⟨139, true, (60109/200000)⟩, ⟨578, true, (94739/1000000)⟩, ⟨57, true, (150549/1000000)⟩, ⟨59, true, (125771/1000000)⟩, ⟨247, true, (827/5000)⟩, ⟨38, true, (3229/31250)⟩, ⟨246, true, (201333/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 13, [6, 64, 23, 71, 55], ⟨358, true, (26847/250000)⟩⟩, ⟨.polynomial 16, [76, 18, 75, 40, 38, 82, 60], ⟨169, true, (20687/125000)⟩⟩, ⟨.polynomial 17, [41, 78, 65, 23, 82, 15, 54], ⟨17, true, (88337/500000)⟩⟩, ⟨.polynomial 19, [84, 40, 12, 87, 20, 78, 54], ⟨69, true, (118223/1000000)⟩⟩, ⟨.polynomial 20, [74, 78, 64, 37, 15, 79, 49], ⟨256, true, (6831/50000)⟩⟩, ⟨.polynomial 76, [65, 37, 6, 81, 16, 33, 51], ⟨279, true, (186953/1000000)⟩⟩, ⟨.polynomial 24, [85, 47, 44, 80, 84, 0, 64], ⟨678, true, (40103/250000)⟩⟩, ⟨.polynomial 78, [43, 18, 32, 23, 47, 6, 64], ⟨289, true, (27963/100000)⟩⟩]
def state49 : List Endpoint := [⟨289, true, (27963/100000)⟩, ⟨678, true, (40103/250000)⟩, ⟨279, true, (186953/1000000)⟩, ⟨256, true, (6831/50000)⟩, ⟨69, true, (118223/1000000)⟩, ⟨17, true, (88337/500000)⟩, ⟨169, true, (20687/125000)⟩, ⟨358, true, (26847/250000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 27, [30, 37, 8, 84, 45, 73, 58], ⟨157, true, (2673/15625)⟩⟩, ⟨.polynomial 29, [92, 5, 83], ⟨29, true, (304223/1000000)⟩⟩, ⟨.polynomial 79, [67, 13, 79], ⟨37, false, (624503/1000000)⟩⟩, ⟨.polynomial 31, [91, 14, 76], ⟨45, true, (336549/1000000)⟩⟩, ⟨.polynomial 32, [92, 9, 75], ⟨14, true, (181337/500000)⟩⟩, ⟨.polynomial 35, [92, 91, 6], ⟨78, true, (86603/250000)⟩⟩, ⟨.polynomial 68, [19, 8, 75], ⟨249, true, (445353/1000000)⟩⟩, ⟨.polynomial 39, [90, 89, 13], ⟨129, true, (43937/125000)⟩⟩]
def state50 : List Endpoint := [⟨129, true, (43937/125000)⟩, ⟨249, true, (445353/1000000)⟩, ⟨78, true, (86603/250000)⟩, ⟨14, true, (181337/500000)⟩, ⟨45, true, (336549/1000000)⟩, ⟨37, false, (624503/1000000)⟩, ⟨29, true, (304223/1000000)⟩, ⟨157, true, (2673/15625)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 42, [46, 18, 9], ⟨568, true, (36577/100000)⟩⟩, ⟨.polynomial 69, [37, 44], ⟨28, true, (7569/62500)⟩⟩, ⟨.polynomial 43, [5, 74], ⟨15, true, (142587/1000000)⟩⟩, ⟨.polynomial 70, [35, 71], ⟨234, true, (79171/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [78, 94, 16, 103, 44, 36, 31], ⟨356, true, (203717/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [79, 95, 17, 104, 40, 53, 88], ⟨367, true, (88077/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [79, 1, 30, 104, 28, 76], ⟨68, false, (77029/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [80, 2, 31, 105, 41, 94, 87], ⟨468, true, (31959/125000)⟩⟩]
def state51 : List Endpoint := [⟨468, true, (31959/125000)⟩, ⟨68, false, (77029/250000)⟩, ⟨367, true, (88077/500000)⟩, ⟨356, true, (203717/500000)⟩, ⟨234, true, (79171/500000)⟩, ⟨15, true, (142587/1000000)⟩, ⟨28, true, (7569/62500)⟩, ⟨568, true, (36577/100000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [81, 93, 27, 43, 47, 23], ⟨578, true, (94741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [14, 3, 104, 107, 6, 95, 16], ⟨156, true, (26457/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [15, 4, 105, 108, 30, 37, 55], ⟨569, true, (9173/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [82, 3, 105, 108, 15, 50], ⟨56, true, (138163/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [83, 4, 106, 109, 85, 101, 27], ⟨356, false, (4859/8000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [83, 12, 107, 1, 114, 45, 106], ⟨236, true, (62761/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [84, 5, 16, 33, 115, 46, 107], ⟨237, true, (107071/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [83, 96, 107, 36, 21, 48, 35], ⟨79, true, (190477/1000000)⟩⟩]
def state52 : List Endpoint := [⟨79, true, (190477/1000000)⟩, ⟨237, true, (107071/500000)⟩, ⟨236, true, (62761/500000)⟩, ⟨356, false, (4859/8000)⟩, ⟨56, true, (138163/1000000)⟩, ⟨569, true, (9173/62500)⟩, ⟨156, true, (26457/125000)⟩, ⟨578, true, (94741/1000000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨79, true, (190477/1000000)⟩, ⟨237, true, (107071/500000)⟩, ⟨236, true, (62761/500000)⟩, ⟨356, false, (4859/8000)⟩, ⟨56, true, (138163/1000000)⟩, ⟨569, true, (9173/62500)⟩, ⟨156, true, (26457/125000)⟩, ⟨468, true, (31959/125000)⟩, ⟨68, false, (77029/250000)⟩, ⟨367, true, (88077/500000)⟩, ⟨234, true, (79171/500000)⟩, ⟨15, true, (142587/1000000)⟩, ⟨28, true, (7569/62500)⟩, ⟨129, true, (43937/125000)⟩, ⟨249, true, (445353/1000000)⟩, ⟨78, true, (86603/250000)⟩, ⟨14, true, (181337/500000)⟩, ⟨29, true, (304223/1000000)⟩, ⟨157, true, (2673/15625)⟩, ⟨289, true, (27963/100000)⟩, ⟨279, true, (186953/1000000)⟩, ⟨256, true, (6831/50000)⟩, ⟨169, true, (20687/125000)⟩, ⟨358, true, (26847/250000)⟩, ⟨149, true, (159921/1000000)⟩, ⟨247, true, (827/5000)⟩, ⟨38, true, (3229/31250)⟩, ⟨469, true, (32897/100000)⟩, ⟨146, true, (66091/200000)⟩, ⟨359, true, (302437/1000000)⟩, ⟨349, true, (168017/500000)⟩, ⟨123, true, (62243/200000)⟩, ⟨124, true, (356659/500000)⟩, ⟨58, true, (710469/1000000)⟩, ⟨35, true, (710469/1000000)⟩, ⟨347, true, (75017/500000)⟩, ⟨579, true, (116437/1000000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 19, 22, 23, 24, 26, 27, 30, 31, 32, 37, 38, 41, 42, 43, 44, 47, 54, 55, 56, 58, 61, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [45, 58, 69, 25, 67, 27, 5], ⟨679, true, (17877/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [42, 23, 68, 69, 33, 15], ⟨246, true, (25183/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [43, 24, 69, 70, 12, 67, 32], ⟨346, true, (52153/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [44, 25, 70, 71, 47, 27], ⟨146, false, (128561/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [45, 26, 71, 72, 73, 22, 40], ⟨567, true, (110649/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [45, 59, 65, 40, 36, 37, 18], ⟨127, true, (379257/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [46, 60, 66, 41, 8, 4, 73], ⟨267, true, (113537/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [47, 61, 67, 42, 68, 35, 29], ⟨167, true, (36157/250000)⟩⟩]
def state53 : List Endpoint := [⟨167, true, (36157/250000)⟩, ⟨267, true, (113537/1000000)⟩, ⟨127, true, (379257/1000000)⟩, ⟨567, true, (110649/1000000)⟩, ⟨146, false, (128561/250000)⟩, ⟨346, true, (52153/200000)⟩, ⟨246, true, (25183/125000)⟩, ⟨679, true, (17877/125000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 3, 17, 70, 42, 12], ⟨57, true, (30117/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [12, 4, 18, 71, 35, 56, 17], ⟨78, false, (3807/6250)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 2, 65, 66, 42, 8], ⟨247, true, (41359/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 3, 66, 67, 76, 8], ⟨347, true, (150189/1000000)⟩⟩, ⟨.polynomial 71, [45, 49], ⟨89, true, (27213/62500)⟩⟩, ⟨.polynomial 47, [85, 8], ⟨35, true, (710499/1000000)⟩⟩, ⟨.polynomial 48, [86, 9], ⟨58, true, (710499/1000000)⟩⟩, ⟨.polynomial 49, [8, 70], ⟨124, true, (713387/1000000)⟩⟩]
def state54 : List Endpoint := [⟨124, true, (713387/1000000)⟩, ⟨58, true, (710499/1000000)⟩, ⟨35, true, (710499/1000000)⟩, ⟨89, true, (27213/62500)⟩, ⟨347, true, (150189/1000000)⟩, ⟨247, true, (41359/250000)⟩, ⟨78, false, (3807/6250)⟩, ⟨57, true, (30117/200000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 50, [92, 20, 37], ⟨25, true, (367783/1000000)⟩⟩, ⟨.polynomial 51, [93, 89, 10], ⟨27, true, (299537/1000000)⟩⟩, ⟨.polynomial 52, [93, 90, 27], ⟨37, true, (181077/500000)⟩⟩, ⟨.polynomial 53, [92, 10, 77], ⟨45, true, (67317/200000)⟩⟩, ⟨.polynomial 55, [94, 91, 27], ⟨48, true, (55209/125000)⟩⟩, ⟨.polynomial 56, [94, 21, 75], ⟨49, true, (376477/1000000)⟩⟩, ⟨.polynomial 57, [23, 91, 84], ⟨235, true, (200071/500000)⟩⟩, ⟨.polynomial 58, [25, 91, 84], ⟨123, true, (155761/500000)⟩⟩]
def state55 : List Endpoint := [⟨123, true, (155761/500000)⟩, ⟨235, true, (200071/500000)⟩, ⟨49, true, (376477/1000000)⟩, ⟨48, true, (55209/125000)⟩, ⟨45, true, (67317/200000)⟩, ⟨37, true, (181077/500000)⟩, ⟨27, true, (299537/1000000)⟩, ⟨25, true, (367783/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 72, [13, 44, 78], ⟨249, true, (445389/1000000)⟩⟩, ⟨.polynomial 59, [46, 93, 31], ⟨125, true, (110319/250000)⟩⟩, ⟨.polynomial 61, [14, 86, 80], ⟨349, true, (336189/1000000)⟩⟩, ⟨.polynomial 63, [83, 82, 19], ⟨146, true, (82657/250000)⟩⟩, ⟨.polynomial 64, [83, 82, 27], ⟨469, true, (41127/125000)⟩⟩, ⟨.polynomial 2, [9, 100, 103, 14, 77], ⟨56, true, (34543/250000)⟩⟩, ⟨.polynomial 3, [14, 97, 5, 98, 71], ⟨246, true, (100741/500000)⟩⟩, ⟨.polynomial 4, [109, 54, 17, 101, 77], ⟨38, true, (103333/1000000)⟩⟩]
def state56 : List Endpoint := [⟨38, true, (103333/1000000)⟩, ⟨246, true, (100741/500000)⟩, ⟨56, true, (34543/250000)⟩, ⟨469, true, (41127/125000)⟩, ⟨146, true, (82657/250000)⟩, ⟨349, true, (336189/1000000)⟩, ⟨125, true, (110319/250000)⟩, ⟨249, true, (445389/1000000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

def kept57 : List Endpoint := [⟨38, true, (103333/1000000)⟩, ⟨246, true, (100741/500000)⟩, ⟨56, true, (34543/250000)⟩, ⟨469, true, (41127/125000)⟩, ⟨146, true, (82657/250000)⟩, ⟨349, true, (336189/1000000)⟩, ⟨125, true, (110319/250000)⟩, ⟨123, true, (155761/500000)⟩, ⟨235, true, (200071/500000)⟩, ⟨49, true, (376477/1000000)⟩, ⟨48, true, (55209/125000)⟩, ⟨37, true, (181077/500000)⟩, ⟨27, true, (299537/1000000)⟩, ⟨25, true, (367783/1000000)⟩, ⟨124, true, (713387/1000000)⟩, ⟨58, true, (710499/1000000)⟩, ⟨35, true, (710499/1000000)⟩, ⟨89, true, (27213/62500)⟩, ⟨347, true, (150189/1000000)⟩, ⟨78, false, (3807/6250)⟩, ⟨127, true, (379257/1000000)⟩, ⟨567, true, (110649/1000000)⟩, ⟨146, false, (128561/250000)⟩, ⟨237, true, (107071/500000)⟩, ⟨236, true, (62761/500000)⟩, ⟨356, false, (4859/8000)⟩, ⟨15, true, (142587/1000000)⟩, ⟨28, true, (7569/62500)⟩, ⟨129, true, (43937/125000)⟩, ⟨78, true, (86603/250000)⟩, ⟨14, true, (181337/500000)⟩, ⟨29, true, (304223/1000000)⟩, ⟨289, true, (27963/100000)⟩, ⟨358, true, (26847/250000)⟩, ⟨149, true, (159921/1000000)⟩, ⟨359, true, (302437/1000000)⟩, ⟨579, true, (116437/1000000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨345, true, (32987/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked57 : references state56 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 22, 26, 27, 28, 33, 34, 35, 43, 44, 45, 47, 48, 49, 51, 55, 56, 61, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept57 := by decide +kernel

def steps57 : List Step := [⟨.polynomial 8, [14, 55, 1, 56, 22], ⟨247, true, (41363/250000)⟩⟩, ⟨.polynomial 10, [17, 54, 27, 36, 40], ⟨59, true, (62899/500000)⟩⟩, ⟨.polynomial 65, [18, 23, 4, 64, 27], ⟨57, true, (2353/15625)⟩⟩, ⟨.polynomial 74, [0, 36, 18, 65, 53], ⟨578, true, (379/4000)⟩⟩, ⟨.polynomial 75, [11, 38, 32, 69, 48], ⟨139, true, (300909/1000000)⟩⟩, ⟨.polynomial 12, [19, 58, 33, 64, 47], ⟨149, true, (79999/500000)⟩⟩, ⟨.polynomial 13, [6, 63, 21, 70, 54], ⟨358, true, (1678/15625)⟩⟩, ⟨.polynomial 16, [75, 16, 74, 37, 35, 81, 59], ⟨169, true, (82799/500000)⟩⟩]
def state57 : List Endpoint := [⟨169, true, (82799/500000)⟩, ⟨358, true, (1678/15625)⟩, ⟨149, true, (79999/500000)⟩, ⟨139, true, (300909/1000000)⟩, ⟨578, true, (379/4000)⟩, ⟨57, true, (2353/15625)⟩, ⟨59, true, (62899/500000)⟩, ⟨247, true, (41363/250000)⟩] ++ kept57
theorem checked57 : replayWithCorners facts clauses kept57 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 17, [38, 77, 64, 21, 81, 14, 53], ⟨17, true, (8837/50000)⟩⟩, ⟨.polynomial 19, [83, 37, 12, 86, 18, 77, 53], ⟨69, true, (29571/250000)⟩⟩, ⟨.polynomial 20, [73, 77, 63, 34, 45, 78, 48], ⟨256, true, (68331/500000)⟩⟩, ⟨.polynomial 76, [64, 34, 6, 80, 46, 31, 50], ⟨279, true, (187317/1000000)⟩⟩, ⟨.polynomial 24, [84, 44, 41, 79, 83, 0, 63], ⟨678, true, (16107/100000)⟩⟩, ⟨.polynomial 78, [40, 48, 30, 21, 44, 6, 63], ⟨289, true, (280539/1000000)⟩⟩, ⟨.polynomial 27, [28, 50, 8, 83, 42, 72, 57], ⟨157, true, (171131/1000000)⟩⟩, ⟨.polynomial 29, [91, 5, 82], ⟨29, true, (76071/250000)⟩⟩]
def state58 : List Endpoint := [⟨29, true, (76071/250000)⟩, ⟨157, true, (171131/1000000)⟩, ⟨289, true, (280539/1000000)⟩, ⟨678, true, (16107/100000)⟩, ⟨279, true, (187317/1000000)⟩, ⟨256, true, (68331/500000)⟩, ⟨69, true, (29571/250000)⟩, ⟨17, true, (8837/50000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 79, [66, 13, 78], ⟨37, false, (31223/50000)⟩⟩, ⟨.polynomial 31, [90, 14, 75], ⟨45, true, (21037/62500)⟩⟩, ⟨.polynomial 32, [91, 9, 74], ⟨14, true, (18137/50000)⟩⟩, ⟨.polynomial 35, [91, 90, 6], ⟨78, true, (34707/100000)⟩⟩, ⟨.polynomial 68, [19, 8, 74], ⟨249, true, (445769/1000000)⟩⟩, ⟨.polynomial 39, [89, 88, 13], ⟨129, true, (175799/500000)⟩⟩, ⟨.polynomial 42, [43, 18, 9], ⟨568, true, (366469/1000000)⟩⟩, ⟨.polynomial 69, [35, 42], ⟨28, true, (24237/200000)⟩⟩]
def state59 : List Endpoint := [⟨28, true, (24237/200000)⟩, ⟨568, true, (366469/1000000)⟩, ⟨129, true, (175799/500000)⟩, ⟨249, true, (445769/1000000)⟩, ⟨78, true, (34707/100000)⟩, ⟨14, true, (18137/50000)⟩, ⟨45, true, (21037/62500)⟩, ⟨37, false, (31223/50000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 43, [5, 73], ⟨15, true, (142613/1000000)⟩⟩, ⟨.polynomial 70, [33, 70], ⟨234, true, (158977/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [77, 93, 16, 102, 42, 34, 61], ⟨356, true, (81571/200000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [78, 94, 17, 103, 38, 50, 87], ⟨367, true, (176813/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,8, true⟩, [78, 1, 30, 103, 28, 75], ⟨68, false, (307679/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [79, 2, 31, 104, 39, 93, 86], ⟨468, true, (256823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [13, 2, 102, 105, 5, 93, 15], ⟨156, true, (26461/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [14, 3, 103, 106, 29, 66, 67], ⟨569, true, (36697/250000)⟩⟩]
def state60 : List Endpoint := [⟨569, true, (36697/250000)⟩, ⟨156, true, (26461/125000)⟩, ⟨468, true, (256823/1000000)⟩, ⟨68, false, (307679/1000000)⟩, ⟨367, true, (176813/1000000)⟩, ⟨356, true, (81571/200000)⟩, ⟨234, true, (158977/1000000)⟩, ⟨15, true, (142613/1000000)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [80, 2, 103, 106, 14, 47], ⟨56, true, (138173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [81, 3, 104, 107, 83, 99, 26], ⟨356, false, (303687/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [81, 11, 105, 1, 112, 42, 104], ⟨236, true, (31423/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [82, 31, 15, 32, 113, 43, 105], ⟨237, true, (215007/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [81, 94, 105, 35, 20, 45, 34], ⟨79, true, (190531/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [82, 95, 106, 36, 104, 40, 5], ⟨679, true, (143033/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [79, 30, 105, 106, 52, 17], ⟨246, true, (50387/250000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [80, 31, 106, 107, 13, 104, 44], ⟨346, true, (130603/500000)⟩⟩]
def state61 : List Endpoint := [⟨346, true, (130603/500000)⟩, ⟨246, true, (50387/250000)⟩, ⟨679, true, (143033/1000000)⟩, ⟨79, true, (190531/1000000)⟩, ⟨237, true, (215007/1000000)⟩, ⟨236, true, (31423/250000)⟩, ⟨356, false, (303687/500000)⟩, ⟨56, true, (138173/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨346, true, (130603/500000)⟩, ⟨246, true, (50387/250000)⟩, ⟨679, true, (143033/1000000)⟩, ⟨79, true, (190531/1000000)⟩, ⟨237, true, (215007/1000000)⟩, ⟨236, true, (31423/250000)⟩, ⟨356, false, (303687/500000)⟩, ⟨56, true, (138173/1000000)⟩, ⟨156, true, (26461/125000)⟩, ⟨468, true, (256823/1000000)⟩, ⟨68, false, (307679/1000000)⟩, ⟨367, true, (176813/1000000)⟩, ⟨15, true, (142613/1000000)⟩, ⟨28, true, (24237/200000)⟩, ⟨129, true, (175799/500000)⟩, ⟨78, true, (34707/100000)⟩, ⟨14, true, (18137/50000)⟩, ⟨29, true, (76071/250000)⟩, ⟨157, true, (171131/1000000)⟩, ⟨289, true, (280539/1000000)⟩, ⟨279, true, (187317/1000000)⟩, ⟨256, true, (68331/500000)⟩, ⟨169, true, (82799/500000)⟩, ⟨358, true, (1678/15625)⟩, ⟨149, true, (79999/500000)⟩, ⟨38, true, (103333/1000000)⟩, ⟨146, true, (82657/250000)⟩, ⟨123, true, (155761/500000)⟩, ⟨124, true, (713387/1000000)⟩, ⟨58, true, (710499/1000000)⟩, ⟨35, true, (710499/1000000)⟩, ⟨347, true, (150189/1000000)⟩, ⟨359, true, (302437/1000000)⟩, ⟨579, true, (116437/1000000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨235, false, (368047/500000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 18, 20, 21, 24, 25, 26, 28, 29, 32, 33, 34, 40, 44, 47, 54, 55, 56, 58, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [38, 22, 63, 64, 41, 24], ⟨146, false, (51423/100000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [39, 23, 64, 65, 66, 19, 34], ⟨567, true, (5533/50000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [39, 53, 59, 33, 29, 30, 16], ⟨127, true, (379491/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [40, 54, 60, 34, 8, 4, 66], ⟨267, true, (56787/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [41, 55, 61, 35, 62, 30, 26], ⟨167, true, (72347/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [11, 3, 16, 64, 35, 12], ⟨57, true, (30121/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [12, 4, 17, 65, 31, 50, 16], ⟨78, false, (304517/500000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 2, 59, 60, 35, 8], ⟨247, true, (41367/250000)⟩⟩]
def state62 : List Endpoint := [⟨247, true, (41367/250000)⟩, ⟨78, false, (304517/500000)⟩, ⟨57, true, (30121/200000)⟩, ⟨167, true, (72347/500000)⟩, ⟨267, true, (56787/500000)⟩, ⟨127, true, (379491/1000000)⟩, ⟨567, true, (5533/50000)⟩, ⟨146, false, (51423/100000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 3, 60, 61, 70, 8], ⟨347, true, (150273/1000000)⟩⟩, ⟨.polynomial 71, [38, 43], ⟨89, true, (435427/1000000)⟩⟩, ⟨.polynomial 47, [78, 8], ⟨35, true, (71051/100000)⟩⟩, ⟨.polynomial 48, [79, 9], ⟨58, true, (71051/100000)⟩⟩, ⟨.polynomial 49, [8, 64], ⟨124, true, (44589/62500)⟩⟩, ⟨.polynomial 50, [85, 20, 34], ⟨25, true, (73567/200000)⟩⟩, ⟨.polynomial 51, [86, 82, 10], ⟨27, true, (149787/500000)⟩⟩, ⟨.polynomial 52, [86, 83, 26], ⟨37, true, (362813/1000000)⟩⟩]
def state63 : List Endpoint := [⟨37, true, (362813/1000000)⟩, ⟨27, true, (149787/500000)⟩, ⟨25, true, (73567/200000)⟩, ⟨124, true, (44589/62500)⟩, ⟨58, true, (71051/100000)⟩, ⟨35, true, (71051/100000)⟩, ⟨89, true, (435427/1000000)⟩, ⟨347, true, (150273/1000000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.polynomial 53, [85, 10, 71], ⟨45, true, (67321/200000)⟩⟩, ⟨.polynomial 55, [87, 84, 26], ⟨48, true, (442823/1000000)⟩⟩, ⟨.polynomial 56, [87, 21, 69], ⟨49, true, (376531/1000000)⟩⟩, ⟨.polynomial 57, [23, 84, 78], ⟨235, true, (401007/1000000)⟩⟩, ⟨.polynomial 58, [25, 84, 78], ⟨123, true, (77923/250000)⟩⟩, ⟨.polynomial 72, [13, 41, 72], ⟨249, true, (89157/200000)⟩⟩, ⟨.polynomial 59, [43, 86, 30], ⟨125, true, (8827/20000)⟩⟩, ⟨.polynomial 61, [14, 80, 74], ⟨349, true, (336273/1000000)⟩⟩]
def state64 : List Endpoint := [⟨349, true, (336273/1000000)⟩, ⟨125, true, (8827/20000)⟩, ⟨249, true, (89157/200000)⟩, ⟨123, true, (77923/250000)⟩, ⟨235, true, (401007/1000000)⟩, ⟨49, true, (376531/1000000)⟩, ⟨48, true, (442823/1000000)⟩, ⟨45, true, (67321/200000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.polynomial 63, [77, 76, 19], ⟨146, true, (165347/500000)⟩⟩, ⟨.polynomial 64, [77, 76, 27], ⟨469, true, (329033/1000000)⟩⟩, ⟨.polynomial 2, [9, 93, 96, 14, 71], ⟨56, true, (2159/15625)⟩⟩, ⟨.polynomial 3, [14, 90, 5, 91, 65], ⟨246, true, (100779/500000)⟩⟩, ⟨.polynomial 4, [102, 51, 17, 94, 71], ⟨38, true, (20667/200000)⟩⟩, ⟨.polynomial 8, [16, 81, 1, 82, 28], ⟨247, true, (165477/1000000)⟩⟩, ⟨.polynomial 10, [19, 80, 42, 62, 66], ⟨59, true, (125809/1000000)⟩⟩, ⟨.polynomial 65, [20, 29, 4, 90, 37], ⟨57, true, (9413/62500)⟩⟩]
def state65 : List Endpoint := [⟨57, true, (9413/62500)⟩, ⟨59, true, (125809/1000000)⟩, ⟨247, true, (165477/1000000)⟩, ⟨38, true, (20667/200000)⟩, ⟨246, true, (100779/500000)⟩, ⟨56, true, (2159/15625)⟩, ⟨469, true, (329033/1000000)⟩, ⟨146, true, (165347/500000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def steps66 : List Step := [⟨.polynomial 74, [0, 55, 20, 91, 79], ⟨578, true, (47377/500000)⟩⟩, ⟨.polynomial 75, [12, 57, 47, 95, 74], ⟨139, true, (3763/12500)⟩⟩, ⟨.polynomial 12, [21, 84, 48, 90, 73], ⟨149, true, (20003/125000)⟩⟩, ⟨.polynomial 13, [6, 89, 23, 96, 80], ⟨358, true, (53697/500000)⟩⟩, ⟨.polynomial 16, [100, 17, 99, 52, 50, 106, 85], ⟨169, true, (2588/15625)⟩⟩, ⟨.polynomial 17, [53, 102, 90, 23, 106, 14, 79], ⟨17, true, (176769/1000000)⟩⟩, ⟨.polynomial 19, [108, 52, 12, 111, 19, 102, 79], ⟨69, true, (118303/1000000)⟩⟩, ⟨.polynomial 20, [99, 102, 89, 44, 71, 103, 74], ⟨256, true, (27337/200000)⟩⟩]
def state66 : List Endpoint := [⟨256, true, (27337/200000)⟩, ⟨69, true, (118303/1000000)⟩, ⟨17, true, (176769/1000000)⟩, ⟨169, true, (2588/15625)⟩, ⟨358, true, (53697/500000)⟩, ⟨149, true, (20003/125000)⟩, ⟨139, true, (3763/12500)⟩, ⟨578, true, (47377/500000)⟩] ++ state65
theorem checked66 : replayWithCorners facts clauses state65 steps66 = some state66 := by
  decide +kernel

def kept67 : List Endpoint := [⟨256, true, (27337/200000)⟩, ⟨69, true, (118303/1000000)⟩, ⟨17, true, (176769/1000000)⟩, ⟨169, true, (2588/15625)⟩, ⟨358, true, (53697/500000)⟩, ⟨149, true, (20003/125000)⟩, ⟨139, true, (3763/12500)⟩, ⟨578, true, (47377/500000)⟩, ⟨57, true, (9413/62500)⟩, ⟨59, true, (125809/1000000)⟩, ⟨247, true, (165477/1000000)⟩, ⟨56, true, (2159/15625)⟩, ⟨469, true, (329033/1000000)⟩, ⟨146, true, (165347/500000)⟩, ⟨349, true, (336273/1000000)⟩, ⟨123, true, (77923/250000)⟩, ⟨235, true, (401007/1000000)⟩, ⟨49, true, (376531/1000000)⟩, ⟨48, true, (442823/1000000)⟩, ⟨37, true, (362813/1000000)⟩, ⟨27, true, (149787/500000)⟩, ⟨124, true, (44589/62500)⟩, ⟨58, true, (71051/100000)⟩, ⟨35, true, (71051/100000)⟩, ⟨89, true, (435427/1000000)⟩, ⟨347, true, (150273/1000000)⟩, ⟨78, false, (304517/500000)⟩, ⟨127, true, (379491/1000000)⟩, ⟨567, true, (5533/50000)⟩, ⟨237, true, (215007/1000000)⟩, ⟨356, false, (303687/500000)⟩, ⟨28, true, (24237/200000)⟩, ⟨129, true, (175799/500000)⟩, ⟨78, true, (34707/100000)⟩, ⟨29, true, (76071/250000)⟩, ⟨289, true, (280539/1000000)⟩, ⟨359, true, (302437/1000000)⟩, ⟨579, true, (116437/1000000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked67 : references state66 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 33, 37, 38, 44, 46, 53, 54, 55, 57, 59, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept67 := by decide +kernel

def steps67 : List Step := [⟨.polynomial 76, [53, 29, 6, 68, 36, 27, 40], ⟨279, true, (37501/200000)⟩⟩, ⟨.polynomial 24, [72, 36, 34, 67, 71, 0, 52], ⟨678, true, (80709/500000)⟩⟩, ⟨.polynomial 78, [33, 38, 26, 18, 36, 6, 52], ⟨289, true, (140509/500000)⟩⟩, ⟨.polynomial 27, [24, 40, 8, 71, 35, 61, 47], ⟨157, true, (10697/62500)⟩⟩, ⟨.polynomial 80, [79, 15, 4], ⟨25, true, (367861/1000000)⟩⟩, ⟨.polynomial 29, [80, 6, 71], ⟨29, true, (304303/1000000)⟩⟩, ⟨.polynomial 79, [56, 14, 68], ⟨37, false, (156111/250000)⟩⟩, ⟨.polynomial 32, [79, 9, 63], ⟨14, true, (362769/1000000)⟩⟩]
def state67 : List Endpoint := [⟨14, true, (362769/1000000)⟩, ⟨37, false, (156111/250000)⟩, ⟨29, true, (304303/1000000)⟩, ⟨25, true, (367861/1000000)⟩, ⟨157, true, (10697/62500)⟩, ⟨289, true, (140509/500000)⟩, ⟨678, true, (80709/500000)⟩, ⟨279, true, (37501/200000)⟩] ++ kept67
theorem checked67 : replayWithCorners facts clauses kept67 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 35, [79, 78, 6], ⟨78, true, (173709/500000)⟩⟩, ⟨.polynomial 68, [19, 8, 63], ⟨249, true, (222991/500000)⟩⟩, ⟨.polynomial 39, [77, 76, 13], ⟨129, true, (21977/62500)⟩⟩, ⟨.polynomial 42, [39, 18, 9], ⟨568, true, (22927/62500)⟩⟩, ⟨.polynomial 69, [32, 38], ⟨28, true, (4849/40000)⟩⟩, ⟨.polynomial 43, [5, 62], ⟨15, true, (4457/31250)⟩⟩, ⟨.polynomial 70, [30, 60], ⟨234, true, (159321/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [66, 81, 16, 90, 38, 31, 51], ⟨356, true, (408079/1000000)⟩⟩]
def state68 : List Endpoint := [⟨356, true, (408079/1000000)⟩, ⟨234, true, (159321/1000000)⟩, ⟨15, true, (4457/31250)⟩, ⟨28, true, (4849/40000)⟩, ⟨568, true, (22927/62500)⟩, ⟨129, true, (21977/62500)⟩, ⟨249, true, (222991/500000)⟩, ⟨78, true, (173709/500000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [67, 82, 17, 91, 35, 45, 76], ⟨367, true, (88583/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [67, 1, 28, 91, 35, 81, 74], ⟨468, true, (128727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [11, 1, 89, 92, 4, 81, 14], ⟨156, true, (211701/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [12, 2, 90, 93, 28, 55, 56], ⟨569, true, (146797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 8, 90, 31, 97, 36, 89], ⟨236, true, (15723/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 28, 12, 29, 98, 37, 90], ⟨237, true, (215473/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [68, 80, 90, 32, 16, 39, 31], ⟨79, true, (3811/20000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [69, 81, 91, 33, 89, 35, 3], ⟨679, true, (447/3125)⟩⟩]
def state69 : List Endpoint := [⟨679, true, (447/3125)⟩, ⟨79, true, (3811/20000)⟩, ⟨237, true, (215473/1000000)⟩, ⟨236, true, (15723/125000)⟩, ⟨569, true, (146797/1000000)⟩, ⟨156, true, (211701/1000000)⟩, ⟨468, true, (128727/500000)⟩, ⟨367, true, (88583/500000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def steps70 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [66, 27, 90, 91, 45, 14], ⟨246, true, (25199/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [67, 28, 91, 92, 10, 90, 39], ⟨346, true, (52289/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [68, 29, 92, 93, 71, 31], ⟨146, false, (257113/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [69, 30, 93, 94, 95, 23, 64], ⟨567, true, (110663/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [69, 82, 88, 53, 43, 49, 17], ⟨127, true, (189807/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [70, 83, 89, 54, 8, 4, 95], ⟨267, true, (56797/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [71, 84, 90, 55, 91, 43, 33], ⟨167, true, (72361/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [61, 3, 14, 93, 54, 42], ⟨57, true, (150611/1000000)⟩⟩]
def state70 : List Endpoint := [⟨57, true, (150611/1000000)⟩, ⟨167, true, (72361/500000)⟩, ⟨267, true, (56797/500000)⟩, ⟨127, true, (189807/500000)⟩, ⟨567, true, (110663/1000000)⟩, ⟨146, false, (257113/500000)⟩, ⟨346, true, (52289/200000)⟩, ⟨246, true, (25199/125000)⟩] ++ state69
theorem checked70 : replayWithCorners facts clauses state69 steps70 = some state70 := by
  decide +kernel

def kept71 : List Endpoint := [⟨57, true, (150611/1000000)⟩, ⟨167, true, (72361/500000)⟩, ⟨267, true, (56797/500000)⟩, ⟨127, true, (189807/500000)⟩, ⟨567, true, (110663/1000000)⟩, ⟨146, false, (257113/500000)⟩, ⟨346, true, (52289/200000)⟩, ⟨246, true, (25199/125000)⟩, ⟨679, true, (447/3125)⟩, ⟨79, true, (3811/20000)⟩, ⟨237, true, (215473/1000000)⟩, ⟨236, true, (15723/125000)⟩, ⟨156, true, (211701/1000000)⟩, ⟨468, true, (128727/500000)⟩, ⟨367, true, (88583/500000)⟩, ⟨15, true, (4457/31250)⟩, ⟨28, true, (4849/40000)⟩, ⟨129, true, (21977/62500)⟩, ⟨78, true, (173709/500000)⟩, ⟨14, true, (362769/1000000)⟩, ⟨29, true, (304303/1000000)⟩, ⟨25, true, (367861/1000000)⟩, ⟨289, true, (140509/500000)⟩, ⟨279, true, (37501/200000)⟩, ⟨256, true, (27337/200000)⟩, ⟨358, true, (53697/500000)⟩, ⟨149, true, (20003/125000)⟩, ⟨124, true, (44589/62500)⟩, ⟨58, true, (71051/100000)⟩, ⟨356, false, (303687/500000)⟩, ⟨359, true, (302437/1000000)⟩, ⟨579, true, (116437/1000000)⟩, ⟨589, false, (124904823339/250000000000)⟩, ⟨139, false, (21390788089/31250000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨125, false, (785828150349/1000000000000)⟩, ⟨249, false, (1192736531/1562500000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨48, false, (704763/1000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (168953/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked71 : references state70 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 21, 23, 24, 26, 27, 29, 31, 32, 36, 37, 53, 54, 62, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109] = some kept71 := by decide +kernel

def steps71 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [5, 1, 49, 50, 27, 7], ⟨247, true, (41371/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [6, 2, 50, 51, 60, 7], ⟨347, true, (75159/500000)⟩⟩, ⟨.polynomial 71, [30, 34], ⟨89, true, (435433/1000000)⟩⟩, ⟨.polynomial 47, [68, 7], ⟨35, true, (710513/1000000)⟩⟩, ⟨.polynomial 48, [69, 8], ⟨58, true, (710513/1000000)⟩⟩, ⟨.polynomial 49, [7, 54], ⟨124, true, (178361/250000)⟩⟩, ⟨.polynomial 52, [74, 71, 20], ⟨37, true, (181583/500000)⟩⟩, ⟨.polynomial 53, [73, 7, 59], ⟨45, true, (336611/1000000)⟩⟩]
def state71 : List Endpoint := [⟨45, true, (336611/1000000)⟩, ⟨37, true, (181583/500000)⟩, ⟨124, true, (178361/250000)⟩, ⟨58, true, (710513/1000000)⟩, ⟨35, true, (710513/1000000)⟩, ⟨89, true, (435433/1000000)⟩, ⟨347, true, (75159/500000)⟩, ⟨247, true, (41371/250000)⟩] ++ kept71
theorem checked71 : replayWithCorners facts clauses kept71 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 55, [75, 72, 21], ⟨48, true, (221727/500000)⟩⟩, ⟨.polynomial 56, [75, 18, 57], ⟨49, true, (7531/20000)⟩⟩, ⟨.polynomial 57, [20, 72, 66], ⟨235, true, (401473/1000000)⟩⟩, ⟨.polynomial 58, [22, 72, 66], ⟨123, true, (38973/125000)⟩⟩, ⟨.polynomial 72, [11, 35, 60], ⟨249, true, (445989/1000000)⟩⟩, ⟨.polynomial 59, [37, 74, 25], ⟨125, true, (220693/500000)⟩⟩, ⟨.polynomial 64, [63, 62, 22], ⟨469, true, (4113/12500)⟩⟩, ⟨.polynomial 2, [7, 79, 82, 10, 57], ⟨56, true, (138177/1000000)⟩⟩]
def state72 : List Endpoint := [⟨56, true, (138177/1000000)⟩, ⟨469, true, (4113/12500)⟩, ⟨125, true, (220693/500000)⟩, ⟨249, true, (445989/1000000)⟩, ⟨123, true, (38973/125000)⟩, ⟨235, true, (401473/1000000)⟩, ⟨49, true, (7531/20000)⟩, ⟨48, true, (221727/500000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 3, [10, 76, 3, 77, 52], ⟨246, true, (201597/1000000)⟩⟩, ⟨.polynomial 8, [11, 66, 0, 67, 22], ⟨247, true, (165489/1000000)⟩⟩, ⟨.polynomial 10, [14, 65, 33, 48, 52], ⟨59, true, (125813/1000000)⟩⟩, ⟨.polynomial 65, [15, 23, 3, 75, 48], ⟨57, true, (37653/250000)⟩⟩, ⟨.polynomial 74, [0, 45, 15, 76, 64], ⟨578, true, (18951/200000)⟩⟩, ⟨.polynomial 75, [9, 47, 38, 80, 60], ⟨139, true, (301091/1000000)⟩⟩, ⟨.polynomial 12, [16, 69, 39, 75, 59], ⟨149, true, (80017/500000)⟩⟩, ⟨.polynomial 16, [84, 13, 83, 42, 40, 90, 69], ⟨169, true, (41411/250000)⟩⟩]
def state73 : List Endpoint := [⟨169, true, (41411/250000)⟩, ⟨149, true, (80017/500000)⟩, ⟨139, true, (301091/1000000)⟩, ⟨578, true, (18951/200000)⟩, ⟨57, true, (37653/250000)⟩, ⟨59, true, (125813/1000000)⟩, ⟨247, true, (165489/1000000)⟩, ⟨246, true, (201597/1000000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 17, [43, 86, 74, 45, 90, 10, 64], ⟨17, true, (176783/1000000)⟩⟩, ⟨.polynomial 19, [92, 42, 10, 95, 15, 86, 64], ⟨69, true, (11831/100000)⟩⟩, ⟨.polynomial 20, [83, 86, 73, 37, 56, 87, 59], ⟨256, true, (136697/1000000)⟩⟩, ⟨.polynomial 76, [74, 37, 5, 89, 57, 30, 61], ⟨279, true, (187603/1000000)⟩⟩, ⟨.polynomial 24, [93, 50, 46, 88, 92, 0, 73], ⟨678, true, (161601/1000000)⟩⟩, ⟨.polynomial 78, [45, 59, 26, 18, 49, 54, 73], ⟨289, true, (28127/100000)⟩⟩, ⟨.polynomial 27, [24, 61, 7, 92, 47, 82, 68], ⟨157, true, (171161/1000000)⟩⟩, ⟨.polynomial 80, [100, 15, 4], ⟨25, true, (183937/500000)⟩⟩]
def state74 : List Endpoint := [⟨25, true, (183937/500000)⟩, ⟨157, true, (171161/1000000)⟩, ⟨289, true, (28127/100000)⟩, ⟨678, true, (161601/1000000)⟩, ⟨279, true, (187603/1000000)⟩, ⟨256, true, (136697/1000000)⟩, ⟨69, true, (11831/100000)⟩, ⟨17, true, (176783/1000000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨25, true, (183937/500000)⟩, ⟨157, true, (171161/1000000)⟩, ⟨289, true, (28127/100000)⟩, ⟨678, true, (161601/1000000)⟩, ⟨279, true, (187603/1000000)⟩, ⟨256, true, (136697/1000000)⟩, ⟨69, true, (11831/100000)⟩, ⟨17, true, (176783/1000000)⟩, ⟨169, true, (41411/250000)⟩, ⟨149, true, (80017/500000)⟩, ⟨578, true, (18951/200000)⟩, ⟨57, true, (37653/250000)⟩, ⟨59, true, (125813/1000000)⟩, ⟨247, true, (165489/1000000)⟩, ⟨56, true, (138177/1000000)⟩, ⟨123, true, (38973/125000)⟩, ⟨235, true, (401473/1000000)⟩, ⟨49, true, (7531/20000)⟩, ⟨48, true, (221727/500000)⟩, ⟨37, true, (181583/500000)⟩, ⟨124, true, (178361/250000)⟩, ⟨35, true, (710513/1000000)⟩, ⟨347, true, (75159/500000)⟩, ⟨567, true, (110663/1000000)⟩, ⟨237, true, (215473/1000000)⟩, ⟨359, true, (302437/1000000)⟩, ⟨579, true, (116437/1000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨349, false, (319207260191/500000000000)⟩, ⟨129, false, (534865253101/1000000000000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨58, false, (109214658283/125000000000)⟩, ⟨45, false, (77600271279/125000000000)⟩, ⟨35, false, (217013/250000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (72239/125000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 20, 21, 22, 23, 25, 26, 28, 30, 36, 42, 62, 63, 66, 67, 68, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.polynomial 29, [58, 6, 49], ⟨29, true, (30431/100000)⟩⟩, ⟨.polynomial 79, [35, 12, 46], ⟨37, false, (15611/25000)⟩⟩, ⟨.polynomial 32, [57, 9, 42], ⟨14, true, (362783/1000000)⟩⟩, ⟨.polynomial 35, [57, 56, 6], ⟨78, true, (347601/1000000)⟩⟩, ⟨.polynomial 68, [17, 8, 42], ⟨249, true, (111523/250000)⟩⟩, ⟨.polynomial 39, [55, 54, 13], ⟨129, true, (87911/250000)⟩⟩, ⟨.polynomial 42, [29, 16, 9], ⟨568, true, (367019/1000000)⟩⟩, ⟨.polynomial 43, [4, 40], ⟨15, true, (14263/100000)⟩⟩]
def state75 : List Endpoint := [⟨15, true, (14263/100000)⟩, ⟨568, true, (367019/1000000)⟩, ⟨129, true, (87911/250000)⟩, ⟨249, true, (111523/250000)⟩, ⟨78, true, (347601/1000000)⟩, ⟨14, true, (362783/1000000)⟩, ⟨37, false, (15611/25000)⟩, ⟨29, true, (30431/100000)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [43, 57, 14, 66, 29, 24, 33], ⟨356, true, (204099/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [44, 58, 15, 67, 28, 33, 52], ⟨367, true, (35471/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [44, 1, 24, 67, 28, 57, 51], ⟨468, true, (257799/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [9, 1, 65, 68, 3, 57, 12], ⟨156, true, (211707/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [44, 5, 65, 26, 72, 28, 64], ⟨236, true, (62917/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [45, 23, 9, 24, 73, 29, 65], ⟨237, true, (215723/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [45, 56, 65, 27, 13, 31, 26], ⟨79, true, (190557/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [44, 23, 64, 65, 35, 10], ⟨246, true, (100807/500000)⟩⟩]
def state76 : List Endpoint := [⟨246, true, (100807/500000)⟩, ⟨79, true, (190557/1000000)⟩, ⟨237, true, (215723/1000000)⟩, ⟨236, true, (62917/500000)⟩, ⟨156, true, (211707/1000000)⟩, ⟨468, true, (257799/1000000)⟩, ⟨367, true, (35471/200000)⟩, ⟨356, true, (204099/500000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [45, 24, 65, 66, 67, 17, 42], ⟨567, true, (22133/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [45, 55, 60, 39, 32, 37, 11], ⟨127, true, (2373/6250)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [46, 56, 61, 40, 5, 2, 67], ⟨267, true, (22721/200000)⟩⟩, ⟨.polynomial 48, [73, 2], ⟨58, true, (142103/200000)⟩⟩, ⟨.polynomial 49, [1, 59], ⟨124, true, (142691/200000)⟩⟩, ⟨.polynomial 55, [77, 74, 10], ⟨48, true, (443799/1000000)⟩⟩, ⟨.polynomial 56, [77, 7, 60], ⟨49, true, (376557/1000000)⟩⟩, ⟨.polynomial 58, [10, 73, 67], ⟨123, true, (155917/500000)⟩⟩]
def state77 : List Endpoint := [⟨123, true, (155917/500000)⟩, ⟨49, true, (376557/1000000)⟩, ⟨48, true, (443799/1000000)⟩, ⟨124, true, (142691/200000)⟩, ⟨58, true, (142103/200000)⟩, ⟨267, true, (22721/200000)⟩, ⟨127, true, (2373/6250)⟩, ⟨567, true, (22133/200000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def kept78 : List Endpoint := [⟨123, true, (155917/500000)⟩, ⟨49, true, (376557/1000000)⟩, ⟨48, true, (443799/1000000)⟩, ⟨124, true, (142691/200000)⟩, ⟨58, true, (142103/200000)⟩, ⟨127, true, (2373/6250)⟩, ⟨237, true, (215723/1000000)⟩, ⟨156, true, (211707/1000000)⟩, ⟨129, true, (87911/250000)⟩, ⟨78, true, (347601/1000000)⟩, ⟨14, true, (362783/1000000)⟩, ⟨25, true, (183937/500000)⟩, ⟨289, true, (28127/100000)⟩, ⟨256, true, (136697/1000000)⟩, ⟨149, true, (80017/500000)⟩, ⟨359, true, (302437/1000000)⟩, ⟨135, false, (217013/250000)⟩, ⟨124, false, (831047/1000000)⟩, ⟨245, false, (3853497627/6250000000)⟩, ⟨29, false, (469621550959/1000000000000)⟩, ⟨24, false, (61250640449/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (142427568521/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked78 : references state77 [0, 1, 2, 3, 4, 6, 10, 12, 18, 20, 21, 24, 26, 29, 33, 49, 51, 54, 55, 59, 60, 61, 64, 67, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 83, 84] = some kept78 := by decide +kernel

def steps78 : List Step := [⟨.polynomial 59, [13, 28, 7], ⟨125, true, (110351/250000)⟩⟩, ⟨.polynomial 75, [1, 15, 9, 27, 18], ⟨139, true, (301113/1000000)⟩⟩, ⟨.polynomial 16, [30, 3, 29, 12, 10, 36, 22], ⟨169, true, (165649/1000000)⟩⟩, ⟨.polynomial 17, [13, 32, 25, 14, 36, 2, 21], ⟨17, true, (17679/100000)⟩⟩, ⟨.polynomial 76, [25, 10, 2, 33, 19, 9, 20], ⟨279, true, (37531/200000)⟩⟩, ⟨.polynomial 24, [37, 17, 14, 32, 36, 0, 24], ⟨678, true, (80849/500000)⟩⟩, ⟨.polynomial 32, [39, 2, 28], ⟨14, true, (36279/100000)⟩⟩, ⟨.polynomial 35, [39, 38, 1], ⟨78, true, (173849/500000)⟩⟩]
def state78 : List Endpoint := [⟨78, true, (173849/500000)⟩, ⟨14, true, (36279/100000)⟩, ⟨678, true, (80849/500000)⟩, ⟨279, true, (37531/200000)⟩, ⟨17, true, (17679/100000)⟩, ⟨169, true, (165649/1000000)⟩, ⟨139, true, (301113/1000000)⟩, ⟨125, true, (110351/250000)⟩] ++ kept78
theorem checked78 : replayWithCorners facts clauses kept78 steps78 = some state78 := by
  decide +kernel

def steps79 : List Step := [⟨.polynomial 39, [36, 35, 5], ⟨129, true, (351649/1000000)⟩⟩]
def state79 : List Endpoint := [⟨129, true, (351649/1000000)⟩] ++ state78
theorem checked79 : replayWithCorners facts clauses state78 steps79 = some state79 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-443799/1000000),[])]
def factor3 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-142103/200000),[])]
def factor4 : Polynomial := [(1,[5]), (-1,[0]), ((-36279/100000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[5]), (-1,[1, 5]), (1,[1, 3]), ((-142691/200000),[])]
def factor7 : Polynomial := [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5]), ((-351649/1000000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-302437/1000000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor18 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-173849/500000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[6]), (-1,[1])]
def factor27 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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
  · have he := hb (⟨48, true, (443799/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((443799/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (142103/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((142103/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (36279/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((36279/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨124, true, (142691/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,1) true hs (by decide) (by decide +kernel)
    change (((142691/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,1)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨129, true, (351649/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,9) false hs (by decide) (by decide +kernel)
    change (((351649/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,9)) at he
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
  · have he := hb (⟨359, true, (302437/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((302437/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (173849/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((173849/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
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
  · have he := p.order.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]

def terminalBox : Box := [((63399/500000),(461723/1000000)), ((33351/250000),(37319/100000)), ((122609/200000),(216651/250000)), ((570553/1000000),(823927/1000000)), ((122609/200000),(216651/250000)), ((25863/40000),(823927/1000000)), ((16861/100000),(37319/100000)), ((109899/500000),(119841/250000)), ((491579/1000000),(773727/1000000)), ((7414/15625),(731391/1000000)), ((78287/100000),1), ((63399/500000),(190357/500000)), ((67683/200000),(70537/125000)), ((222967/250000),1)]

def box0 : Box := [((63171/500000),(468257/1000000)), ((13197/100000),(76277/200000)), ((72239/125000),(217013/250000)), ((570083/1000000),(831047/1000000)), ((72239/125000),(217013/250000)), ((640957/1000000),(831047/1000000)), ((33051/200000),(76277/200000)), ((219281/1000000),(61831/125000)), ((461833/1000000),(31009/40000)), ((464393/1000000),(4617/6250)), ((388149/500000),1), ((15793/125000),(24203/62500)), ((158803/500000),(141517/250000)), ((171677/200000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(63171/500000)⟩, ⟨1,1,true,(13197/100000)⟩, ⟨2,3,true,(570083/1000000)⟩, ⟨2,11,false,(24203/62500)⟩, ⟨3,10,true,(388149/500000)⟩, ⟨4,0,false,(468257/1000000)⟩, ⟨5,11,true,(15793/125000)⟩, ⟨6,5,true,(640957/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((63171/500000),(468257/1000000)), ((13197/100000),(76277/200000)), ((72239/125000),(86803/100000)), ((570083/1000000),(831047/1000000)), ((599383/1000000),(217013/250000)), ((640957/1000000),(12899/15625)), ((33051/200000),(76277/200000)), ((219281/1000000),(122559/250000)), ((461833/1000000),(31009/40000)), ((464393/1000000),(736809/1000000)), ((388149/500000),1), ((15793/125000),(24203/62500)), ((334991/1000000),(113123/200000)), ((221663/250000),1)]
def cutGroup1 : List Cut := [⟨7,12,true,(334991/1000000)⟩, ⟨8,2,false,(86803/100000)⟩, ⟨9,4,true,(599383/1000000)⟩, ⟨9,12,false,(113123/200000)⟩, ⟨10,5,false,(12899/15625)⟩, ⟨10,13,true,(221663/250000)⟩, ⟨11,7,false,(122559/250000)⟩, ⟨12,9,false,(736809/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((63171/500000),(468257/1000000)), ((13197/100000),(76277/200000)), ((599383/1000000),(86803/100000)), ((570083/1000000),(12899/15625)), ((599383/1000000),(217013/250000)), ((640957/1000000),(12899/15625)), ((33251/200000),(189351/500000)), ((109671/500000),(122559/250000)), ((480933/1000000),(775047/1000000)), ((11851/25000),(736809/1000000)), ((388149/500000),1), ((15793/125000),(24203/62500)), ((334991/1000000),(113123/200000)), ((221663/250000),1)]
def cutGroup2 : List Cut := [⟨13,7,true,(109671/500000)⟩, ⟨14,6,true,(33251/200000)⟩, ⟨15,6,false,(189351/500000)⟩, ⟨16,8,false,(775047/1000000)⟩, ⟨17,8,true,(480933/1000000)⟩, ⟨18,9,true,(11851/25000)⟩, ⟨19,3,false,(12899/15625)⟩, ⟨20,2,true,(599383/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((126717/1000000),(468257/1000000)), ((33269/250000),(189351/500000)), ((599383/1000000),(86699/100000)), ((570083/1000000),(206297/250000)), ((599383/1000000),(86699/100000)), ((640957/1000000),(206297/250000)), ((33251/200000),(189351/500000)), ((109671/500000),(122559/250000)), ((480933/1000000),(775047/1000000)), ((11851/25000),(736809/1000000)), ((388149/500000),1), ((15793/125000),(24203/62500)), ((334991/1000000),(113123/200000)), ((221663/250000),1)]
def cutGroup3 : List Cut := [⟨20,4,false,(86803/100000)⟩, ⟨21,2,false,(86699/100000)⟩, ⟨22,4,false,(86699/100000)⟩, ⟨23,3,false,(206297/250000)⟩, ⟨24,5,false,(206297/250000)⟩, ⟨25,1,true,(33269/250000)⟩, ⟨26,1,false,(189351/500000)⟩, ⟨0,0,true,(126717/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((126717/1000000),(231199/500000)), ((133147/1000000),(189351/500000)), ((599383/1000000),(86699/100000)), ((570143/1000000),(206297/250000)), ((599383/1000000),(86699/100000)), ((645349/1000000),(206297/250000)), ((33251/200000),(189351/500000)), ((109671/500000),(122559/250000)), ((480933/1000000),(775047/1000000)), ((11851/25000),(736809/1000000)), ((778721/1000000),1), ((12673/100000),(381389/1000000)), ((168391/500000),(113123/200000)), ((221663/250000),1)]
def cutGroup4 : List Cut := [⟨1,1,true,(133147/1000000)⟩, ⟨2,3,true,(570143/1000000)⟩, ⟨2,11,false,(381389/1000000)⟩, ⟨3,10,true,(778721/1000000)⟩, ⟨4,0,false,(231199/500000)⟩, ⟨5,11,true,(12673/100000)⟩, ⟨6,5,true,(645349/1000000)⟩, ⟨7,12,true,(168391/500000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((126717/1000000),(231199/500000)), ((133147/1000000),(189351/500000)), ((599383/1000000),(17337/20000)), ((570143/1000000),(206297/250000)), ((610119/1000000),(86699/100000)), ((645349/1000000),(412299/500000)), ((33251/200000),(189351/500000)), ((219719/1000000),(30319/62500)), ((480933/1000000),(775047/1000000)), ((11851/25000),(91507/125000)), ((778721/1000000),1), ((12673/100000),(381389/1000000)), ((168391/500000),(564553/1000000)), ((44519/50000),1)]
def cutGroup5 : List Cut := [⟨8,2,false,(17337/20000)⟩, ⟨9,4,true,(610119/1000000)⟩, ⟨9,12,false,(564553/1000000)⟩, ⟨10,5,false,(412299/500000)⟩, ⟨10,13,true,(44519/50000)⟩, ⟨11,7,false,(30319/62500)⟩, ⟨12,9,false,(91507/125000)⟩, ⟨13,7,true,(219719/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((126717/1000000),(231199/500000)), ((133147/1000000),(189351/500000)), ((610119/1000000),(17337/20000)), ((570143/1000000),(412299/500000)), ((610119/1000000),(17337/20000)), ((645349/1000000),(412299/500000)), ((167599/1000000),(18793/50000)), ((219719/1000000),(30319/62500)), ((243963/500000),(773953/1000000)), ((474421/1000000),(91507/125000)), ((778721/1000000),1), ((12673/100000),(381389/1000000)), ((168391/500000),(564553/1000000)), ((44519/50000),1)]
def cutGroup6 : List Cut := [⟨14,6,true,(167599/1000000)⟩, ⟨15,6,false,(18793/50000)⟩, ⟨16,8,false,(773953/1000000)⟩, ⟨17,8,true,(243963/500000)⟩, ⟨18,9,true,(474421/1000000)⟩, ⟨19,3,false,(412299/500000)⟩, ⟨20,2,true,(610119/1000000)⟩, ⟨20,4,false,(17337/20000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((63377/500000),(231199/500000)), ((133283/1000000),(18793/50000)), ((610119/1000000),(866733/1000000)), ((570143/1000000),(824513/1000000)), ((610119/1000000),(866733/1000000)), ((645349/1000000),(824513/1000000)), ((167599/1000000),(18793/50000)), ((219719/1000000),(30319/62500)), ((243963/500000),(773953/1000000)), ((474421/1000000),(91507/125000)), ((778721/1000000),1), ((63377/500000),(381389/1000000)), ((168391/500000),(564553/1000000)), ((44519/50000),1)]
def cutGroup7 : List Cut := [⟨27,0,true,(63377/500000)⟩, ⟨28,11,true,(63377/500000)⟩, ⟨21,2,false,(866733/1000000)⟩, ⟨22,4,false,(866733/1000000)⟩, ⟨23,3,false,(824513/1000000)⟩, ⟨24,5,false,(824513/1000000)⟩, ⟨25,1,true,(133283/1000000)⟩, ⟨26,1,false,(18793/50000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((63399/500000),(461723/1000000)), ((133283/1000000),(18793/50000)), ((610119/1000000),(866733/1000000)), ((570553/1000000),(824513/1000000)), ((610119/1000000),(866733/1000000)), ((25863/40000),(824513/1000000)), ((167599/1000000),(18793/50000)), ((219719/1000000),(30319/62500)), ((243963/500000),(773953/1000000)), ((474421/1000000),(91507/125000)), ((156101/200000),1), ((63399/500000),(190357/500000)), ((67683/200000),(564553/1000000)), ((44519/50000),1)]
def cutGroup8 : List Cut := [⟨0,0,true,(63399/500000)⟩, ⟨2,3,true,(570553/1000000)⟩, ⟨2,11,false,(190357/500000)⟩, ⟨3,10,true,(156101/200000)⟩, ⟨4,0,false,(461723/1000000)⟩, ⟨5,11,true,(63399/500000)⟩, ⟨6,5,true,(25863/40000)⟩, ⟨7,12,true,(67683/200000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((63399/500000),(461723/1000000)), ((133283/1000000),(18793/50000)), ((610119/1000000),(216677/250000)), ((570553/1000000),(824513/1000000)), ((122609/200000),(866733/1000000)), ((25863/40000),(82397/100000)), ((167599/1000000),(18793/50000)), ((219719/1000000),(119841/250000)), ((243963/500000),(773953/1000000)), ((474421/1000000),(731391/1000000)), ((78287/100000),1), ((63399/500000),(190357/500000)), ((67683/200000),(70537/125000)), ((222967/250000),1)]
def cutGroup9 : List Cut := [⟨8,2,false,(216677/250000)⟩, ⟨8,10,true,(78287/100000)⟩, ⟨9,4,true,(122609/200000)⟩, ⟨9,12,false,(70537/125000)⟩, ⟨10,5,false,(82397/100000)⟩, ⟨10,13,true,(222967/250000)⟩, ⟨11,7,false,(119841/250000)⟩, ⟨12,9,false,(731391/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((63399/500000),(461723/1000000)), ((133283/1000000),(18793/50000)), ((122609/200000),(216677/250000)), ((570553/1000000),(82397/100000)), ((122609/200000),(866733/1000000)), ((25863/40000),(82397/100000)), ((16861/100000),(37319/100000)), ((109899/500000),(119841/250000)), ((491579/1000000),(773727/1000000)), ((7414/15625),(731391/1000000)), ((78287/100000),1), ((63399/500000),(190357/500000)), ((67683/200000),(70537/125000)), ((222967/250000),1)]
def cutGroup10 : List Cut := [⟨13,7,true,(109899/500000)⟩, ⟨14,6,true,(16861/100000)⟩, ⟨15,6,false,(37319/100000)⟩, ⟨16,8,false,(773727/1000000)⟩, ⟨17,8,true,(491579/1000000)⟩, ⟨18,9,true,(7414/15625)⟩, ⟨19,3,false,(82397/100000)⟩, ⟨20,2,true,(122609/200000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def cutGroup11 : List Cut := [⟨20,4,false,(216677/250000)⟩, ⟨21,2,false,(216651/250000)⟩, ⟨22,4,false,(216651/250000)⟩, ⟨23,3,false,(823927/1000000)⟩, ⟨24,5,false,(823927/1000000)⟩, ⟨25,1,true,(33351/250000)⟩, ⟨26,1,false,(37319/100000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state79, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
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
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hkept53 := retain_endpoints hstate52 retainChecked53
  have hstate53 := replayWithCorners_sound hs hx hr hkept53 checked53
  have hstate54 := replayWithCorners_sound hs hx hr hstate53 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hstate56 := replayWithCorners_sound hs hx hr hstate55 checked56
  have hkept57 := retain_endpoints hstate56 retainChecked57
  have hstate57 := replayWithCorners_sound hs hx hr hkept57 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hstate64 := replayWithCorners_sound hs hx hr hstate63 checked64
  have hstate65 := replayWithCorners_sound hs hx hr hstate64 checked65
  have hstate66 := replayWithCorners_sound hs hx hr hstate65 checked66
  have hkept67 := retain_endpoints hstate66 retainChecked67
  have hstate67 := replayWithCorners_sound hs hx hr hkept67 checked67
  have hstate68 := replayWithCorners_sound hs hx hr hstate67 checked68
  have hstate69 := replayWithCorners_sound hs hx hr hstate68 checked69
  have hstate70 := replayWithCorners_sound hs hx hr hstate69 checked70
  have hkept71 := retain_endpoints hstate70 retainChecked71
  have hstate71 := replayWithCorners_sound hs hx hr hkept71 checked71
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hkept78 := retain_endpoints hstate77 retainChecked78
  have hstate78 := replayWithCorners_sound hs hx hr hkept78 checked78
  have hstate79 := replayWithCorners_sound hs hx hr hstate78 checked79
  exact coordinate_bounds p hbox hs hstate79


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (5,6,2) true, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,7,9) false, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) false, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (1,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,4,6) false :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) false :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (1,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,4,6) false hAEP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) false hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-117401877201/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((17488282709/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-49821921721/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,7,8) false) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-17461467001/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-50724905983/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,1,7) false) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-6432680083/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,6,8) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-20950738931/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,7,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((17092923897/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,9) true) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-47971/200000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-4113563191/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,6,9) false) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-6942017491/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (4,1,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-96356787781/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,7,9) false) := by
    apply Bracket.fact_intro (4,7,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 7 9 true
            [(1,[8, 13]), (-1,[3, 8]), (-1,[13]), (-1,[9, 12]), (1,[9]), (1,[3, 12])] ((6740619847/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,7,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-23695585223/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (5,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((3153555153/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-15673415607/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (5,6,2) true) :: (Bracket.fact (7,8,5) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨1, .central false, .hull 4, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb19 := (Bracket.fact (0,4,7) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  have hf19 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb20 := (Bracket.fact (2,5,7) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  exact ht20

def seeds : List Endpoint := [⟨146, false, (604129/1000000)⟩, ⟨145, false, (52413246161/125000000000)⟩, ⟨139, false, (6711392049/10000000000)⟩, ⟨138, false, (110443497283/200000000000)⟩, ⟨135, false, (216651/250000)⟩, ⟨349, false, (61323007201/100000000000)⟩, ⟨134, false, (823927/1000000)⟩, ⟨129, false, (265323696631/500000000000)⟩, ⟨125, false, (389863558389/500000000000)⟩, ⟨249, false, (749626358917/1000000000000)⟩, ⟨124, false, (823927/1000000)⟩, ⟨245, false, (592935388527/1000000000000)⟩, ⟨123, false, (1510258191/2500000000)⟩, ⟨235, false, (1833/2500)⟩, ⟨58, false, (436601/500000)⟩, ⟨48, false, (697129/1000000)⟩, ⟨14, false, (697129/1000000)⟩, ⟨45, false, (24046408641/40000000000)⟩, ⟨39, false, (103533993777/125000000000)⟩, ⟨37, false, (311024874159/500000000000)⟩, ⟨35, false, (216651/250000)⟩, ⟨29, false, (230714017819/500000000000)⟩, ⟨27, false, (457884952541/1000000000000)⟩, ⟨24, false, (14922347769/25000000000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (19589112659/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (32419771349/200000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (176073/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (6409602921/20000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (122609/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (44380384981/200000000000)⟩, ⟨134, true, (72586753839/125000000000)⟩, ⟨345, true, (33349/250000)⟩, ⟨289, true, (73155938139/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (17741115183/40000000000)⟩, ⟨249, true, (200787193909/500000000000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (10695949957/50000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (177828497/1562500000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨15, true, (5666129717/50000000000)⟩, ⟨49, true, (279/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨39, true, (41995223057/100000000000)⟩, ⟨37, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,6) true (604129/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 true
              [(-1,[7]), (-1,[5, 6]), (1,[5]), (1,[3, 6])] ((604129/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (52413246161/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((52413246161/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (6711392049/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((6711392049/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (110443497283/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((110443497283/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (216651/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((216651/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (61323007201/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((61323007201/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (823927/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((823927/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (265323696631/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((265323696631/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (389863558389/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((389863558389/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (749626358917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((749626358917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (823927/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((823927/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (592935388527/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((592935388527/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (1510258191/2500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((1510258191/2500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (1833/2500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((1833/2500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (436601/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((436601/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (697129/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((697129/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (697129/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((697129/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (24046408641/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((24046408641/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (103533993777/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((103533993777/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (311024874159/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((311024874159/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (216651/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((216651/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (230714017819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((230714017819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (457884952541/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((457884952541/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (14922347769/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((14922347769/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (1,6,9) true (19589112659/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 9 false
              [(-1,[6, 13]), (1,[5, 6]), (1,[7, 12]), (-1,[5, 12])] ((-19589112659/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (32419771349/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-32419771349/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (176073/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-176073/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (6409602921/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-6409602921/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (122609/200000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-122609/200000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (44380384981/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-44380384981/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (72586753839/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-72586753839/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (33349/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-33349/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,8,9) true (73155938139/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 8 9 false
              [(-1,[10, 13]), (1,[1, 13]), (1,[11, 12]), (-1,[1, 11])] ((-73155938139/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (17741115183/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-17741115183/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (2,4,9) true (200787193909/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 4 9 false
              [(-1,[13]), (1,[1, 13]), (1,[3, 12]), (-1,[1, 3])] ((-200787193909/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,9) true (10695949957/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 9 false
              [(-1,[2, 13]), (1,[1, 13])] ((-10695949957/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (177828497/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-177828497/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,5,1) true (5666129717/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 5 1 false
              [(-1,[4, 5]), (1,[0, 4])] ((-5666129717/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,9) true (41995223057/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-41995223057/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,2,9) 6
def clause : Clause := [[(1,[29]), (-1,[26]), (-1,[269]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (2,1,9) 6
def clause : Clause := [[(1,[129]), (-1,[126]), (-1,[169]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (1,[246, 129]), (-1,[249, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,2,3,1,9⟩
def clause : Clause := [[(-1,[235, 159]), (-1,[125, 359]), (1,[259, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,4,1,6,9⟩
def clause : Clause := [[(1,[145, 569]), (-1,[456, 159]), (-1,[459, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 3 2 5 6 9
def clause : Clause := [[(1,[256, 39]), (-1,[569, 23]), (-1,[269, 35]), (-1,[259, 36])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 1 6 9
def clause : Clause := [[(-1,[126, 49]), (1,[169, 24]), (-1,[269, 14]), (-1,[129, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [[(1,[137, 69]), (-1,[179, 36]), (-1,[379, 16]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 1 0 4 6 9
def clause : Clause := [[(-1,[46, 129]), (-1,[469, 12]), (1,[69, 124]), (-1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 3 5 1 9
def clause : Clause := [[(-1,[135, 269]), (-1,[159, 236]), (1,[139, 256]), (-1,[359, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 7 0 3 5 9
def clause : Clause := [[(1,[35, 279]), (-1,[359, 27]), (-1,[59, 237]), (-1,[39, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 9 0 3 6 7
def clause : Clause := [[(-1,[36, 279]), (1,[367, 29]), (-1,[67, 239]), (-1,[37, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 9 0 4 6 8
def clause : Clause := [[(-1,[46, 289]), (1,[468, 29]), (-1,[68, 249]), (-1,[48, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 9 0 6 7 8
def clause : Clause := [[(-1,[67, 289]), (1,[678, 29]), (-1,[78, 269]), (-1,[68, 279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(-1,[26]), (-1,[69]), (1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,4,1,7)
def clause : Clause := [[(1,[124]), (-1,[127]), (-1,[247]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,9)
def clause : Clause := [[(-1,[126]), (-1,[269]), (1,[129]), (-1,[169])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C43

namespace C44
def rel : Relation := Relation.supportPent (1,9,5,7,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C45

namespace C46
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C46

namespace C47
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,2,5,1,9⟩
def clause : Clause := [[(-1,[235, 139]), (-1,[123, 359]), (1,[239, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 7 3 5 1 9
def clause : Clause := [[(1,[135, 279]), (-1,[159, 237]), (-1,[139, 257]), (-1,[359, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 3 7 2 4 1 9
def clause : Clause := [[(-1,[124, 379]), (-1,[149, 237]), (-1,[129, 347]), (1,[249, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 4 1 0 2 5 7
def clause : Clause := [[(-1,[25, 147]), (-1,[257, 14]), (1,[57, 124]), (-1,[27, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,9,5,7,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C45.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C45.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C46.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C46.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C47.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C47.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [21, 84, 53], ⟨69, false, (275429/1000000)⟩⟩, ⟨.polynomial 1, [81, 76, 50], ⟨34, true, (407901/1000000)⟩⟩, ⟨.polynomial 2, [64, 58, 48], ⟨235, true, (29981/100000)⟩⟩, ⟨.polynomial 3, [58, 56, 28], ⟨129, true, (56789/200000)⟩⟩, ⟨.polynomial 4, [81, 70, 79, 74, 19], ⟨56, true, (64901/500000)⟩⟩, ⟨.polynomial 5, [64, 58, 63, 60, 12], ⟨246, true, (192007/1000000)⟩⟩, ⟨.polynomial 6, [94, 51, 88, 67, 19], ⟨38, true, (6239/62500)⟩⟩, ⟨.polynomial 7, [71, 55, 68, 57, 10], ⟨234, true, (72391/500000)⟩⟩]
def state0 : List Endpoint := [⟨234, true, (72391/500000)⟩, ⟨38, true, (6239/62500)⟩, ⟨246, true, (192007/1000000)⟩, ⟨56, true, (64901/500000)⟩, ⟨129, true, (56789/200000)⟩, ⟨235, true, (29981/100000)⟩, ⟨34, true, (407901/1000000)⟩, ⟨69, false, (275429/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [6, 42, 82, 58, 24], ⟨347, true, (65941/500000)⟩⟩, ⟨.polynomial 9, [68, 42, 3, 43, 9], ⟨247, true, (17049/125000)⟩⟩, ⟨.polynomial 10, [96, 56, 92, 66, 23], ⟨57, true, (15427/125000)⟩⟩, ⟨.polynomial 11, [93, 40, 82, 55, 15], ⟨59, true, (1387/12500)⟩⟩, ⟨.polynomial 12, [9, 41, 69, 56, 16], ⟨259, true, (87483/500000)⟩⟩, ⟨.polynomial 13, [52, 42, 49, 43, 14], ⟨569, true, (97833/1000000)⟩⟩, ⟨.polynomial 14, [73, 43, 10, 54, 22], ⟨149, true, (146893/1000000)⟩⟩, ⟨.polynomial 15, [8, 52, 85, 63, 30], ⟨358, true, (105899/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (105899/1000000)⟩, ⟨149, true, (146893/1000000)⟩, ⟨569, true, (97833/1000000)⟩, ⟨259, true, (87483/500000)⟩, ⟨59, true, (1387/12500)⟩, ⟨57, true, (15427/125000)⟩, ⟨247, true, (17049/125000)⟩, ⟨347, true, (65941/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [2, 104, 69, 98, 3, 96, 34], ⟨256, true, (54277/500000)⟩⟩, ⟨.polynomial 17, [14, 91, 63, 104, 73, 15, 34], ⟨237, true, (30529/200000)⟩⟩, ⟨.polynomial 18, [73, 90, 71, 94, 14, 93, 41], ⟨169, true, (6559/50000)⟩⟩, ⟨.polynomial 19, [43, 99, 60, 88, 61, 86, 18], ⟨137, true, (34203/200000)⟩⟩, ⟨.polynomial 20, [96, 76, 54, 106, 94, 77, 31], ⟨17, true, (78543/500000)⟩⟩, ⟨.polynomial 21, [56, 77, 54, 78, 55, 4, 32], ⟨167, true, (8147/62500)⟩⟩, ⟨.polynomial 22, [97, 18, 54, 107, 94, 77, 32], ⟨69, true, (95033/1000000)⟩⟩, ⟨.polynomial 23, [70, 76, 52, 86, 67, 78, 25], ⟨256, true, (68249/500000)⟩⟩]
def state2 : List Endpoint := [⟨256, true, (68249/500000)⟩, ⟨69, true, (95033/1000000)⟩, ⟨167, true, (8147/62500)⟩, ⟨17, true, (78543/500000)⟩, ⟨137, true, (34203/200000)⟩, ⟨169, true, (6559/50000)⟩, ⟨237, true, (30529/200000)⟩, ⟨256, true, (54277/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [68, 107, 12, 6, 102, 80, 44], ⟨279, true, (30887/200000)⟩⟩, ⟨.polynomial 25, [105, 0, 92, 85, 104, 78, 46], ⟨367, true, (130473/1000000)⟩⟩, ⟨.polynomial 26, [101, 78, 92, 84, 99, 79, 47], ⟨468, true, (98073/500000)⟩⟩, ⟨.polynomial 27, [94, 79, 92, 80, 93, 2, 48], ⟨678, true, (29267/200000)⟩⟩, ⟨.polynomial 28, [87, 54, 13, 84, 24, 66, 37], ⟨157, true, (139549/1000000)⟩⟩, ⟨.polynomial 29, [113, 104, 23], ⟨24, true, (378007/1000000)⟩⟩, ⟨.polynomial 30, [114, 7, 83], ⟨29, true, (281033/1000000)⟩⟩, ⟨.polynomial 31, [111, 98, 5], ⟨37, true, (316473/1000000)⟩⟩]
def state3 : List Endpoint := [⟨37, true, (316473/1000000)⟩, ⟨29, true, (281033/1000000)⟩, ⟨24, true, (378007/1000000)⟩, ⟨157, true, (139549/1000000)⟩, ⟨678, true, (29267/200000)⟩, ⟨468, true, (98073/500000)⟩, ⟨367, true, (130473/1000000)⟩, ⟨279, true, (30887/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, true, (316473/1000000)⟩, ⟨29, true, (281033/1000000)⟩, ⟨24, true, (378007/1000000)⟩, ⟨157, true, (139549/1000000)⟩, ⟨678, true, (29267/200000)⟩, ⟨468, true, (98073/500000)⟩, ⟨279, true, (30887/200000)⟩, ⟨256, true, (68249/500000)⟩, ⟨69, true, (95033/1000000)⟩, ⟨167, true, (8147/62500)⟩, ⟨17, true, (78543/500000)⟩, ⟨137, true, (34203/200000)⟩, ⟨169, true, (6559/50000)⟩, ⟨237, true, (30529/200000)⟩, ⟨358, true, (105899/1000000)⟩, ⟨149, true, (146893/1000000)⟩, ⟨259, true, (87483/500000)⟩, ⟨59, true, (1387/12500)⟩, ⟨57, true, (15427/125000)⟩, ⟨247, true, (17049/125000)⟩, ⟨347, true, (65941/500000)⟩, ⟨234, true, (72391/500000)⟩, ⟨246, true, (192007/1000000)⟩, ⟨56, true, (64901/500000)⟩, ⟨139, false, (6711392049/10000000000)⟩, ⟨135, false, (216651/250000)⟩, ⟨349, false, (61323007201/100000000000)⟩, ⟨134, false, (823927/1000000)⟩, ⟨129, false, (265323696631/500000000000)⟩, ⟨125, false, (389863558389/500000000000)⟩, ⟨249, false, (749626358917/1000000000000)⟩, ⟨124, false, (823927/1000000)⟩, ⟨245, false, (592935388527/1000000000000)⟩, ⟨123, false, (1510258191/2500000000)⟩, ⟨235, false, (1833/2500)⟩, ⟨58, false, (436601/500000)⟩, ⟨48, false, (697129/1000000)⟩, ⟨14, false, (697129/1000000)⟩, ⟨45, false, (24046408641/40000000000)⟩, ⟨37, false, (311024874159/500000000000)⟩, ⟨35, false, (216651/250000)⟩, ⟨29, false, (230714017819/500000000000)⟩, ⟨27, false, (457884952541/1000000000000)⟩, ⟨24, false, (14922347769/25000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (176073/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (6409602921/20000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (122609/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72586753839/125000000000)⟩, ⟨345, true, (33349/250000)⟩, ⟨289, true, (73155938139/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (17741115183/40000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (41995223057/100000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 20, 21, 22, 23, 24, 26, 27, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 59, 60, 61, 63, 64, 65, 66, 68, 69, 70, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 96, 98, 99, 100, 102, 106, 107, 110, 112, 113, 114, 116, 117, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [77, 18, 53], ⟨45, true, (38677/125000)⟩⟩, ⟨.polynomial 33, [78, 11, 51], ⟨14, true, (171543/500000)⟩⟩, ⟨.polynomial 34, [80, 75, 7], ⟨48, true, (191073/500000)⟩⟩, ⟨.polynomial 35, [77, 76, 7], ⟨78, true, (66467/200000)⟩⟩, ⟨.polynomial 36, [17, 72, 63], ⟨235, true, (67729/200000)⟩⟩, ⟨.polynomial 37, [36, 24, 55], ⟨127, false, (118907/200000)⟩⟩, ⟨.polynomial 38, [73, 72, 15], ⟨127, true, (4943/15625)⟩⟩, ⟨.polynomial 39, [74, 72, 19], ⟨129, true, (15859/50000)⟩⟩]
def state4 : List Endpoint := [⟨129, true, (15859/50000)⟩, ⟨127, true, (4943/15625)⟩, ⟨127, false, (118907/200000)⟩, ⟨235, true, (67729/200000)⟩, ⟨78, true, (66467/200000)⟩, ⟨48, true, (191073/500000)⟩, ⟨14, true, (171543/500000)⟩, ⟨45, true, (38677/125000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [28, 63, 55], ⟨349, true, (158941/500000)⟩⟩, ⟨.polynomial 41, [59, 58, 18], ⟨146, true, (4943/15625)⟩⟩, ⟨.polynomial 42, [55, 54, 14], ⟨568, true, (66467/200000)⟩⟩, ⟨.polynomial 43, [9, 49], ⟨15, true, (141473/1000000)⟩⟩, ⟨.polynomial 44, [4, 6], ⟨179, true, (26569/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [55, 79, 87, 96, 88, 5, 0], ⟨169, true, (1173/8000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [55, 79, 22, 97, 96, 9, 72], ⟨356, true, (187463/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [56, 80, 23, 98, 15, 28, 70], ⟨367, true, (37581/250000)⟩⟩]
def state5 : List Endpoint := [⟨367, true, (37581/250000)⟩, ⟨356, true, (187463/500000)⟩, ⟨169, true, (1173/8000)⟩, ⟨179, true, (26569/200000)⟩, ⟨15, true, (141473/1000000)⟩, ⟨568, true, (66467/200000)⟩, ⟨146, true, (4943/15625)⟩, ⟨349, true, (158941/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 1, 39, 96, 13, 77, 68], ⟨468, true, (43619/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [54, 67, 27, 94, 19, 87], ⟨247, true, (14301/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [54, 1, 91, 96, 17, 94], ⟨56, true, (6693/50000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [55, 2, 92, 97, 59, 82, 33], ⟨356, false, (75433/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [55, 9, 93, 1, 105, 15, 91], ⟨236, true, (59581/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [56, 65, 17, 39, 106, 16, 92], ⟨237, true, (18649/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,9, true⟩, [56, 81, 90, 0, 23, 101, 39], ⟨79, true, (6869/40000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [57, 82, 91, 1, 15, 79, 69], ⟨179, true, (150289/1000000)⟩⟩]
def state6 : List Endpoint := [⟨179, true, (150289/1000000)⟩, ⟨79, true, (6869/40000)⟩, ⟨237, true, (18649/100000)⟩, ⟨236, true, (59581/500000)⟩, ⟨356, false, (75433/125000)⟩, ⟨56, true, (6693/50000)⟩, ⟨247, true, (14301/100000)⟩, ⟨468, true, (43619/200000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 5,9, false⟩, [57, 81, 91, 3, 40, 82, 70], ⟨569, true, (33563/250000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [57, 78, 93, 7, 90, 73, 0], ⟨679, true, (132123/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 76, 19, 8, 42, 77, 72], ⟨579, true, (102251/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [55, 13, 92, 94, 48, 89, 18], ⟨346, true, (50303/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [56, 14, 93, 95, 59, 43], ⟨146, false, (63673/125000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [57, 15, 94, 96, 97, 32, 2], ⟨567, true, (102779/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [57, 80, 41, 50, 88, 81, 76], ⟨579, true, (56997/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 0,1, true⟩, [57, 78, 86, 51, 112, 29, 106], ⟨17, true, (31827/200000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (31827/200000)⟩, ⟨579, true, (56997/500000)⟩, ⟨567, true, (102779/1000000)⟩, ⟨146, false, (63673/125000)⟩, ⟨346, true, (50303/200000)⟩, ⟨579, true, (102251/1000000)⟩, ⟨679, true, (132123/1000000)⟩, ⟨569, true, (33563/250000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨17, true, (31827/200000)⟩, ⟨579, true, (56997/500000)⟩, ⟨567, true, (102779/1000000)⟩, ⟨146, false, (63673/125000)⟩, ⟨346, true, (50303/200000)⟩, ⟨679, true, (132123/1000000)⟩, ⟨179, true, (150289/1000000)⟩, ⟨79, true, (6869/40000)⟩, ⟨237, true, (18649/100000)⟩, ⟨236, true, (59581/500000)⟩, ⟨356, false, (75433/125000)⟩, ⟨56, true, (6693/50000)⟩, ⟨468, true, (43619/200000)⟩, ⟨367, true, (37581/250000)⟩, ⟨169, true, (1173/8000)⟩, ⟨15, true, (141473/1000000)⟩, ⟨146, true, (4943/15625)⟩, ⟨129, true, (15859/50000)⟩, ⟨78, true, (66467/200000)⟩, ⟨279, true, (30887/200000)⟩, ⟨256, true, (68249/500000)⟩, ⟨358, true, (105899/1000000)⟩, ⟨347, true, (65941/500000)⟩, ⟨246, true, (192007/1000000)⟩, ⟨139, false, (6711392049/10000000000)⟩, ⟨135, false, (216651/250000)⟩, ⟨349, false, (61323007201/100000000000)⟩, ⟨134, false, (823927/1000000)⟩, ⟨129, false, (265323696631/500000000000)⟩, ⟨125, false, (389863558389/500000000000)⟩, ⟨249, false, (749626358917/1000000000000)⟩, ⟨124, false, (823927/1000000)⟩, ⟨245, false, (592935388527/1000000000000)⟩, ⟨235, false, (1833/2500)⟩, ⟨58, false, (436601/500000)⟩, ⟨48, false, (697129/1000000)⟩, ⟨45, false, (24046408641/40000000000)⟩, ⟨37, false, (311024874159/500000000000)⟩, ⟨35, false, (216651/250000)⟩, ⟨29, false, (230714017819/500000000000)⟩, ⟨24, false, (14922347769/25000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (176073/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (6409602921/20000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (122609/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72586753839/125000000000)⟩, ⟨345, true, (33349/250000)⟩, ⟨289, true, (73155938139/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨125, true, (17741115183/40000000000)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 24, 28, 38, 39, 46, 52, 54, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 70, 71, 72, 73, 75, 76, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [26, 43, 50, 22, 65, 63, 17], ⟨127, true, (87537/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [27, 44, 51, 23, 10, 24, 60], ⟨267, true, (55991/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [28, 45, 52, 24, 54, 18, 16], ⟨167, true, (27681/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 5, 16, 56, 75, 14], ⟨57, true, (138827/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [7, 1, 48, 49, 67, 27], ⟨247, true, (161761/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [8, 2, 49, 50, 61, 9], ⟨347, true, (151939/1000000)⟩⟩, ⟨.polynomial 45, [73, 8], ⟨35, true, (702629/1000000)⟩⟩, ⟨.polynomial 46, [74, 9], ⟨58, true, (702629/1000000)⟩⟩]
def state8 : List Endpoint := [⟨58, true, (702629/1000000)⟩, ⟨35, true, (702629/1000000)⟩, ⟨347, true, (151939/1000000)⟩, ⟨247, true, (161761/1000000)⟩, ⟨57, true, (138827/1000000)⟩, ⟨167, true, (27681/200000)⟩, ⟨267, true, (55991/500000)⟩, ⟨127, true, (87537/250000)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [6, 52], ⟨124, true, (88979/125000)⟩⟩, ⟨.polynomial 48, [82, 20, 29], ⟨25, true, (181679/500000)⟩⟩, ⟨.polynomial 49, [83, 77, 8], ⟨27, true, (148991/500000)⟩⟩, ⟨.polynomial 50, [81, 78, 24], ⟨37, true, (84081/250000)⟩⟩, ⟨.polynomial 51, [80, 8, 60], ⟨45, true, (324827/1000000)⟩⟩, ⟨.polynomial 52, [81, 13, 58], ⟨14, true, (69027/200000)⟩⟩, ⟨.polynomial 53, [83, 80, 26], ⟨48, true, (80819/200000)⟩⟩, ⟨.polynomial 54, [83, 22, 58], ⟨49, true, (14309/40000)⟩⟩]
def state9 : List Endpoint := [⟨49, true, (14309/40000)⟩, ⟨48, true, (80819/200000)⟩, ⟨14, true, (69027/200000)⟩, ⟨45, true, (324827/1000000)⟩, ⟨37, true, (84081/250000)⟩, ⟨27, true, (148991/500000)⟩, ⟨25, true, (181679/500000)⟩, ⟨124, true, (88979/125000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 2, [24, 77, 69], ⟨235, true, (37249/100000)⟩⟩, ⟨.polynomial 55, [26, 77, 69], ⟨123, true, (152581/500000)⟩⟩, ⟨.polynomial 56, [13, 37, 61], ⟨249, true, (102299/250000)⟩⟩, ⟨.polynomial 3, [79, 78, 33], ⟨129, true, (2661/8000)⟩⟩, ⟨.polynomial 57, [14, 70, 63], ⟨349, true, (337939/1000000)⟩⟩, ⟨.polynomial 58, [74, 71, 22], ⟨359, true, (149997/500000)⟩⟩, ⟨.polynomial 59, [67, 66, 19], ⟨146, true, (64881/200000)⟩⟩, ⟨.polynomial 60, [67, 66, 28], ⟨469, true, (318123/1000000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (318123/1000000)⟩, ⟨146, true, (64881/200000)⟩, ⟨359, true, (149997/500000)⟩, ⟨349, true, (337939/1000000)⟩, ⟨129, true, (2661/8000)⟩, ⟨249, true, (102299/250000)⟩, ⟨123, true, (152581/500000)⟩, ⟨235, true, (37249/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [11, 90, 93, 16, 59], ⟨56, true, (137067/1000000)⟩⟩, ⟨.polynomial 5, [16, 84, 6, 85, 53], ⟨246, true, (49117/250000)⟩⟩, ⟨.polynomial 6, [101, 47, 19, 90, 59], ⟨38, true, (51277/500000)⟩⟩, ⟨.polynomial 61, [10, 78, 9, 5, 52], ⟨239, true, (243389/1000000)⟩⟩, ⟨.polynomial 9, [19, 72, 2, 73, 31], ⟨247, true, (165831/1000000)⟩⟩, ⟨.polynomial 11, [22, 71, 44, 7, 54], ⟨59, true, (15547/125000)⟩⟩, ⟨.polynomial 14, [21, 72, 10, 79, 59], ⟨149, true, (160013/1000000)⟩⟩, ⟨.polynomial 15, [4, 78, 23, 86, 66], ⟨358, true, (53707/500000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (53707/500000)⟩, ⟨149, true, (160013/1000000)⟩, ⟨59, true, (15547/125000)⟩, ⟨247, true, (165831/1000000)⟩, ⟨239, true, (243389/1000000)⟩, ⟨38, true, (51277/500000)⟩, ⟨246, true, (49117/250000)⟩, ⟨56, true, (137067/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [92, 16, 91, 18, 12, 101, 72], ⟨169, true, (32267/200000)⟩⟩, ⟨.polynomial 20, [19, 94, 78, 23, 101, 95, 65], ⟨17, true, (18069/100000)⟩⟩, ⟨.polynomial 21, [11, 95, 78, 96, 79, 54, 66], ⟨167, true, (141857/1000000)⟩⟩, ⟨.polynomial 22, [104, 15, 11, 109, 19, 95, 66], ⟨69, true, (11383/100000)⟩⟩, ⟨.polynomial 23, [90, 95, 78, 45, 14, 96, 60], ⟨256, true, (17879/125000)⟩⟩, ⟨.polynomial 62, [79, 45, 88, 98, 15, 36, 62], ⟨279, true, (175617/1000000)⟩⟩, ⟨.polynomial 25, [108, 0, 105, 10, 26, 97, 77], ⟨367, true, (30447/200000)⟩⟩, ⟨.polynomial 26, [108, 97, 105, 20, 24, 98, 78], ⟨468, true, (44579/200000)⟩⟩]
def state12 : List Endpoint := [⟨468, true, (44579/200000)⟩, ⟨367, true, (30447/200000)⟩, ⟨279, true, (175617/1000000)⟩, ⟨256, true, (17879/125000)⟩, ⟨69, true, (11383/100000)⟩, ⟨167, true, (141857/1000000)⟩, ⟨17, true, (18069/100000)⟩, ⟨169, true, (32267/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨468, true, (44579/200000)⟩, ⟨367, true, (30447/200000)⟩, ⟨279, true, (175617/1000000)⟩, ⟨256, true, (17879/125000)⟩, ⟨69, true, (11383/100000)⟩, ⟨167, true, (141857/1000000)⟩, ⟨17, true, (18069/100000)⟩, ⟨169, true, (32267/200000)⟩, ⟨358, true, (53707/500000)⟩, ⟨149, true, (160013/1000000)⟩, ⟨59, true, (15547/125000)⟩, ⟨247, true, (165831/1000000)⟩, ⟨56, true, (137067/1000000)⟩, ⟨469, true, (318123/1000000)⟩, ⟨359, true, (149997/500000)⟩, ⟨349, true, (337939/1000000)⟩, ⟨129, true, (2661/8000)⟩, ⟨123, true, (152581/500000)⟩, ⟨235, true, (37249/100000)⟩, ⟨14, true, (69027/200000)⟩, ⟨27, true, (148991/500000)⟩, ⟨25, true, (181679/500000)⟩, ⟨124, true, (88979/125000)⟩, ⟨58, true, (702629/1000000)⟩, ⟨35, true, (702629/1000000)⟩, ⟨347, true, (151939/1000000)⟩, ⟨579, true, (56997/500000)⟩, ⟨567, true, (102779/1000000)⟩, ⟨179, true, (150289/1000000)⟩, ⟨237, true, (18649/100000)⟩, ⟨15, true, (141473/1000000)⟩, ⟨78, true, (66467/200000)⟩, ⟨135, false, (216651/250000)⟩, ⟨349, false, (61323007201/100000000000)⟩, ⟨134, false, (823927/1000000)⟩, ⟨129, false, (265323696631/500000000000)⟩, ⟨125, false, (389863558389/500000000000)⟩, ⟨249, false, (749626358917/1000000000000)⟩, ⟨124, false, (823927/1000000)⟩, ⟨245, false, (592935388527/1000000000000)⟩, ⟨235, false, (1833/2500)⟩, ⟨58, false, (436601/500000)⟩, ⟨48, false, (697129/1000000)⟩, ⟨45, false, (24046408641/40000000000)⟩, ⟨37, false, (311024874159/500000000000)⟩, ⟨35, false, (216651/250000)⟩, ⟨29, false, (230714017819/500000000000)⟩, ⟨24, false, (14922347769/25000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (176073/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (6409602921/20000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (122609/200000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72586753839/125000000000)⟩, ⟨345, true, (33349/250000)⟩, ⟨289, true, (73155938139/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 18, 19, 20, 22, 23, 26, 29, 30, 31, 32, 33, 34, 41, 42, 46, 48, 55, 58, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 104, 106, 107, 108, 109, 110, 111, 113, 114, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 27, [71, 65, 31, 66, 70, 2, 46], ⟨678, true, (80677/500000)⟩⟩, ⟨.polynomial 63, [23, 58, 10, 30, 17, 26, 38], ⟨137, true, (195537/1000000)⟩⟩, ⟨.polynomial 64, [23, 54, 70, 21, 22, 58, 40], ⟨57, true, (143649/1000000)⟩⟩, ⟨.polynomial 28, [25, 29, 12, 71, 19, 58, 40], ⟨157, true, (42341/250000)⟩⟩, ⟨.polynomial 65, [28, 32, 34, 61, 79, 30, 36], ⟨79, true, (86867/500000)⟩⟩, ⟨.polynomial 30, [81, 9, 71], ⟨29, true, (29983/100000)⟩⟩, ⟨.polynomial 31, [80, 77, 7], ⟨37, true, (67647/200000)⟩⟩, ⟨.polynomial 32, [79, 4, 62], ⟨45, true, (329649/1000000)⟩⟩]
def state13 : List Endpoint := [⟨45, true, (329649/1000000)⟩, ⟨37, true, (67647/200000)⟩, ⟨29, true, (29983/100000)⟩, ⟨79, true, (86867/500000)⟩, ⟨157, true, (42341/250000)⟩, ⟨57, true, (143649/1000000)⟩, ⟨137, true, (195537/1000000)⟩, ⟨678, true, (80677/500000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 33, [80, 14, 60], ⟨14, true, (36669/100000)⟩⟩, ⟨.polynomial 34, [82, 79, 9], ⟨48, true, (81779/200000)⟩⟩, ⟨.polynomial 66, [82, 5, 60], ⟨49, true, (179867/500000)⟩⟩, ⟨.polynomial 35, [82, 81, 10], ⟨78, true, (173677/500000)⟩⟩, ⟨.polynomial 67, [23, 14, 62], ⟨249, true, (27153/62500)⟩⟩, ⟨.polynomial 39, [80, 79, 20], ⟨129, true, (69467/200000)⟩⟩, ⟨.polynomial 41, [66, 65, 19], ⟨146, true, (327857/1000000)⟩⟩, ⟨.polynomial 42, [42, 63, 14], ⟨568, true, (357133/1000000)⟩⟩]
def state14 : List Endpoint := [⟨568, true, (357133/1000000)⟩, ⟨146, true, (327857/1000000)⟩, ⟨129, true, (69467/200000)⟩, ⟨249, true, (27153/62500)⟩, ⟨78, true, (173677/500000)⟩, ⟨49, true, (179867/500000)⟩, ⟨48, true, (81779/200000)⟩, ⟨14, true, (36669/100000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 43, [7, 59], ⟨15, true, (75603/500000)⟩⟩, ⟨.polynomial 68, [35, 56], ⟨234, true, (156593/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [64, 84, 22, 94, 42, 36, 32], ⟨356, true, (99757/250000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [65, 85, 23, 95, 12, 48, 76], ⟨367, true, (165489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [65, 1, 32, 94, 10, 82, 74], ⟨468, true, (238453/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [66, 81, 18, 14, 44, 29], ⟨578, true, (93207/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [66, 2, 93, 96, 5, 83, 18], ⟨156, true, (27871/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [67, 3, 94, 97, 33, 37, 49], ⟨569, true, (36141/250000)⟩⟩]
def state15 : List Endpoint := [⟨569, true, (36141/250000)⟩, ⟨156, true, (27871/125000)⟩, ⟨578, true, (93207/1000000)⟩, ⟨468, true, (238453/1000000)⟩, ⟨367, true, (165489/1000000)⟩, ⟨356, true, (99757/250000)⟩, ⟨234, true, (156593/1000000)⟩, ⟨15, true, (75603/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [66, 3, 94, 97, 16, 47], ⟨56, true, (13771/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [67, 4, 95, 98, 70, 89, 33], ⟨356, false, (301631/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [67, 10, 96, 1, 104, 44, 95], ⟨236, true, (61383/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [68, 5, 15, 24, 105, 45, 96], ⟨237, true, (204179/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [67, 83, 96, 39, 22, 17, 38], ⟨79, true, (18881/100000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [68, 84, 97, 40, 95, 42, 5], ⟨679, true, (142731/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [65, 37, 96, 97, 52, 17], ⟨246, true, (100447/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [66, 38, 97, 98, 13, 94, 46], ⟨346, true, (131351/500000)⟩⟩]
def state16 : List Endpoint := [⟨346, true, (131351/500000)⟩, ⟨246, true, (100447/500000)⟩, ⟨679, true, (142731/1000000)⟩, ⟨79, true, (18881/100000)⟩, ⟨237, true, (204179/1000000)⟩, ⟨236, true, (61383/500000)⟩, ⟨356, false, (301631/500000)⟩, ⟨56, true, (13771/100000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨346, true, (131351/500000)⟩, ⟨246, true, (100447/500000)⟩, ⟨679, true, (142731/1000000)⟩, ⟨79, true, (18881/100000)⟩, ⟨237, true, (204179/1000000)⟩, ⟨236, true, (61383/500000)⟩, ⟨356, false, (301631/500000)⟩, ⟨56, true, (13771/100000)⟩, ⟨156, true, (27871/125000)⟩, ⟨468, true, (238453/1000000)⟩, ⟨367, true, (165489/1000000)⟩, ⟨15, true, (75603/500000)⟩, ⟨146, true, (327857/1000000)⟩, ⟨129, true, (69467/200000)⟩, ⟨78, true, (173677/500000)⟩, ⟨14, true, (36669/100000)⟩, ⟨157, true, (42341/250000)⟩, ⟨137, true, (195537/1000000)⟩, ⟨279, true, (175617/1000000)⟩, ⟨256, true, (17879/125000)⟩, ⟨169, true, (32267/200000)⟩, ⟨358, true, (53707/500000)⟩, ⟨149, true, (160013/1000000)⟩, ⟨359, true, (149997/500000)⟩, ⟨123, true, (152581/500000)⟩, ⟨124, true, (88979/125000)⟩, ⟨35, true, (702629/1000000)⟩, ⟨347, true, (151939/1000000)⟩, ⟨579, true, (56997/500000)⟩, ⟨135, false, (216651/250000)⟩, ⟨349, false, (61323007201/100000000000)⟩, ⟨134, false, (823927/1000000)⟩, ⟨129, false, (265323696631/500000000000)⟩, ⟨125, false, (389863558389/500000000000)⟩, ⟨249, false, (749626358917/1000000000000)⟩, ⟨124, false, (823927/1000000)⟩, ⟨245, false, (592935388527/1000000000000)⟩, ⟨235, false, (1833/2500)⟩, ⟨58, false, (436601/500000)⟩, ⟨48, false, (697129/1000000)⟩, ⟨37, false, (311024874159/500000000000)⟩, ⟨35, false, (216651/250000)⟩, ⟨29, false, (230714017819/500000000000)⟩, ⟨24, false, (14922347769/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (176073/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (6409602921/20000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72586753839/125000000000)⟩, ⟨345, true, (33349/250000)⟩, ⟨289, true, (73155938139/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 15, 17, 18, 20, 23, 28, 30, 34, 35, 39, 40, 41, 46, 49, 54, 56, 57, 58, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [32, 20, 60, 61, 35, 22], ⟨146, false, (101417/200000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [33, 21, 61, 62, 63, 17, 29], ⟨567, true, (55031/500000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [33, 49, 19, 29, 25, 50, 46], ⟨579, true, (29091/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [33, 48, 55, 30, 27, 28, 16], ⟨127, true, (75457/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [34, 49, 56, 31, 9, 5, 64], ⟨267, true, (28469/250000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [35, 50, 57, 32, 59, 17, 25], ⟨167, true, (36387/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 4, 16, 61, 32, 13], ⟨57, true, (7471/50000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 53, 54, 32, 8], ⟨247, true, (33479/200000)⟩⟩]
def state17 : List Endpoint := [⟨247, true, (33479/200000)⟩, ⟨57, true, (7471/50000)⟩, ⟨167, true, (36387/250000)⟩, ⟨267, true, (28469/250000)⟩, ⟨127, true, (75457/200000)⟩, ⟨579, true, (29091/250000)⟩, ⟨567, true, (55031/500000)⟩, ⟨146, false, (101417/200000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 2, 54, 55, 65, 8], ⟨347, true, (154679/1000000)⟩⟩, ⟨.polynomial 45, [74, 7], ⟨35, true, (88739/125000)⟩⟩, ⟨.polynomial 46, [75, 8], ⟨58, true, (88739/125000)⟩⟩, ⟨.polynomial 47, [6, 57], ⟨124, true, (356863/500000)⟩⟩, ⟨.polynomial 48, [81, 19, 31], ⟨25, true, (186871/500000)⟩⟩, ⟨.polynomial 50, [81, 78, 23], ⟨37, true, (351489/1000000)⟩⟩, ⟨.polynomial 51, [80, 7, 64], ⟨45, true, (16771/50000)⟩⟩, ⟨.polynomial 53, [82, 79, 24], ⟨48, true, (424453/1000000)⟩⟩]
def state18 : List Endpoint := [⟨48, true, (424453/1000000)⟩, ⟨45, true, (16771/50000)⟩, ⟨37, true, (351489/1000000)⟩, ⟨25, true, (186871/500000)⟩, ⟨124, true, (356863/500000)⟩, ⟨58, true, (88739/125000)⟩, ⟨35, true, (88739/125000)⟩, ⟨347, true, (154679/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 54, [82, 19, 61], ⟨49, true, (37481/100000)⟩⟩, ⟨.polynomial 2, [21, 79, 72], ⟨235, true, (390179/1000000)⟩⟩, ⟨.polynomial 55, [23, 79, 72], ⟨123, true, (154383/500000)⟩⟩, ⟨.polynomial 56, [11, 37, 64], ⟨249, true, (109003/250000)⟩⟩, ⟨.polynomial 69, [39, 81, 28], ⟨125, true, (459/1000)⟩⟩, ⟨.polynomial 57, [12, 73, 66], ⟨349, true, (340679/1000000)⟩⟩, ⟨.polynomial 58, [77, 74, 19], ⟨359, true, (75591/250000)⟩⟩, ⟨.polynomial 59, [70, 69, 17], ⟨146, true, (82887/250000)⟩⟩]
def state19 : List Endpoint := [⟨146, true, (82887/250000)⟩, ⟨359, true, (75591/250000)⟩, ⟨349, true, (340679/1000000)⟩, ⟨125, true, (459/1000)⟩, ⟨249, true, (109003/250000)⟩, ⟨123, true, (154383/500000)⟩, ⟨235, true, (390179/1000000)⟩, ⟨49, true, (37481/100000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 60, [70, 69, 26], ⟨469, true, (328731/1000000)⟩⟩, ⟨.polynomial 4, [10, 89, 92, 14, 64], ⟨56, true, (139451/1000000)⟩⟩, ⟨.polynomial 5, [14, 86, 6, 87, 58], ⟨246, true, (403/2000)⟩⟩, ⟨.polynomial 6, [98, 48, 17, 90, 64], ⟨38, true, (10367/100000)⟩⟩, ⟨.polynomial 9, [16, 74, 1, 75, 27], ⟨247, true, (167853/1000000)⟩⟩, ⟨.polynomial 11, [19, 73, 40, 6, 58], ⟨59, true, (128941/1000000)⟩⟩, ⟨.polynomial 70, [20, 28, 4, 85, 36], ⟨57, true, (151017/1000000)⟩⟩, ⟨.polynomial 71, [0, 52, 20, 86, 72], ⟨578, true, (47451/500000)⟩⟩]
def state20 : List Endpoint := [⟨578, true, (47451/500000)⟩, ⟨57, true, (151017/1000000)⟩, ⟨59, true, (128941/1000000)⟩, ⟨247, true, (167853/1000000)⟩, ⟨38, true, (10367/100000)⟩, ⟨246, true, (403/2000)⟩, ⟨56, true, (139451/1000000)⟩, ⟨469, true, (328731/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨578, true, (47451/500000)⟩, ⟨57, true, (151017/1000000)⟩, ⟨59, true, (128941/1000000)⟩, ⟨247, true, (167853/1000000)⟩, ⟨38, true, (10367/100000)⟩, ⟨56, true, (139451/1000000)⟩, ⟨469, true, (328731/1000000)⟩, ⟨146, true, (82887/250000)⟩, ⟨359, true, (75591/250000)⟩, ⟨349, true, (340679/1000000)⟩, ⟨125, true, (459/1000)⟩, ⟨123, true, (154383/500000)⟩, ⟨235, true, (390179/1000000)⟩, ⟨49, true, (37481/100000)⟩, ⟨48, true, (424453/1000000)⟩, ⟨37, true, (351489/1000000)⟩, ⟨25, true, (186871/500000)⟩, ⟨124, true, (356863/500000)⟩, ⟨58, true, (88739/125000)⟩, ⟨35, true, (88739/125000)⟩, ⟨347, true, (154679/1000000)⟩, ⟨127, true, (75457/200000)⟩, ⟨579, true, (29091/250000)⟩, ⟨567, true, (55031/500000)⟩, ⟨237, true, (204179/1000000)⟩, ⟨129, true, (69467/200000)⟩, ⟨78, true, (173677/500000)⟩, ⟨14, true, (36669/100000)⟩, ⟨256, true, (17879/125000)⟩, ⟨135, false, (216651/250000)⟩, ⟨349, false, (61323007201/100000000000)⟩, ⟨134, false, (823927/1000000)⟩, ⟨129, false, (265323696631/500000000000)⟩, ⟨125, false, (389863558389/500000000000)⟩, ⟨249, false, (749626358917/1000000000000)⟩, ⟨124, false, (823927/1000000)⟩, ⟨245, false, (592935388527/1000000000000)⟩, ⟨235, false, (1833/2500)⟩, ⟨58, false, (436601/500000)⟩, ⟨48, false, (697129/1000000)⟩, ⟨37, false, (311024874159/500000000000)⟩, ⟨35, false, (216651/250000)⟩, ⟨29, false, (230714017819/500000000000)⟩, ⟨24, false, (14922347769/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (176073/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (6409602921/20000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72586753839/125000000000)⟩, ⟨345, true, (33349/250000)⟩, ⟨289, true, (73155938139/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 28, 29, 30, 36, 45, 46, 47, 51, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 14, [17, 44, 25, 51, 33], ⟨149, true, (4089/25000)⟩⟩, ⟨.polynomial 15, [5, 50, 19, 57, 40], ⟨358, true, (21707/200000)⟩⟩, ⟨.polynomial 18, [63, 15, 62, 29, 27, 69, 45], ⟨169, true, (169647/1000000)⟩⟩, ⟨.polynomial 20, [30, 65, 50, 19, 69, 13, 39], ⟨17, true, (188127/1000000)⟩⟩, ⟨.polynomial 21, [11, 66, 50, 14, 51, 32, 40], ⟨167, true, (146429/1000000)⟩⟩, ⟨.polynomial 22, [72, 30, 11, 75, 18, 66, 40], ⟨69, true, (14827/125000)⟩⟩, ⟨.polynomial 62, [50, 30, 59, 68, 14, 27, 35], ⟨279, true, (187941/1000000)⟩⟩, ⟨.polynomial 27, [72, 66, 33, 67, 71, 0, 49], ⟨678, true, (33373/200000)⟩⟩]
def state21 : List Endpoint := [⟨678, true, (33373/200000)⟩, ⟨279, true, (187941/1000000)⟩, ⟨69, true, (14827/125000)⟩, ⟨167, true, (146429/1000000)⟩, ⟨17, true, (188127/1000000)⟩, ⟨169, true, (169647/1000000)⟩, ⟨358, true, (21707/200000)⟩, ⟨149, true, (4089/25000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 63, [25, 60, 7, 32, 33, 28, 42], ⟨137, true, (40953/200000)⟩⟩, ⟨.polynomial 28, [26, 31, 8, 71, 34, 59, 43], ⟨157, true, (174173/1000000)⟩⟩, ⟨.polynomial 30, [79, 4, 70], ⟨29, true, (38077/125000)⟩⟩, ⟨.polynomial 32, [77, 12, 61], ⟨45, true, (337017/1000000)⟩⟩, ⟨.polynomial 33, [78, 8, 59], ⟨14, true, (374127/1000000)⟩⟩, ⟨.polynomial 35, [78, 77, 5], ⟨78, true, (70573/200000)⟩⟩, ⟨.polynomial 67, [17, 7, 59], ⟨249, true, (224397/500000)⟩⟩, ⟨.polynomial 39, [76, 75, 12], ⟨129, true, (355647/1000000)⟩⟩]
def state22 : List Endpoint := [⟨129, true, (355647/1000000)⟩, ⟨249, true, (224397/500000)⟩, ⟨78, true, (70573/200000)⟩, ⟨14, true, (374127/1000000)⟩, ⟨45, true, (337017/1000000)⟩, ⟨29, true, (38077/125000)⟩, ⟨157, true, (174173/1000000)⟩, ⟨137, true, (40953/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 41, [63, 62, 11], ⟨146, true, (332429/1000000)⟩⟩, ⟨.polynomial 42, [40, 17, 9], ⟨568, true, (371829/1000000)⟩⟩, ⟨.polynomial 68, [30, 54], ⟨234, true, (164029/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [61, 79, 13, 88, 38, 31, 27], ⟨356, true, (203539/500000)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,7, false⟩, [62, 80, 14, 89, 35, 44, 72], ⟨367, true, (173677/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 1, 26, 89, 35, 77, 70], ⟨468, true, (31087/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [63, 77, 23, 37, 40, 20], ⟨578, true, (47549/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,9, false⟩, [63, 2, 88, 91, 25, 31, 45], ⟨569, true, (147683/1000000)⟩⟩]
def state23 : List Endpoint := [⟨569, true, (147683/1000000)⟩, ⟨578, true, (47549/500000)⟩, ⟨468, true, (31087/125000)⟩, ⟨367, true, (173677/1000000)⟩, ⟨356, true, (203539/500000)⟩, ⟨234, true, (164029/1000000)⟩, ⟨568, true, (371829/1000000)⟩, ⟨146, true, (332429/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [63, 2, 88, 91, 12, 42], ⟨56, true, (8729/62500)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [64, 3, 89, 92, 66, 83, 23], ⟨356, false, (75389/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 8, 90, 1, 97, 38, 89], ⟨236, true, (2493/20000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [65, 4, 13, 28, 98, 39, 90], ⟨237, true, (213091/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 0,9, true⟩, [64, 78, 90, 31, 17, 41, 30], ⟨79, true, (97529/500000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 6,9, true⟩, [65, 79, 91, 32, 89, 35, 5], ⟨679, true, (145453/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [62, 27, 90, 91, 47, 15], ⟨246, true, (10187/50000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [63, 28, 91, 92, 12, 88, 40], ⟨346, true, (268011/1000000)⟩⟩]
def state24 : List Endpoint := [⟨346, true, (268011/1000000)⟩, ⟨246, true, (10187/50000)⟩, ⟨679, true, (145453/1000000)⟩, ⟨79, true, (97529/500000)⟩, ⟨237, true, (213091/1000000)⟩, ⟨236, true, (2493/20000)⟩, ⟨356, false, (75389/125000)⟩, ⟨56, true, (8729/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨346, true, (268011/1000000)⟩, ⟨246, true, (10187/50000)⟩, ⟨679, true, (145453/1000000)⟩, ⟨79, true, (97529/500000)⟩, ⟨237, true, (213091/1000000)⟩, ⟨236, true, (2493/20000)⟩, ⟨356, false, (75389/125000)⟩, ⟨56, true, (8729/62500)⟩, ⟨468, true, (31087/125000)⟩, ⟨367, true, (173677/1000000)⟩, ⟨146, true, (332429/1000000)⟩, ⟨129, true, (355647/1000000)⟩, ⟨78, true, (70573/200000)⟩, ⟨14, true, (374127/1000000)⟩, ⟨157, true, (174173/1000000)⟩, ⟨137, true, (40953/200000)⟩, ⟨279, true, (187941/1000000)⟩, ⟨169, true, (169647/1000000)⟩, ⟨358, true, (21707/200000)⟩, ⟨149, true, (4089/25000)⟩, ⟨359, true, (75591/250000)⟩, ⟨123, true, (154383/500000)⟩, ⟨124, true, (356863/500000)⟩, ⟨35, true, (88739/125000)⟩, ⟨347, true, (154679/1000000)⟩, ⟨579, true, (29091/250000)⟩, ⟨135, false, (216651/250000)⟩, ⟨349, false, (61323007201/100000000000)⟩, ⟨134, false, (823927/1000000)⟩, ⟨129, false, (265323696631/500000000000)⟩, ⟨125, false, (389863558389/500000000000)⟩, ⟨249, false, (749626358917/1000000000000)⟩, ⟨124, false, (823927/1000000)⟩, ⟨245, false, (592935388527/1000000000000)⟩, ⟨235, false, (1833/2500)⟩, ⟨58, false, (436601/500000)⟩, ⟨48, false, (697129/1000000)⟩, ⟨35, false, (216651/250000)⟩, ⟨29, false, (230714017819/500000000000)⟩, ⟨24, false, (14922347769/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (176073/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (6409602921/20000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72586753839/125000000000)⟩, ⟨289, true, (73155938139/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 15, 16, 18, 19, 22, 23, 25, 29, 30, 31, 40, 43, 49, 51, 52, 54, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [29, 17, 55, 56, 32, 19], ⟨146, false, (506463/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 5,7, true⟩, [30, 18, 56, 57, 58, 15, 26], ⟨567, true, (2783/25000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [30, 45, 17, 26, 22, 46, 42], ⟨579, true, (116631/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,1, true⟩, [30, 44, 51, 27, 24, 25, 14], ⟨127, true, (76401/200000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [31, 45, 52, 28, 9, 5, 59], ⟨267, true, (57297/500000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [32, 46, 53, 29, 55, 15, 22], ⟨167, true, (37161/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 4, 15, 57, 29, 13], ⟨57, true, (19071/125000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [6, 1, 49, 50, 29, 8], ⟨247, true, (168471/1000000)⟩⟩]
def state25 : List Endpoint := [⟨247, true, (168471/1000000)⟩, ⟨57, true, (19071/125000)⟩, ⟨167, true, (37161/250000)⟩, ⟨267, true, (57297/500000)⟩, ⟨127, true, (76401/200000)⟩, ⟨579, true, (116631/1000000)⟩, ⟨567, true, (2783/25000)⟩, ⟨146, false, (506463/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [7, 2, 50, 51, 61, 8], ⟨347, true, (38961/250000)⟩⟩, ⟨.polynomial 45, [69, 7], ⟨35, true, (71117/100000)⟩⟩, ⟨.polynomial 46, [70, 8], ⟨58, true, (71117/100000)⟩⟩, ⟨.polynomial 47, [6, 53], ⟨124, true, (178611/250000)⟩⟩, ⟨.polynomial 50, [75, 72, 21], ⟨37, true, (359677/1000000)⟩⟩, ⟨.polynomial 51, [74, 6, 59], ⟨45, true, (42321/125000)⟩⟩, ⟨.polynomial 53, [76, 73, 22], ⟨48, true, (54337/125000)⟩⟩, ⟨.polynomial 54, [76, 18, 56], ⟨49, true, (190529/500000)⟩⟩]
def state26 : List Endpoint := [⟨49, true, (190529/500000)⟩, ⟨48, true, (54337/125000)⟩, ⟨45, true, (42321/125000)⟩, ⟨37, true, (359677/1000000)⟩, ⟨124, true, (178611/250000)⟩, ⟨58, true, (71117/100000)⟩, ⟨35, true, (71117/100000)⟩, ⟨347, true, (38961/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 2, [20, 73, 67], ⟨235, true, (399091/1000000)⟩⟩, ⟨.polynomial 56, [9, 33, 58], ⟨249, true, (112353/250000)⟩⟩, ⟨.polynomial 57, [9, 66, 59], ⟨349, true, (85461/250000)⟩⟩, ⟨.polynomial 58, [70, 67, 16], ⟨359, true, (302631/1000000)⟩⟩, ⟨.polynomial 59, [63, 62, 14], ⟨146, true, (83661/250000)⟩⟩, ⟨.polynomial 60, [63, 62, 23], ⟨469, true, (331453/1000000)⟩⟩, ⟨.polynomial 4, [8, 81, 84, 11, 58], ⟨56, true, (140039/1000000)⟩⟩, ⟨.polynomial 5, [11, 78, 5, 79, 52], ⟨246, true, (101987/500000)⟩⟩]
def state27 : List Endpoint := [⟨246, true, (101987/500000)⟩, ⟨56, true, (140039/1000000)⟩, ⟨469, true, (331453/1000000)⟩, ⟨146, true, (83661/250000)⟩, ⟨359, true, (302631/1000000)⟩, ⟨349, true, (85461/250000)⟩, ⟨249, true, (112353/250000)⟩, ⟨235, true, (399091/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 6, [90, 42, 14, 82, 58], ⟨38, true, (25993/250000)⟩⟩, ⟨.polynomial 9, [13, 67, 1, 68, 24], ⟨247, true, (33729/200000)⟩⟩, ⟨.polynomial 70, [16, 24, 3, 77, 32], ⟨57, true, (76429/500000)⟩⟩, ⟨.polynomial 71, [0, 45, 16, 78, 64], ⟨578, true, (95463/1000000)⟩⟩, ⟨.polynomial 14, [16, 68, 39, 75, 58], ⟨149, true, (165523/1000000)⟩⟩, ⟨.polynomial 15, [4, 74, 18, 81, 65], ⟨358, true, (108743/1000000)⟩⟩, ⟨.polynomial 18, [86, 14, 85, 43, 41, 92, 69], ⟨169, true, (86537/500000)⟩⟩, ⟨.polynomial 22, [93, 42, 9, 96, 15, 87, 63], ⟨69, true, (120567/1000000)⟩⟩]
def state28 : List Endpoint := [⟨69, true, (120567/1000000)⟩, ⟨169, true, (86537/500000)⟩, ⟨358, true, (108743/1000000)⟩, ⟨149, true, (165523/1000000)⟩, ⟨578, true, (95463/1000000)⟩, ⟨57, true, (76429/500000)⟩, ⟨247, true, (33729/200000)⟩, ⟨38, true, (25993/250000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨69, true, (120567/1000000)⟩, ⟨169, true, (86537/500000)⟩, ⟨358, true, (108743/1000000)⟩, ⟨149, true, (165523/1000000)⟩, ⟨578, true, (95463/1000000)⟩, ⟨57, true, (76429/500000)⟩, ⟨247, true, (33729/200000)⟩, ⟨56, true, (140039/1000000)⟩, ⟨146, true, (83661/250000)⟩, ⟨359, true, (302631/1000000)⟩, ⟨349, true, (85461/250000)⟩, ⟨235, true, (399091/1000000)⟩, ⟨48, true, (54337/125000)⟩, ⟨37, true, (359677/1000000)⟩, ⟨124, true, (178611/250000)⟩, ⟨58, true, (71117/100000)⟩, ⟨35, true, (71117/100000)⟩, ⟨347, true, (38961/250000)⟩, ⟨127, true, (76401/200000)⟩, ⟨567, true, (2783/25000)⟩, ⟨237, true, (213091/1000000)⟩, ⟨129, true, (355647/1000000)⟩, ⟨78, true, (70573/200000)⟩, ⟨135, false, (216651/250000)⟩, ⟨349, false, (61323007201/100000000000)⟩, ⟨134, false, (823927/1000000)⟩, ⟨129, false, (265323696631/500000000000)⟩, ⟨125, false, (389863558389/500000000000)⟩, ⟨249, false, (749626358917/1000000000000)⟩, ⟨124, false, (823927/1000000)⟩, ⟨245, false, (592935388527/1000000000000)⟩, ⟨58, false, (436601/500000)⟩, ⟨48, false, (697129/1000000)⟩, ⟨35, false, (216651/250000)⟩, ⟨29, false, (230714017819/500000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (176073/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨139, true, (6409602921/20000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (72586753839/125000000000)⟩, ⟨289, true, (73155938139/250000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 2, 3, 4, 5, 6, 9, 11, 12, 13, 15, 17, 19, 20, 21, 22, 23, 28, 30, 36, 43, 44, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 62, [35, 20, 44, 52, 9, 18, 23], ⟨279, true, (95331/500000)⟩⟩, ⟨.polynomial 27, [56, 50, 23, 51, 55, 0, 35], ⟨678, true, (42131/250000)⟩⟩, ⟨.polynomial 63, [16, 45, 5, 22, 23, 19, 30], ⟨137, true, (26203/125000)⟩⟩, ⟨.polynomial 32, [59, 8, 44], ⟨45, true, (169429/500000)⟩⟩, ⟨.polynomial 35, [59, 58, 2], ⟨78, true, (88631/250000)⟩⟩, ⟨.polynomial 67, [11, 4, 41], ⟨249, true, (452307/1000000)⟩⟩, ⟨.polynomial 39, [57, 56, 7], ⟨129, true, (179537/500000)⟩⟩, ⟨.polynomial 42, [26, 11, 5], ⟨568, true, (375307/1000000)⟩⟩]
def state29 : List Endpoint := [⟨568, true, (375307/1000000)⟩, ⟨129, true, (179537/500000)⟩, ⟨249, true, (452307/1000000)⟩, ⟨78, true, (88631/250000)⟩, ⟨45, true, (169429/500000)⟩, ⟨137, true, (26203/125000)⟩, ⟨678, true, (42131/250000)⟩, ⟨279, true, (95331/500000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 68, [19, 38], ⟨234, true, (5243/31250)⟩⟩, ⟨.barycentric ⟨(0,2,9), 6, 3,5, false⟩, [43, 59, 9, 68, 25, 20, 18], ⟨356, true, (16407/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [43, 0, 17, 68, 22, 57, 50], ⟨468, true, (254729/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [44, 57, 16, 24, 26, 13], ⟨578, true, (191/2000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [44, 1, 66, 69, 8, 27], ⟨56, true, (70039/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [44, 5, 67, 0, 73, 24, 66], ⟨236, true, (157/1250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [45, 2, 9, 19, 74, 25, 67], ⟨237, true, (108637/500000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 2,4, false⟩, [41, 16, 65, 66, 29, 9], ⟨246, true, (102241/500000)⟩⟩]
def state30 : List Endpoint := [⟨246, true, (102241/500000)⟩, ⟨237, true, (108637/500000)⟩, ⟨236, true, (157/1250)⟩, ⟨56, true, (70039/500000)⟩, ⟨578, true, (191/2000)⟩, ⟨468, true, (254729/1000000)⟩, ⟨356, true, (16407/40000)⟩, ⟨234, true, (5243/31250)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨246, true, (102241/500000)⟩, ⟨237, true, (108637/500000)⟩, ⟨236, true, (157/1250)⟩, ⟨234, true, (5243/31250)⟩, ⟨129, true, (179537/500000)⟩, ⟨137, true, (26203/125000)⟩, ⟨169, true, (86537/500000)⟩, ⟨149, true, (165523/1000000)⟩, ⟨146, true, (83661/250000)⟩, ⟨359, true, (302631/1000000)⟩, ⟨349, true, (85461/250000)⟩, ⟨347, true, (38961/250000)⟩, ⟨349, false, (61323007201/100000000000)⟩, ⟨134, false, (823927/1000000)⟩, ⟨129, false, (265323696631/500000000000)⟩, ⟨125, false, (389863558389/500000000000)⟩, ⟨249, false, (749626358917/1000000000000)⟩, ⟨124, false, (823927/1000000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨145, true, (176073/1000000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨134, true, (72586753839/125000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 7, 9, 13, 17, 19, 24, 25, 26, 33, 40, 41, 42, 43, 44, 45, 51, 52, 53, 54, 55, 58, 59, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,9,1), 6, 3,4, false⟩, [14, 6, 28, 29, 3, 27, 10], ⟨346, true, (270649/1000000)⟩⟩, ⟨.barycentric ⟨(2,9,1), 6, 4,1, true⟩, [15, 7, 29, 30, 18, 8], ⟨146, false, (506119/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [15, 23, 7, 13, 11, 24, 20], ⟨579, true, (116661/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 2,6, true⟩, [15, 22, 27, 14, 5, 3, 31], ⟨267, true, (2297/20000)⟩⟩, ⟨.barycentric ⟨(3,4,9), 7, 1,6, false⟩, [16, 23, 28, 15, 29, 12, 10], ⟨167, true, (37499/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,4, false⟩, [3, 0, 25, 26, 32, 4], ⟨347, true, (31287/200000)⟩⟩, ⟨.polynomial 47, [2, 26], ⟨124, true, (7147/10000)⟩⟩, ⟨.polynomial 58, [33, 31, 4], ⟨359, true, (302661/1000000)⟩⟩]
def state31 : List Endpoint := [⟨359, true, (302661/1000000)⟩, ⟨124, true, (7147/10000)⟩, ⟨347, true, (31287/200000)⟩, ⟨167, true, (37499/250000)⟩, ⟨267, true, (2297/20000)⟩, ⟨579, true, (116661/1000000)⟩, ⟨146, false, (506119/1000000)⟩, ⟨346, true, (270649/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 14, [1, 26, 12, 31, 23], ⟨149, true, (166327/1000000)⟩⟩, ⟨.polynomial 63, [2, 33, 0, 10, 13, 3, 25], ⟨137, true, (6619/31250)⟩⟩, ⟨.barycentric ⟨(3,4,1), 7, 5,9, false⟩, [23, 31, 0, 4, 2, 32, 28], ⟨579, true, (23333/200000)⟩⟩, ⟨.polynomial 58, [37, 35, 0], ⟨359, true, (60533/200000)⟩⟩]
def state32 : List Endpoint := [⟨359, true, (60533/200000)⟩, ⟨579, true, (23333/200000)⟩, ⟨137, true, (6619/31250)⟩, ⟨149, true, (166327/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def factor0 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor2 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor3 : Polynomial := [(1,[6]), (-1,[1])]
def factor4 : Polynomial := [(1,[7]), (-1,[0])]
def factor5 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor8 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor9 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[1, 7]), (1,[5, 6]), (-1,[1, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 13]), (1,[1, 13]), (1,[7, 12]), (-1,[1, 7]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2]), ((-60533/200000),[])]
def factor13 : Polynomial := [(1,[8, 13]), (-1,[2, 13]), (-1,[9, 12]), (1,[2, 9]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-23333/200000),[])]
def factor18 : Polynomial := [(1,[0]), ((-63399/500000),[])]
def factor19 : Polynomial := [(-1,[8]), ((773727/1000000),[])]
def factor20 : Polynomial := [(1,[1]), ((-33351/250000),[])]
def factor21 : Polynomial := [(1,[11]), ((-63399/500000),[])]
def factor22 : Polynomial := [(-1,[2]), ((216651/250000),[])]
def factor23 : Polynomial := [(1,[9]), ((-7414/15625),[])]
def factor24 : Polynomial := [(-1,[13]), (1,[])]
def factor25 : Polynomial := [(-1,[3]), ((823927/1000000),[])]
def factor26 : Polynomial := [(1,[6]), ((-16861/100000),[])]
def factor27 : Polynomial := [(-1,[4]), ((216651/250000),[])]
def factor28 : Polynomial := [(-1,[5]), ((823927/1000000),[])]
def factor29 : Polynomial := [(-1,[9]), ((731391/1000000),[])]
def factor30 : Polynomial := [(1,[4]), ((-122609/200000),[])]
def factor31 : Polynomial := [(1,[12]), ((-67683/200000),[])]
def factor32 : Polynomial := [(1,[7]), ((-109899/500000),[])]
def factor33 : Polynomial := [(-1,[12]), ((70537/125000),[])]
def factor34 : Polynomial := [(-1,[7]), ((119841/250000),[])]
def factor35 : Polynomial := [(-1,[0]), ((461723/1000000),[])]
def factor36 : Polynomial := [(-1,[1]), ((37319/100000),[])]
def factor37 : Polynomial := [(1,[13]), ((-222967/250000),[])]
def factor38 : Polynomial := [(1,[8]), ((-491579/1000000),[])]
def factor39 : Polynomial := [(-1,[10]), (1,[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39], [(23,[18, 19]), (5,[20, 21]), (1,[22, 23]), (5,[22, 21]), (19,[22, 24]), (57,[25, 26]), (12,[25, 19]), (24,[27, 28]), (32,[27, 29]), (27,[30, 24]), (55,[28, 19]), (24,[28, 31]), (20,[26, 21]), (94,[32, 33]), (6,[34, 31]), (16,[0]), (45,[1, 35]), (39,[2, 36]), (9,[3]), (61,[3, 28]), (8,[3, 29]), (100,[3, 37]), (8,[4, 38]), (20,[4, 39]), (11,[5]), (65,[6]), (20,[7]), (5,[8]), (31,[9]), (61,[10]), (100,[11]), (18,[12]), (1,[13]), (55,[14]), (57,[15]), (8,[16]), (1,[17])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state32, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t7
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨238, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,8) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,8)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨126, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,1,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨359, true, (60533/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,9) true hs (by decide) (by decide +kernel)
    change (((60533/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,9)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨379, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,7,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,7,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (23333/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((23333/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 0).1
    have h' : (63399/500000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (773727/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).1
    have h' : (33351/250000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (63399/500000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (216651/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (7414/15625) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (823927/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (16861/100000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (216651/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (823927/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (731391/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (122609/200000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (67683/200000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (109899/500000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (70537/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (119841/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).2
    have h' : coords a h b c e f X 0 ≤ (461723/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 1).2
    have h' : coords a h b c e f X 1 ≤ (37319/100000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (222967/250000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (491579/1000000) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  exact weighted_false p hbox hs hstate32


end Stage2

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAEP : OrientHolds false (Bracket.eval W (0,4,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds false (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8))) : False := by
  have hbox := BoundsRppmmmmpp.bounds_hold p hc  hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR
  exact Stage2.excluded p hc hbox hEHQ hACP hAEP hAPR hBHP hBPS hCFQ hCQS hHQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rppmmmmppm
