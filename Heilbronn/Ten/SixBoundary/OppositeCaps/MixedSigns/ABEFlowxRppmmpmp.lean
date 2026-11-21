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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowxBoundsRppmmp

/-! The scalar contradiction of the AB/EF route Rppmmpmp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmpmp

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) true hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-60245230037/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-46062258707/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((66133488771/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-1291837779/25000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-124162454459/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1992598999/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((9749217727/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-54546965519/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-6766553687/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (3,5,6) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((4663154517/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-30236427669/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-21397427247/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-74734048209/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((102316527/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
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
  have hf19 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb20 := (Bracket.fact (0,4,6) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (2,5,6) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  exact ht21

def seeds : List Endpoint := [⟨568, false, (136563555747/250000000000)⟩, ⟨469, false, (307287352083/500000000000)⟩, ⟨148, false, (349357284819/500000000000)⟩, ⟨458, false, (169370546527/500000000000)⟩, ⟨456, false, (432935935791/1000000000000)⟩, ⟨145, false, (221466603189/500000000000)⟩, ⟨138, false, (645330360783/1000000000000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨134, false, (434539724387/500000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨268, false, (63286544797/200000000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨38, false, (262697969331/500000000000)⟩, ⟨37, false, (67421119727/100000000000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨26, false, (28970314601/125000000000)⟩, ⟨25, false, (342914171359/500000000000)⟩, ⟨24, false, (34057956589/50000000000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (292358907939/1000000000000)⟩, ⟨156, true, (105387716569/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨359, true, (240747/1000000)⟩, ⟨358, true, (279/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (177237533991/1000000000000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨258, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨28, true, (71071582719/500000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (4610126773/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,8) true (136563555747/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 5 6 8 true
              [(1,[6, 11]), (-1,[6]), (-1,[4, 11]), (-1,[7, 10]), (1,[4, 7]), (1,[10])] ((136563555747/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (307287352083/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((307287352083/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (349357284819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((349357284819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,8) true (169370546527/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((169370546527/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (432935935791/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((432935935791/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (221466603189/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((221466603189/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (645330360783/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((645330360783/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,8) false (39735562281/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((39735562281/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,1) true (434539724387/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 1 true
              [(1,[5]), (-1,[2, 5]), (1,[2, 3])] ((434539724387/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (109649962933/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((109649962933/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,6,8) false (63286544797/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 6 8 false
              [(-1,[6, 11]), (1,[1, 11]), (1,[7, 10]), (-1,[1, 7])] ((63286544797/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (734843/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((734843/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (317796590971/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((317796590971/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (420956377207/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((420956377207/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (6807142061/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((6807142061/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (110422268459/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((110422268459/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (29440431669/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((29440431669/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (269643/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((269643/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (352113/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((352113/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (415381/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((415381/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (152623731963/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((152623731963/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (780049098997/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((780049098997/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (352113/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((352113/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (621470046881/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((621470046881/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,8) true (262697969331/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 8 true
              [(1,[2, 11]), (-1,[0, 2]), (1,[0, 10])] ((262697969331/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (67421119727/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((67421119727/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (152623731963/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((152623731963/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (433451/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((433451/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (28970314601/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((28970314601/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (342914171359/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((342914171359/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (34057956589/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((34057956589/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (65004725511/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((65004725511/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (292358907939/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-292358907939/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (105387716569/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-105387716569/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,9) true (240747/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 9 false
              [(-1,[4, 13]), (1,[2, 13]), (1,[12]), (-1,[2])] ((-240747/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (35036995811/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-35036995811/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (177237533991/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-177237533991/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (278533396811/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-278533396811/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,8) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (152197005109/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-152197005109/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (425827790941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-425827790941/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (75543638103/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-75543638103/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (71071582719/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-71071582719/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,4) true (4610126773/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-4610126773/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (3,5,8) 7
def clause : Clause := [[(1,[358]), (-1,[357]), (-1,[578]), (-1,[378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,7,8⟩
def clause : Clause := [[(-1,[235, 578]), (1,[257, 358]), (-1,[258, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (-1,[357, 158]), (1,[358, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,2,5,8⟩
def clause : Clause := [[(-1,[27, 578]), (1,[57, 278]), (-1,[78, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [[(-1,[347, 578]), (-1,[357, 478]), (1,[378, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨8,2,3,4,7⟩
def clause : Clause := [[(-1,[238, 478]), (1,[248, 378]), (-1,[278, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 3 5 7 8
def clause : Clause := [[(-1,[357, 48]), (-1,[578, 34]), (1,[378, 45]), (-1,[358, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 6 3 5 7 8
def clause : Clause := [[(-1,[357, 68]), (-1,[578, 36]), (1,[378, 56]), (-1,[358, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 3 0 5 7 8
def clause : Clause := [[(-1,[57, 238]), (-1,[578, 23]), (-1,[78, 235]), (1,[58, 237])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 6 0 3 5 8
def clause : Clause := [[(1,[35, 268]), (-1,[358, 26]), (-1,[58, 236]), (-1,[38, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(-1,[46, 358]), (1,[468, 35]), (-1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 5 2 4 7 8
def clause : Clause := [[(-1,[247, 358]), (-1,[478, 235]), (1,[278, 345]), (-1,[248, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 5 4 6 7 8
def clause : Clause := [[(-1,[467, 358]), (1,[678, 345]), (-1,[478, 356]), (-1,[468, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 3 5 4 6 7 9
def clause : Clause := [[(-1,[467, 359]), (1,[679, 345]), (-1,[479, 356]), (-1,[469, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 4 7 3 1 6 8
def clause : Clause := [[(-1,[136, 478]), (1,[168, 347]), (-1,[368, 147]), (-1,[138, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,2,6,8)
def clause : Clause := [[(1,[26]), (-1,[68]), (-1,[28]), (1,[268])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,5,7,8)
def clause : Clause := [[(-1,[57]), (-1,[78]), (1,[58]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,5,7,8)
def clause : Clause := [[(-1,[257]), (-1,[278]), (1,[258]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (3,5,7,8)
def clause : Clause := [[(-1,[357]), (-1,[378]), (1,[358]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C57

namespace C58
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C58

namespace C59
def rel : Relation := Relation.supportPent (4,5,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C59

namespace C60
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.supportPent (8,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C61

namespace C62
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C62

namespace C63
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C63

namespace C64
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C64

namespace C65
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C65

namespace C66
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.fan (2,5,8) 7
def clause : Clause := [[(1,[258]), (-1,[257]), (-1,[578]), (-1,[278])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.plucker ⟨0,2,6,7,8⟩
def clause : Clause := [[(1,[26, 78]), (-1,[27, 68]), (-1,[28, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.plucker ⟨2,4,1,6,7⟩
def clause : Clause := [[(-1,[124, 267]), (1,[246, 127]), (-1,[247, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨1,3,4,6,8⟩
def clause : Clause := [[(1,[134, 168]), (-1,[136, 148]), (-1,[138, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,0,4,5,8⟩
def clause : Clause := [[(-1,[46, 568]), (1,[56, 468]), (-1,[68, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨6,0,1,7,8⟩
def clause : Clause := [[(1,[16, 678]), (-1,[67, 168]), (-1,[68, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(1,[247, 679]), (-1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨7,4,5,6,8⟩
def clause : Clause := [[(1,[457, 678]), (-1,[467, 578]), (-1,[478, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 0 4 2 5 7 8
def clause : Clause := [[(-1,[257, 48]), (-1,[578, 24]), (1,[278, 45]), (-1,[258, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 0 6 2 3 5 8
def clause : Clause := [[(-1,[235, 68]), (-1,[358, 26]), (1,[258, 36]), (-1,[238, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 0 8 2 4 6 7
def clause : Clause := [[(1,[246, 78]), (-1,[467, 28]), (-1,[267, 48]), (-1,[247, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.six 0 8 3 5 1 7
def clause : Clause := [[(-1,[135, 78]), (-1,[157, 38]), (1,[137, 58]), (-1,[357, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.six 0 8 3 1 6 7
def clause : Clause := [[(-1,[136, 78]), (-1,[167, 38]), (1,[367, 18]), (-1,[137, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.six 3 5 0 4 7 8
def clause : Clause := [[(-1,[47, 358]), (-1,[478, 35]), (1,[78, 345]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 4 7 2 5 6 9
def clause : Clause := [[(-1,[256, 479]), (1,[569, 247]), (-1,[269, 457]), (-1,[259, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 4 7 3 5 6 8
def clause : Clause := [[(-1,[356, 478]), (1,[568, 347]), (-1,[368, 457]), (-1,[358, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.six 5 6 0 2 3 8
def clause : Clause := [[(-1,[23, 568]), (-1,[238, 56]), (-1,[38, 256]), (1,[28, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.six 5 7 0 2 3 8
def clause : Clause := [[(-1,[23, 578]), (-1,[238, 57]), (1,[38, 257]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (0,2,4,7)
def clause : Clause := [[(-1,[24]), (-1,[47]), (1,[27]), (1,[247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (1,[78]), (-1,[48]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.affine (0,5,1,7)
def clause : Clause := [[(-1,[15]), (1,[17]), (-1,[57]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.supportQuad (8,0,7,4) [6] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C108

namespace C109
def rel : Relation := Relation.supportPent (5,6,2,3,8) true
def clause : Clause := [(rel.index facts true).getD []]
end C109

namespace C110
def rel : Relation := Relation.supportPent (3,8,4,7,6) true
def clause : Clause := [(rel.index facts true).getD []]
end C110

namespace C111
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨4,2,1,6,7⟩
def clause : Clause := [[(-1,[124, 467]), (-1,[246, 147]), (1,[247, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.plucker ⟨5,3,6,7,8⟩
def clause : Clause := [[(-1,[356, 578]), (-1,[357, 568]), (1,[358, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.plucker ⟨6,0,2,7,8⟩
def clause : Clause := [[(1,[26, 678]), (-1,[67, 268]), (-1,[68, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.plucker ⟨6,2,3,5,8⟩
def clause : Clause := [[(-1,[236, 568]), (-1,[256, 368]), (1,[268, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.plucker ⟨6,2,4,7,8⟩
def clause : Clause := [[(1,[246, 678]), (-1,[267, 468]), (-1,[268, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.plucker ⟨6,3,4,1,8⟩
def clause : Clause := [[(1,[346, 168]), (-1,[136, 468]), (-1,[368, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(-1,[37, 578]), (1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨7,2,3,5,8⟩
def clause : Clause := [[(-1,[237, 578]), (1,[257, 378]), (-1,[278, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 0 4 5 1 6 9
def clause : Clause := [[(1,[156, 49]), (-1,[169, 45]), (-1,[569, 14]), (-1,[159, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 0 8 4 5 6 7
def clause : Clause := [[(1,[456, 78]), (-1,[567, 48]), (-1,[467, 58]), (-1,[457, 68])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(-1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.six 4 6 3 5 7 8
def clause : Clause := [[(-1,[357, 468]), (-1,[578, 346]), (1,[378, 456]), (-1,[358, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.six 1 6 2 3 5 8
def clause : Clause := [[(1,[235, 168]), (-1,[358, 126]), (-1,[258, 136]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (1,[57]), (1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (3,5,1,8)
def clause : Clause := [[(-1,[135]), (1,[138]), (-1,[358]), (1,[158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.affine (3,1,6,8)
def clause : Clause := [[(-1,[136]), (1,[368]), (-1,[138]), (1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.affine (4,5,7,8)
def clause : Clause := [[(1,[457]), (1,[478]), (-1,[458]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.affine (4,1,6,8)
def clause : Clause := [[(-1,[146]), (-1,[468]), (1,[148]), (1,[168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.supportQuad (5,3,8,4) [7] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C139

namespace C140
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C140

namespace C141
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨0,2,3,5,1⟩
def clause : Clause := [[(1,[23, 15]), (-1,[25, 13]), (1,[12, 35])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨0,3,6,7,8⟩
def clause : Clause := [[(1,[36, 78]), (-1,[37, 68]), (-1,[38, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,0,2,3,5⟩
def clause : Clause := [[(1,[26, 356]), (-1,[36, 256]), (-1,[56, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨6,0,2,4,7⟩
def clause : Clause := [[(-1,[26, 467]), (-1,[46, 267]), (1,[67, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨6,0,4,5,7⟩
def clause : Clause := [[(-1,[46, 567]), (-1,[56, 467]), (1,[67, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨6,2,4,1,9⟩
def clause : Clause := [[(-1,[246, 169]), (1,[126, 469]), (-1,[269, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨6,3,1,7,8⟩
def clause : Clause := [[(-1,[136, 678]), (1,[367, 168]), (-1,[368, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨6,4,5,1,9⟩
def clause : Clause := [[(-1,[456, 169]), (-1,[146, 569]), (1,[469, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨6,4,5,7,8⟩
def clause : Clause := [[(1,[456, 678]), (-1,[467, 568]), (-1,[468, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨7,2,4,6,8⟩
def clause : Clause := [[(1,[247, 678]), (-1,[267, 478]), (-1,[278, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨7,3,4,6,8⟩
def clause : Clause := [[(1,[347, 678]), (-1,[367, 478]), (-1,[378, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (-1,[367, 578]), (1,[378, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.six 0 7 2 3 5 8
def clause : Clause := [[(-1,[235, 78]), (-1,[358, 27]), (1,[258, 37]), (-1,[238, 57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.six 2 5 4 6 7 8
def clause : Clause := [[(-1,[467, 258]), (1,[678, 245]), (-1,[478, 256]), (-1,[468, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 4 7 0 5 6 8
def clause : Clause := [[(1,[56, 478]), (1,[568, 47]), (-1,[68, 457]), (-1,[58, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 4 7 2 3 5 6
def clause : Clause := [[(-1,[235, 467]), (1,[356, 247]), (-1,[256, 347]), (-1,[236, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 4 7 2 3 5 8
def clause : Clause := [[(-1,[235, 478]), (-1,[358, 247]), (1,[258, 347]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 5 6 2 3 1 8
def clause : Clause := [[(-1,[123, 568]), (-1,[138, 256]), (1,[128, 356]), (-1,[238, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 5 7 2 3 1 8
def clause : Clause := [[(-1,[123, 578]), (1,[138, 257]), (-1,[128, 357]), (-1,[238, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 7 8 2 3 5 6
def clause : Clause := [[(-1,[235, 678]), (1,[356, 278]), (-1,[256, 378]), (-1,[236, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.affine (0,3,1,8)
def clause : Clause := [[(-1,[13]), (1,[18]), (1,[38]), (-1,[138])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(1,[37]), (-1,[78]), (-1,[38]), (1,[378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C167

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C62.terms (by
      have h := p.upper_area.1
      norm_num [C62.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C63.terms (by
      have h := p.upper_area.2
      norm_num [C63.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C64.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C64.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C65.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C65.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C66.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel true (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel true (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel true (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (8,0,7,4) [6] false 0 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,6,2,3,8) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,8,4,7,6) true (by decide +kernel) (by decide +kernel),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (5,3,8,4) [7] true 0 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel true (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel false (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel true (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [23, 75, 45], ⟨57, false, (435471/1000000)⟩⟩, ⟨.polynomial 1, [23, 76, 42], ⟨17, false, (259113/500000)⟩⟩, ⟨.polynomial 2, [11, 52, 47], ⟨347, false, (1263/5000)⟩⟩, ⟨.polynomial 3, [10, 53, 35], ⟨378, false, (52839/250000)⟩⟩, ⟨.polynomial 4, [68, 60, 66, 65, 15], ⟨246, true, (6157/50000)⟩⟩, ⟨.polynomial 5, [72, 57, 70, 59, 11], ⟨234, true, (120487/1000000)⟩⟩, ⟨.polynomial 6, [73, 55, 71, 57, 12], ⟨235, true, (20141/100000)⟩⟩, ⟨.polynomial 6, [74, 56, 72, 58, 24], ⟨138, true, (48203/200000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (48203/200000)⟩, ⟨235, true, (20141/100000)⟩, ⟨234, true, (120487/1000000)⟩, ⟨246, true, (6157/50000)⟩, ⟨378, false, (52839/250000)⟩, ⟨347, false, (1263/5000)⟩, ⟨17, false, (259113/500000)⟩, ⟨57, false, (435471/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [94, 49, 83, 71, 30], ⟨247, true, (130613/1000000)⟩⟩, ⟨.polynomial 8, [89, 50, 84, 63, 6], ⟨14, true, (361873/1000000)⟩⟩, ⟨.polynomial 8, [90, 51, 85, 64, 32], ⟨347, true, (649/5000)⟩⟩, ⟨.polynomial 9, [90, 43, 84, 61, 18], ⟨57, true, (304913/1000000)⟩⟩, ⟨.polynomial 10, [5, 44, 72, 62, 19], ⟨257, true, (56219/500000)⟩⟩, ⟨.polynomial 11, [64, 45, 63, 47, 20], ⟨157, true, (19963/100000)⟩⟩, ⟨.polynomial 12, [99, 54, 85, 77, 36], ⟨129, true, (103931/1000000)⟩⟩, ⟨.polynomial 13, [93, 48, 86, 66, 35], ⟨139, true, (127899/1000000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (127899/1000000)⟩, ⟨129, true, (103931/1000000)⟩, ⟨157, true, (19963/100000)⟩, ⟨257, true, (56219/500000)⟩, ⟨57, true, (304913/1000000)⟩, ⟨347, true, (649/5000)⟩, ⟨14, true, (361873/1000000)⟩, ⟨247, true, (130613/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [99, 48, 84, 3, 15], ⟨278, true, (131621/1000000)⟩⟩, ⟨.polynomial 15, [6, 49, 67, 54, 13], ⟨457, true, (19607/200000)⟩⟩, ⟨.polynomial 16, [100, 67, 91, 83, 30], ⟨38, true, (163941/1000000)⟩⟩, ⟨.polynomial 17, [84, 56, 2, 71, 15], ⟨248, true, (24709/250000)⟩⟩, ⟨.polynomial 18, [82, 53, 5, 63, 31], ⟨149, true, (12623/125000)⟩⟩, ⟨.polynomial 19, [71, 95, 53, 101, 70, 96, 44], ⟨378, true, (5889/40000)⟩⟩, ⟨.polynomial 20, [72, 91, 54, 99, 71, 92, 18], ⟨56, true, (204607/1000000)⟩⟩, ⟨.polynomial 21, [74, 92, 58, 4, 70, 96, 41], ⟨356, true, (53687/250000)⟩⟩]
def state2 : List Endpoint := [⟨356, true, (53687/250000)⟩, ⟨56, true, (204607/1000000)⟩, ⟨378, true, (5889/40000)⟩, ⟨149, true, (12623/125000)⟩, ⟨248, true, (24709/250000)⟩, ⟨38, true, (163941/1000000)⟩, ⟨457, true, (19607/200000)⟩, ⟨278, true, (131621/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [12, 89, 56, 111, 92, 17, 43], ⟨237, true, (22437/200000)⟩⟩, ⟨.polynomial 23, [74, 109, 98, 91, 6, 86, 52], ⟨268, true, (121969/1000000)⟩⟩, ⟨.polynomial 24, [16, 76, 67, 105, 101, 77, 35], ⟨17, true, (81171/250000)⟩⟩, ⟨.polynomial 25, [103, 76, 96, 82, 101, 3, 54], ⟨468, true, (5159/40000)⟩⟩, ⟨.polynomial 26, [19, 77, 65, 21, 8, 78, 37], ⟨278, true, (36687/250000)⟩⟩, ⟨.polynomial 27, [71, 79, 68, 80, 70, 5, 38], ⟨167, true, (5589/25000)⟩⟩, ⟨.polynomial 28, [69, 79, 67, 6, 2, 80, 39], ⟨678, true, (132041/1000000)⟩⟩, ⟨.polynomial 29, [70, 79, 67, 7, 69, 81, 40], ⟨679, true, (155741/1000000)⟩⟩]
def state3 : List Endpoint := [⟨679, true, (155741/1000000)⟩, ⟨678, true, (132041/1000000)⟩, ⟨167, true, (5589/25000)⟩, ⟨278, true, (36687/250000)⟩, ⟨468, true, (5159/40000)⟩, ⟨17, true, (81171/250000)⟩, ⟨268, true, (121969/1000000)⟩, ⟨237, true, (22437/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [108, 24, 101, 86, 106, 79, 58], ⟨468, true, (164077/1000000)⟩⟩, ⟨.polynomial 31, [10, 25, 102, 84, 106, 80, 33], ⟨13, true, (30387/100000)⟩⟩, ⟨.polynomial 32, [95, 18, 90, 85, 93, 81, 50], ⟨569, true, (95507/500000)⟩⟩, ⟨.polynomial 33, [14, 101, 20, 88, 97, 82, 49], ⟨369, true, (105993/1000000)⟩⟩, ⟨.polynomial 34, [83, 73, 82, 77, 28, 75, 33], ⟨168, true, (78607/500000)⟩⟩, ⟨.polynomial 35, [31, 23, 100, 87, 104, 19, 45], ⟨257, true, (133413/1000000)⟩⟩, ⟨.polynomial 36, [32, 8, 92, 95, 105, 77, 52], ⟨367, true, (15019/125000)⟩⟩, ⟨.polynomial 37, [123, 115, 34], ⟨24, true, (15457/50000)⟩⟩]
def state4 : List Endpoint := [⟨24, true, (15457/50000)⟩, ⟨367, true, (15019/125000)⟩, ⟨257, true, (133413/1000000)⟩, ⟨168, true, (78607/500000)⟩, ⟨369, true, (105993/1000000)⟩, ⟨569, true, (95507/500000)⟩, ⟨13, true, (30387/100000)⟩, ⟨468, true, (164077/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨24, true, (15457/50000)⟩, ⟨367, true, (15019/125000)⟩, ⟨257, true, (133413/1000000)⟩, ⟨168, true, (78607/500000)⟩, ⟨369, true, (105993/1000000)⟩, ⟨569, true, (95507/500000)⟩, ⟨13, true, (30387/100000)⟩, ⟨468, true, (164077/1000000)⟩, ⟨679, true, (155741/1000000)⟩, ⟨678, true, (132041/1000000)⟩, ⟨167, true, (5589/25000)⟩, ⟨278, true, (36687/250000)⟩, ⟨17, true, (81171/250000)⟩, ⟨268, true, (121969/1000000)⟩, ⟨237, true, (22437/200000)⟩, ⟨356, true, (53687/250000)⟩, ⟨56, true, (204607/1000000)⟩, ⟨378, true, (5889/40000)⟩, ⟨149, true, (12623/125000)⟩, ⟨38, true, (163941/1000000)⟩, ⟨457, true, (19607/200000)⟩, ⟨129, true, (103931/1000000)⟩, ⟨157, true, (19963/100000)⟩, ⟨57, true, (304913/1000000)⟩, ⟨347, true, (649/5000)⟩, ⟨247, true, (130613/1000000)⟩, ⟨235, true, (20141/100000)⟩, ⟨234, true, (120487/1000000)⟩, ⟨246, true, (6157/50000)⟩, ⟨378, false, (52839/250000)⟩, ⟨17, false, (259113/500000)⟩, ⟨469, false, (307287352083/500000000000)⟩, ⟨148, false, (349357284819/500000000000)⟩, ⟨458, false, (169370546527/500000000000)⟩, ⟨456, false, (432935935791/1000000000000)⟩, ⟨145, false, (221466603189/500000000000)⟩, ⟨138, false, (645330360783/1000000000000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨268, false, (63286544797/200000000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨38, false, (262697969331/500000000000)⟩, ⟨37, false, (67421119727/100000000000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨26, false, (28970314601/125000000000)⟩, ⟨25, false, (342914171359/500000000000)⟩, ⟨24, false, (34057956589/50000000000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (292358907939/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 21, 22, 25, 26, 28, 29, 31, 33, 34, 35, 36, 38, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 81, 83, 84, 87, 90, 91, 92, 94, 96, 98, 101, 102, 103, 105, 106, 107, 109, 110, 111, 112, 113, 115, 116, 117, 119, 120, 121, 123, 124, 125, 127] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [93, 16, 75], ⟨25, true, (390607/1000000)⟩⟩, ⟨.polynomial 39, [56, 82, 40], ⟨28, false, (113799/250000)⟩⟩, ⟨.polynomial 40, [90, 84, 3], ⟨37, true, (38269/125000)⟩⟩, ⟨.polynomial 41, [89, 26, 23], ⟨45, true, (123987/250000)⟩⟩, ⟨.polynomial 42, [0, 50, 37], ⟨48, false, (168389/250000)⟩⟩, ⟨.polynomial 43, [91, 17, 70], ⟨14, true, (127671/250000)⟩⟩, ⟨.polynomial 44, [93, 87, 13], ⟨48, true, (350077/1000000)⟩⟩, ⟨.polynomial 45, [23, 53, 88], ⟨568, false, (106631/200000)⟩⟩]
def state5 : List Endpoint := [⟨568, false, (106631/200000)⟩, ⟨48, true, (350077/1000000)⟩, ⟨14, true, (127671/250000)⟩, ⟨48, false, (168389/250000)⟩, ⟨45, true, (123987/250000)⟩, ⟨37, true, (38269/125000)⟩, ⟨28, false, (113799/250000)⟩, ⟨25, true, (390607/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [31, 54, 67], ⟨78, false, (432849/1000000)⟩⟩, ⟨.polynomial 47, [93, 90, 12], ⟨18, true, (171607/500000)⟩⟩, ⟨.polynomial 48, [92, 91, 19], ⟨78, true, (318041/1000000)⟩⟩, ⟨.polynomial 49, [90, 84, 15], ⟨239, true, (291993/1000000)⟩⟩, ⟨.polynomial 50, [37, 14, 32], ⟨245, true, (362061/1000000)⟩⟩, ⟨.polynomial 51, [88, 86, 18], ⟨259, true, (188507/500000)⟩⟩, ⟨.polynomial 52, [16, 25, 73], ⟨258, true, (373161/1000000)⟩⟩, ⟨.polynomial 53, [39, 84, 35], ⟨345, true, (64167/200000)⟩⟩]
def state6 : List Endpoint := [⟨345, true, (64167/200000)⟩, ⟨258, true, (373161/1000000)⟩, ⟨259, true, (188507/500000)⟩, ⟨245, true, (362061/1000000)⟩, ⟨239, true, (291993/1000000)⟩, ⟨78, true, (318041/1000000)⟩, ⟨18, true, (171607/500000)⟩, ⟨78, false, (432849/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [85, 33, 75], ⟨358, true, (13329/40000)⟩⟩, ⟨.polynomial 54, [86, 54, 34], ⟨578, false, (157131/1000000)⟩⟩, ⟨.polynomial 55, [83, 82, 28], ⟨146, true, (10239/25000)⟩⟩, ⟨.polynomial 56, [83, 81, 27], ⟨469, true, (341741/1000000)⟩⟩, ⟨.polynomial 57, [13, 77], ⟨248, true, (5849/50000)⟩⟩, ⟨.polynomial 58, [113, 12], ⟨28, true, (3219/20000)⟩⟩, ⟨.polynomial 59, [18, 71], ⟨145, true, (7727/50000)⟩⟩, ⟨.polynomial 60, [17, 73], ⟨15, true, (50111/250000)⟩⟩]
def state7 : List Endpoint := [⟨15, true, (50111/250000)⟩, ⟨145, true, (7727/50000)⟩, ⟨28, true, (3219/20000)⟩, ⟨248, true, (5849/50000)⟩, ⟨469, true, (341741/1000000)⟩, ⟨146, true, (10239/25000)⟩, ⟨578, false, (157131/1000000)⟩, ⟨358, true, (13329/40000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 61, [7, 16], ⟨368, true, (79779/500000)⟩⟩, ⟨.polynomial 62, [2], ⟨134, false, (42273/50000)⟩⟩, ⟨.polynomial 63, [10], ⟨135, false, (135833/200000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [83, 102, 43, 120, 24, 41, 96], ⟨367, true, (127627/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [82, 43, 44, 116, 34, 4], ⟨16, true, (93223/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [82, 97, 0, 117, 76, 2], ⟨156, false, (141311/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [83, 98, 1, 118, 53, 99, 52], ⟨567, true, (5661/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,8, true⟩, [84, 99, 2, 119, 116, 14, 92], ⟨568, true, (359783/1000000)⟩⟩]
def state8 : List Endpoint := [⟨568, true, (359783/1000000)⟩, ⟨567, true, (5661/40000)⟩, ⟨156, false, (141311/250000)⟩, ⟨16, true, (93223/1000000)⟩, ⟨367, true, (127627/1000000)⟩, ⟨135, false, (135833/200000)⟩, ⟨134, false, (42273/50000)⟩, ⟨368, true, (79779/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [84, 4, 114, 120, 8, 102, 54], ⟨156, true, (124787/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [82, 98, 45, 119, 33, 110], ⟨247, true, (66237/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [83, 99, 46, 120, 128, 77], ⟨127, false, (314451/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [30, 42, 116, 122, 29, 25], ⟨16, true, (1179/10000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [82, 4, 117, 52, 125, 55], ⟨36, true, (108527/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [83, 5, 118, 53, 83], ⟨56, false, (377979/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [84, 6, 119, 54, 83, 99], ⟨168, false, (419221/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,2, true⟩, [85, 98, 28, 62, 95, 37], ⟨27, false, (104881/200000)⟩⟩]
def state9 : List Endpoint := [⟨27, false, (104881/200000)⟩, ⟨168, false, (419221/1000000)⟩, ⟨56, false, (377979/1000000)⟩, ⟨36, true, (108527/1000000)⟩, ⟨16, true, (1179/10000)⟩, ⟨127, false, (314451/500000)⟩, ⟨247, true, (66237/500000)⟩, ⟨156, true, (124787/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨27, false, (104881/200000)⟩, ⟨168, false, (419221/1000000)⟩, ⟨56, false, (377979/1000000)⟩, ⟨36, true, (108527/1000000)⟩, ⟨16, true, (1179/10000)⟩, ⟨127, false, (314451/500000)⟩, ⟨247, true, (66237/500000)⟩, ⟨156, true, (124787/500000)⟩, ⟨567, true, (5661/40000)⟩, ⟨156, false, (141311/250000)⟩, ⟨135, false, (135833/200000)⟩, ⟨134, false, (42273/50000)⟩, ⟨368, true, (79779/500000)⟩, ⟨145, true, (7727/50000)⟩, ⟨28, true, (3219/20000)⟩, ⟨248, true, (5849/50000)⟩, ⟨469, true, (341741/1000000)⟩, ⟨146, true, (10239/25000)⟩, ⟨578, false, (157131/1000000)⟩, ⟨358, true, (13329/40000)⟩, ⟨258, true, (373161/1000000)⟩, ⟨259, true, (188507/500000)⟩, ⟨245, true, (362061/1000000)⟩, ⟨239, true, (291993/1000000)⟩, ⟨78, true, (318041/1000000)⟩, ⟨18, true, (171607/500000)⟩, ⟨78, false, (432849/1000000)⟩, ⟨48, true, (350077/1000000)⟩, ⟨14, true, (127671/250000)⟩, ⟨25, true, (390607/1000000)⟩, ⟨257, true, (133413/1000000)⟩, ⟨168, true, (78607/500000)⟩, ⟨369, true, (105993/1000000)⟩, ⟨678, true, (132041/1000000)⟩, ⟨167, true, (5589/25000)⟩, ⟨17, true, (81171/250000)⟩, ⟨268, true, (121969/1000000)⟩, ⟨149, true, (12623/125000)⟩, ⟨38, true, (163941/1000000)⟩, ⟨457, true, (19607/200000)⟩, ⟨129, true, (103931/1000000)⟩, ⟨157, true, (19963/100000)⟩, ⟨57, true, (304913/1000000)⟩, ⟨347, true, (649/5000)⟩, ⟨235, true, (20141/100000)⟩, ⟨234, true, (120487/1000000)⟩, ⟨246, true, (6157/50000)⟩, ⟨378, false, (52839/250000)⟩, ⟨17, false, (259113/500000)⟩, ⟨469, false, (307287352083/500000000000)⟩, ⟨148, false, (349357284819/500000000000)⟩, ⟨456, false, (432935935791/1000000000000)⟩, ⟨145, false, (221466603189/500000000000)⟩, ⟨138, false, (645330360783/1000000000000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨38, false, (262697969331/500000000000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨25, false, (342914171359/500000000000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (292358907939/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 33, 34, 39, 42, 43, 44, 49, 50, 52, 53, 58, 59, 60, 61, 62, 63, 64, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 120, 121, 122, 123, 126, 127, 129, 130, 131, 132, 134, 135] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [62, 72, 24, 42, 62], ⟨57, false, (419721/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [63, 73, 25, 43, 30, 58], ⟨257, false, (277391/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 33, 94, 6, 104, 93, 92], ⟨236, true, (117563/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, false⟩, [29, 36, 95, 96, 103, 17], ⟨26, true, (3781/40000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [30, 37, 96, 97, 39, 29], ⟨16, true, (143501/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [31, 38, 97, 98, 74, 87, 24], ⟨356, false, (50351/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,8, true⟩, [32, 39, 98, 99, 73, 53], ⟨368, false, (345039/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [33, 40, 99, 100, 69, 25], ⟨568, false, (101507/200000)⟩⟩]
def state10 : List Endpoint := [⟨568, false, (101507/200000)⟩, ⟨368, false, (345039/1000000)⟩, ⟨356, false, (50351/125000)⟩, ⟨16, true, (143501/1000000)⟩, ⟨26, true, (3781/40000)⟩, ⟨236, true, (117563/1000000)⟩, ⟨257, false, (277391/1000000)⟩, ⟨57, false, (419721/1000000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,4,5), 7, 3,8, false⟩, [68, 47, 38, 14, 98, 92, 27], ⟨378, true, (150639/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [68, 26, 96, 55, 30, 88, 82], ⟨569, true, (453/2000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [66, 0, 96, 98, 32, 99], ⟨246, true, (33413/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [66, 50, 93, 54, 8, 0, 99], ⟨267, true, (10711/100000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [67, 51, 94, 55, 35, 101, 33], ⟨279, true, (80479/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [68, 52, 95, 56, 45, 29, 3], ⟨679, true, (191643/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [68, 86, 5, 96, 52, 76], ⟨78, false, (403517/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,4, true⟩, [69, 87, 6, 97, 60, 75, 30], ⟨247, false, (238093/1000000)⟩⟩]
def state11 : List Endpoint := [⟨247, false, (238093/1000000)⟩, ⟨78, false, (403517/1000000)⟩, ⟨679, true, (191643/1000000)⟩, ⟨279, true, (80479/200000)⟩, ⟨267, true, (10711/100000)⟩, ⟨246, true, (33413/250000)⟩, ⟨569, true, (453/2000)⟩, ⟨378, true, (150639/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [70, 88, 7, 98, 60, 36], ⟨257, true, (33619/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,8, true⟩, [71, 89, 8, 99, 107, 74], ⟨278, false, (31631/100000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,4, true⟩, [72, 90, 9, 100, 73, 102], ⟨347, false, (26441/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 3,6, false⟩, [73, 91, 10, 101, 13, 12], ⟨367, false, (73753/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,8, false⟩, [71, 28, 97, 59, 35, 40, 56], ⟨278, true, (8657/50000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [72, 29, 98, 60, 105, 40, 33], ⟨378, true, (79837/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, true⟩, [73, 30, 99, 61, 74, 31], ⟨157, false, (1262/3125)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [72, 9, 98, 100, 68, 20, 46], ⟨237, true, (14487/100000)⟩⟩]
def state12 : List Endpoint := [⟨237, true, (14487/100000)⟩, ⟨157, false, (1262/3125)⟩, ⟨378, true, (79837/500000)⟩, ⟨278, true, (8657/50000)⟩, ⟨367, false, (73753/250000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨257, true, (33619/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨237, true, (14487/100000)⟩, ⟨157, false, (1262/3125)⟩, ⟨378, true, (79837/500000)⟩, ⟨278, true, (8657/50000)⟩, ⟨367, false, (73753/250000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨257, true, (33619/250000)⟩, ⟨247, false, (238093/1000000)⟩, ⟨78, false, (403517/1000000)⟩, ⟨279, true, (80479/200000)⟩, ⟨267, true, (10711/100000)⟩, ⟨246, true, (33413/250000)⟩, ⟨569, true, (453/2000)⟩, ⟨568, false, (101507/200000)⟩, ⟨356, false, (50351/125000)⟩, ⟨16, true, (143501/1000000)⟩, ⟨26, true, (3781/40000)⟩, ⟨236, true, (117563/1000000)⟩, ⟨257, false, (277391/1000000)⟩, ⟨57, false, (419721/1000000)⟩, ⟨27, false, (104881/200000)⟩, ⟨168, false, (419221/1000000)⟩, ⟨56, false, (377979/1000000)⟩, ⟨36, true, (108527/1000000)⟩, ⟨127, false, (314451/500000)⟩, ⟨247, true, (66237/500000)⟩, ⟨156, true, (124787/500000)⟩, ⟨567, true, (5661/40000)⟩, ⟨135, false, (135833/200000)⟩, ⟨134, false, (42273/50000)⟩, ⟨368, true, (79779/500000)⟩, ⟨145, true, (7727/50000)⟩, ⟨28, true, (3219/20000)⟩, ⟨146, true, (10239/25000)⟩, ⟨78, true, (318041/1000000)⟩, ⟨48, true, (350077/1000000)⟩, ⟨14, true, (127671/250000)⟩, ⟨678, true, (132041/1000000)⟩, ⟨167, true, (5589/25000)⟩, ⟨149, true, (12623/125000)⟩, ⟨457, true, (19607/200000)⟩, ⟨129, true, (103931/1000000)⟩, ⟨157, true, (19963/100000)⟩, ⟨57, true, (304913/1000000)⟩, ⟨378, false, (52839/250000)⟩, ⟨17, false, (259113/500000)⟩, ⟨148, false, (349357284819/500000000000)⟩, ⟨456, false, (432935935791/1000000000000)⟩, ⟨145, false, (221466603189/500000000000)⟩, ⟨138, false, (645330360783/1000000000000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨25, false, (342914171359/500000000000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (292358907939/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 37, 38, 41, 48, 51, 52, 57, 58, 61, 63, 64, 65, 66, 71, 72, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 116, 117, 118, 119, 120, 121, 122, 123, 125, 126] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 64, [86, 28], ⟨58, true, (5931/8000)⟩⟩, ⟨.polynomial 65, [12, 73], ⟨124, true, (8837/12500)⟩⟩, ⟨.polynomial 66, [13, 74], ⟨249, true, (8837/12500)⟩⟩, ⟨.polynomial 67, [20, 92, 15], ⟨24, true, (321177/1000000)⟩⟩, ⟨.polynomial 68, [21, 90, 15], ⟨27, true, (58927/200000)⟩⟩, ⟨.polynomial 69, [29, 21, 81], ⟨13, true, (86257/250000)⟩⟩, ⟨.polynomial 70, [15, 92, 91], ⟨678, false, (217517/1000000)⟩⟩, ⟨.polynomial 71, [25, 89, 83], ⟨123, true, (303563/1000000)⟩⟩]
def state13 : List Endpoint := [⟨123, true, (303563/1000000)⟩, ⟨678, false, (217517/1000000)⟩, ⟨13, true, (86257/250000)⟩, ⟨27, true, (58927/200000)⟩, ⟨24, true, (321177/1000000)⟩, ⟨249, true, (8837/12500)⟩, ⟨124, true, (8837/12500)⟩, ⟨58, true, (5931/8000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 72, [15, 11, 75], ⟨258, true, (50077/125000)⟩⟩, ⟨.polynomial 73, [92, 90, 22], ⟨259, true, (33/80)⟩⟩, ⟨.polynomial 3, [87, 12, 77], ⟨358, true, (172837/500000)⟩⟩, ⟨.polynomial 74, [52, 83, 39], ⟨456, true, (4157/12500)⟩⟩, ⟨.polynomial 75, [40, 79, 50], ⟨568, true, (183283/500000)⟩⟩, ⟨.polynomial 76, [8, 98, 46, 99, 22], ⟨26, true, (21/200)⟩⟩, ⟨.polynomial 77, [58, 99, 13, 100, 23], ⟨56, true, (241141/1000000)⟩⟩, ⟨.polynomial 78, [13, 26, 41, 97, 40], ⟨246, true, (69997/500000)⟩⟩]
def state14 : List Endpoint := [⟨246, true, (69997/500000)⟩, ⟨56, true, (241141/1000000)⟩, ⟨26, true, (21/200)⟩, ⟨568, true, (183283/500000)⟩, ⟨456, true, (4157/12500)⟩, ⟨358, true, (172837/500000)⟩, ⟨259, true, (33/80)⟩, ⟨258, true, (50077/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [14, 97, 0, 58, 70], ⟨126, true, (47687/500000)⟩⟩, ⟨.polynomial 6, [9, 6, 101, 95, 67], ⟨235, true, (3803/15625)⟩⟩, ⟨.polynomial 80, [96, 49, 7, 94, 33], ⟨138, true, (301867/1000000)⟩⟩, ⟨.polynomial 7, [15, 92, 107, 17, 80], ⟨247, true, (5431/40000)⟩⟩, ⟨.polynomial 81, [57, 95, 56, 52, 82], ⟨148, true, (81737/500000)⟩⟩, ⟨.polynomial 9, [111, 88, 20, 98, 72], ⟨57, true, (316001/1000000)⟩⟩, ⟨.polynomial 10, [4, 89, 13, 99, 73], ⟨257, true, (18841/125000)⟩⟩, ⟨.polynomial 12, [116, 63, 110, 21, 84], ⟨129, true, (13337/125000)⟩⟩]
def state15 : List Endpoint := [⟨129, true, (13337/125000)⟩, ⟨257, true, (18841/125000)⟩, ⟨57, true, (316001/1000000)⟩, ⟨148, true, (81737/500000)⟩, ⟨247, true, (5431/40000)⟩, ⟨138, true, (301867/1000000)⟩, ⟨235, true, (3803/15625)⟩, ⟨126, true, (47687/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 13, [18, 92, 111, 102, 83], ⟨139, true, (137957/1000000)⟩⟩, ⟨.polynomial 82, [105, 93, 0, 57, 54], ⟨149, true, (13459/125000)⟩⟩, ⟨.polynomial 83, [102, 5, 7, 60, 56], ⟨168, true, (164213/1000000)⟩⟩, ⟨.polynomial 84, [116, 14, 112, 15, 50], ⟨468, true, (10751/62500)⟩⟩, ⟨.polynomial 85, [114, 1, 113, 67, 21], ⟨16, true, (165793/1000000)⟩⟩, ⟨.polynomial 14, [24, 96, 64, 6, 49], ⟨278, true, (179497/1000000)⟩⟩, ⟨.polynomial 86, [41, 100, 40, 102, 38], ⟨679, true, (99507/500000)⟩⟩, ⟨.polynomial 87, [103, 98, 102, 59, 24], ⟨457, true, (100271/1000000)⟩⟩]
def state16 : List Endpoint := [⟨457, true, (100271/1000000)⟩, ⟨679, true, (99507/500000)⟩, ⟨278, true, (179497/1000000)⟩, ⟨16, true, (165793/1000000)⟩, ⟨468, true, (10751/62500)⟩, ⟨168, true, (164213/1000000)⟩, ⟨149, true, (13459/125000)⟩, ⟨139, true, (137957/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 16, [65, 21, 31, 116, 85], ⟨38, true, (49003/250000)⟩⟩, ⟨.polynomial 17, [117, 104, 3, 112, 78], ⟨248, true, (119903/1000000)⟩⟩, ⟨.polynomial 88, [11, 70, 101, 30, 25, 122, 96], ⟨278, true, (96459/500000)⟩⟩, ⟨.polynomial 19, [112, 71, 102, 126, 24, 123, 97], ⟨378, true, (83919/500000)⟩⟩, ⟨.polynomial 89, [18, 121, 25, 22, 120, 21, 89], ⟨36, true, (64001/500000)⟩⟩, ⟨.polynomial 20, [114, 122, 104, 0, 26, 123, 82], ⟨56, true, (124673/500000)⟩⟩, ⟨.polynomial 90, [110, 71, 49, 74, 18, 123, 47], ⟨246, true, (5041/31250)⟩⟩, ⟨.polynomial 91, [119, 124, 73, 6, 115, 75, 96], ⟨346, true, (3653/15625)⟩⟩]
def state17 : List Endpoint := [⟨346, true, (3653/15625)⟩, ⟨246, true, (5041/31250)⟩, ⟨56, true, (124673/500000)⟩, ⟨36, true, (64001/500000)⟩, ⟨378, true, (83919/500000)⟩, ⟨278, true, (96459/500000)⟩, ⟨248, true, (119903/1000000)⟩, ⟨38, true, (49003/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨346, true, (3653/15625)⟩, ⟨246, true, (5041/31250)⟩, ⟨56, true, (124673/500000)⟩, ⟨36, true, (64001/500000)⟩, ⟨378, true, (83919/500000)⟩, ⟨278, true, (96459/500000)⟩, ⟨248, true, (119903/1000000)⟩, ⟨38, true, (49003/250000)⟩, ⟨457, true, (100271/1000000)⟩, ⟨679, true, (99507/500000)⟩, ⟨16, true, (165793/1000000)⟩, ⟨468, true, (10751/62500)⟩, ⟨149, true, (13459/125000)⟩, ⟨139, true, (137957/1000000)⟩, ⟨129, true, (13337/125000)⟩, ⟨257, true, (18841/125000)⟩, ⟨57, true, (316001/1000000)⟩, ⟨138, true, (301867/1000000)⟩, ⟨235, true, (3803/15625)⟩, ⟨126, true, (47687/500000)⟩, ⟨26, true, (21/200)⟩, ⟨568, true, (183283/500000)⟩, ⟨358, true, (172837/500000)⟩, ⟨259, true, (33/80)⟩, ⟨249, true, (8837/12500)⟩, ⟨124, true, (8837/12500)⟩, ⟨58, true, (5931/8000)⟩, ⟨237, true, (14487/100000)⟩, ⟨157, false, (1262/3125)⟩, ⟨367, false, (73753/250000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨247, false, (238093/1000000)⟩, ⟨78, false, (403517/1000000)⟩, ⟨267, true, (10711/100000)⟩, ⟨568, false, (101507/200000)⟩, ⟨356, false, (50351/125000)⟩, ⟨236, true, (117563/1000000)⟩, ⟨257, false, (277391/1000000)⟩, ⟨27, false, (104881/200000)⟩, ⟨168, false, (419221/1000000)⟩, ⟨156, true, (124787/500000)⟩, ⟨567, true, (5661/40000)⟩, ⟨368, true, (79779/500000)⟩, ⟨146, true, (10239/25000)⟩, ⟨78, true, (318041/1000000)⟩, ⟨48, true, (350077/1000000)⟩, ⟨14, true, (127671/250000)⟩, ⟨167, true, (5589/25000)⟩, ⟨157, true, (19963/100000)⟩, ⟨378, false, (52839/250000)⟩, ⟨17, false, (259113/500000)⟩, ⟨148, false, (349357284819/500000000000)⟩, ⟨456, false, (432935935791/1000000000000)⟩, ⟨145, false, (221466603189/500000000000)⟩, ⟨138, false, (645330360783/1000000000000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨25, false, (342914171359/500000000000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (292358907939/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23, 26, 27, 29, 30, 37, 38, 39, 40, 41, 44, 45, 46, 48, 49, 51, 54, 55, 58, 59, 61, 62, 67, 68, 71, 74, 75, 76, 77, 79, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133, 134] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 21, [82, 88, 41, 7, 80, 26, 62], ⟨356, true, (241403/1000000)⟩⟩, ⟨.polynomial 21, [83, 89, 42, 8, 81, 27, 37], ⟨18, true, (422043/1000000)⟩⟩, ⟨.polynomial 92, [84, 47, 51, 9, 83, 0, 65], ⟨137, true, (154479/500000)⟩⟩, ⟨.polynomial 93, [83, 48, 51, 10, 0, 91, 65], ⟨367, true, (72513/500000)⟩⟩, ⟨.polynomial 23, [26, 24, 30, 41, 11, 90, 72], ⟨268, true, (40859/250000)⟩⟩, ⟨.polynomial 24, [52, 86, 82, 98, 96, 87, 62], ⟨17, true, (178119/500000)⟩⟩, ⟨.polynomial 94, [39, 63, 97, 28, 52, 87, 99], ⟨478, false, (184429/1000000)⟩⟩, ⟨.polynomial 27, [51, 88, 83, 89, 84, 6, 64], ⟨167, true, (4014/15625)⟩⟩]
def state18 : List Endpoint := [⟨167, true, (4014/15625)⟩, ⟨478, false, (184429/1000000)⟩, ⟨17, true, (178119/500000)⟩, ⟨268, true, (40859/250000)⟩, ⟨367, true, (72513/500000)⟩, ⟨137, true, (154479/500000)⟩, ⟨18, true, (422043/1000000)⟩, ⟨356, true, (241403/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 28, [84, 30, 83, 7, 19, 89, 65], ⟨678, true, (40239/250000)⟩⟩, ⟨.polynomial 30, [101, 26, 97, 93, 55, 89, 76], ⟨468, true, (7367/40000)⟩⟩, ⟨.polynomial 33, [22, 47, 24, 10, 34, 90, 70], ⟨369, true, (59307/500000)⟩⟩, ⟨.polynomial 95, [97, 85, 96, 19, 34, 87, 43], ⟨569, true, (29577/125000)⟩⟩, ⟨.polynomial 96, [11, 87, 55, 20, 34, 88, 47], ⟨347, true, (69549/500000)⟩⟩, ⟨.polynomial 34, [93, 88, 56, 90, 30, 89, 43], ⟨168, true, (243757/1000000)⟩⟩, ⟨.polynomial 97, [110, 35, 101, 16, 21, 100, 50], ⟨28, true, (2929/15625)⟩⟩, ⟨.polynomial 98, [111, 86, 102, 31, 0, 96, 53], ⟨38, true, (49993/250000)⟩⟩]
def state19 : List Endpoint := [⟨38, true, (49993/250000)⟩, ⟨28, true, (2929/15625)⟩, ⟨168, true, (243757/1000000)⟩, ⟨347, true, (69549/500000)⟩, ⟨569, true, (29577/125000)⟩, ⟨369, true, (59307/500000)⟩, ⟨468, true, (7367/40000)⟩, ⟨678, true, (40239/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 99, [99, 35, 22, 96, 103, 60, 56], ⟨234, true, (138613/1000000)⟩⟩, ⟨.polynomial 100, [56, 108, 49], ⟨24, false, (334749/500000)⟩⟩, ⟨.polynomial 38, [38, 20, 104], ⟨25, true, (223673/500000)⟩⟩, ⟨.polynomial 101, [39, 108, 53], ⟨27, true, (30511/100000)⟩⟩, ⟨.polynomial 102, [23, 22, 19], ⟨35, true, (618751/1000000)⟩⟩, ⟨.polynomial 40, [24, 110, 17], ⟨37, true, (91507/250000)⟩⟩, ⟨.polynomial 41, [113, 38, 30], ⟨45, true, (63659/125000)⟩⟩, ⟨.polynomial 43, [114, 17, 100], ⟨14, true, (271119/500000)⟩⟩]
def state20 : List Endpoint := [⟨14, true, (271119/500000)⟩, ⟨45, true, (63659/125000)⟩, ⟨37, true, (91507/250000)⟩, ⟨35, true, (618751/1000000)⟩, ⟨27, true, (30511/100000)⟩, ⟨25, true, (223673/500000)⟩, ⟨24, false, (334749/500000)⟩, ⟨234, true, (138613/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 44, [116, 112, 14], ⟨48, true, (14807/40000)⟩⟩, ⟨.polynomial 103, [116, 58, 18], ⟨48, false, (247473/500000)⟩⟩, ⟨.polynomial 104, [42, 77, 54], ⟨15, false, (121213/200000)⟩⟩, ⟨.polynomial 45, [29, 90, 115], ⟨568, false, (15263/31250)⟩⟩, ⟨.polynomial 47, [38, 116, 14], ⟨18, true, (10051/20000)⟩⟩, ⟨.polynomial 48, [118, 117, 20], ⟨78, true, (86739/250000)⟩⟩, ⟨.polynomial 105, [67, 49, 110], ⟨123, true, (305937/1000000)⟩⟩, ⟨.polynomial 49, [68, 116, 20], ⟨239, true, (329177/1000000)⟩⟩]
def state21 : List Endpoint := [⟨239, true, (329177/1000000)⟩, ⟨123, true, (305937/1000000)⟩, ⟨78, true, (86739/250000)⟩, ⟨18, true, (10051/20000)⟩, ⟨568, false, (15263/31250)⟩, ⟨15, false, (121213/200000)⟩, ⟨48, false, (247473/500000)⟩, ⟨48, true, (14807/40000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 106, [33, 91, 117], ⟨469, false, (587601/1000000)⟩⟩, ⟨.polynomial 51, [119, 118, 21], ⟨259, true, (52827/125000)⟩⟩, ⟨.polynomial 52, [49, 39, 105], ⟨258, true, (218323/500000)⟩⟩, ⟨.polynomial 53, [22, 116, 43], ⟨345, true, (332369/1000000)⟩⟩, ⟨.polynomial 54, [117, 40, 107], ⟨358, true, (176919/500000)⟩⟩, ⟨.polynomial 54, [118, 93, 41], ⟨578, false, (68259/500000)⟩⟩, ⟨.polynomial 55, [115, 114, 30], ⟨146, true, (27681/62500)⟩⟩, ⟨.polynomial 56, [115, 113, 48], ⟨469, true, (192507/500000)⟩⟩]
def state22 : List Endpoint := [⟨469, true, (192507/500000)⟩, ⟨146, true, (27681/62500)⟩, ⟨578, false, (68259/500000)⟩, ⟨358, true, (176919/500000)⟩, ⟨345, true, (332369/1000000)⟩, ⟨258, true, (218323/500000)⟩, ⟨259, true, (52827/125000)⟩, ⟨469, false, (587601/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨469, true, (192507/500000)⟩, ⟨146, true, (27681/62500)⟩, ⟨578, false, (68259/500000)⟩, ⟨358, true, (176919/500000)⟩, ⟨345, true, (332369/1000000)⟩, ⟨258, true, (218323/500000)⟩, ⟨259, true, (52827/125000)⟩, ⟨469, false, (587601/1000000)⟩, ⟨239, true, (329177/1000000)⟩, ⟨123, true, (305937/1000000)⟩, ⟨78, true, (86739/250000)⟩, ⟨18, true, (10051/20000)⟩, ⟨568, false, (15263/31250)⟩, ⟨15, false, (121213/200000)⟩, ⟨48, false, (247473/500000)⟩, ⟨48, true, (14807/40000)⟩, ⟨14, true, (271119/500000)⟩, ⟨45, true, (63659/125000)⟩, ⟨37, true, (91507/250000)⟩, ⟨35, true, (618751/1000000)⟩, ⟨27, true, (30511/100000)⟩, ⟨25, true, (223673/500000)⟩, ⟨24, false, (334749/500000)⟩, ⟨234, true, (138613/1000000)⟩, ⟨38, true, (49993/250000)⟩, ⟨28, true, (2929/15625)⟩, ⟨168, true, (243757/1000000)⟩, ⟨347, true, (69549/500000)⟩, ⟨369, true, (59307/500000)⟩, ⟨468, true, (7367/40000)⟩, ⟨678, true, (40239/250000)⟩, ⟨167, true, (4014/15625)⟩, ⟨17, true, (178119/500000)⟩, ⟨268, true, (40859/250000)⟩, ⟨346, true, (3653/15625)⟩, ⟨246, true, (5041/31250)⟩, ⟨56, true, (124673/500000)⟩, ⟨36, true, (64001/500000)⟩, ⟨457, true, (100271/1000000)⟩, ⟨16, true, (165793/1000000)⟩, ⟨149, true, (13459/125000)⟩, ⟨139, true, (137957/1000000)⟩, ⟨129, true, (13337/125000)⟩, ⟨57, true, (316001/1000000)⟩, ⟨235, true, (3803/15625)⟩, ⟨126, true, (47687/500000)⟩, ⟨26, true, (21/200)⟩, ⟨249, true, (8837/12500)⟩, ⟨124, true, (8837/12500)⟩, ⟨58, true, (5931/8000)⟩, ⟨237, true, (14487/100000)⟩, ⟨367, false, (73753/250000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨78, false, (403517/1000000)⟩, ⟨567, true, (5661/40000)⟩, ⟨157, true, (19963/100000)⟩, ⟨378, false, (52839/250000)⟩, ⟨17, false, (259113/500000)⟩, ⟨148, false, (349357284819/500000000000)⟩, ⟨456, false, (432935935791/1000000000000)⟩, ⟨145, false, (221466603189/500000000000)⟩, ⟨138, false, (645330360783/1000000000000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨25, false, (342914171359/500000000000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (292358907939/1000000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 40, 41, 42, 43, 48, 50, 52, 53, 54, 56, 58, 59, 60, 64, 65, 66, 67, 69, 70, 71, 73, 82, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 134, 135, 136] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 107, [55, 78, 30], ⟨568, true, (395481/1000000)⟩⟩, ⟨.polynomial 108, [16, 55], ⟨478, true, (23313/250000)⟩⟩, ⟨.polynomial 57, [17, 24], ⟨248, true, (25583/200000)⟩⟩, ⟨.polynomial 59, [20, 75], ⟨145, true, (39673/250000)⟩⟩, ⟨.polynomial 109, [3, 67], ⟨356, true, (241867/1000000)⟩⟩, ⟨.polynomial 61, [8, 17], ⟨368, true, (184903/1000000)⟩⟩, ⟨.polynomial 110, [63, 57], ⟨368, false, (297007/1000000)⟩⟩, ⟨.polynomial 63, [11], ⟨135, false, (667631/1000000)⟩⟩]
def state23 : List Endpoint := [⟨135, false, (667631/1000000)⟩, ⟨368, false, (297007/1000000)⟩, ⟨368, true, (184903/1000000)⟩, ⟨356, true, (241867/1000000)⟩, ⟨145, true, (39673/250000)⟩, ⟨248, true, (25583/200000)⟩, ⟨478, true, (23313/250000)⟩, ⟨568, true, (395481/1000000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,2,5), 6, 3,7, false⟩, [84, 100, 44, 54, 26, 58, 95], ⟨367, true, (148881/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [84, 4, 45, 46, 105, 50, 88], ⟨169, true, (10593/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,1, true⟩, [84, 96, 49, 47, 23, 2], ⟨156, false, (518271/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [85, 97, 50, 48, 54, 98, 67], ⟨567, true, (149327/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [84, 95, 44, 109, 111, 78, 54], ⟨279, false, (117101/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [27, 42, 107, 111, 29, 24], ⟨16, true, (98157/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [28, 43, 108, 112, 86, 73], ⟨146, false, (570867/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [85, 14, 109, 51, 85], ⟨56, false, (342281/1000000)⟩⟩]
def state24 : List Endpoint := [⟨56, false, (342281/1000000)⟩, ⟨146, false, (570867/1000000)⟩, ⟨16, true, (98157/500000)⟩, ⟨279, false, (117101/200000)⟩, ⟨567, true, (149327/1000000)⟩, ⟨156, false, (518271/1000000)⟩, ⟨169, true, (10593/100000)⟩, ⟨367, true, (148881/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [86, 15, 110, 52, 31, 101], ⟨468, true, (186631/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [87, 16, 111, 53, 86, 97], ⟨168, false, (23831/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [88, 96, 28, 61, 88], ⟨57, false, (195403/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,5, false⟩, [89, 97, 29, 62, 40, 84], ⟨257, false, (248917/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,8, false⟩, [90, 98, 30, 63, 45, 25], ⟨278, true, (203343/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [91, 99, 31, 64, 45, 24], ⟨378, true, (170161/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [91, 48, 116, 8, 123, 31, 115], ⟨236, true, (757/6250)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,2, false⟩, [77, 53, 117, 118, 43, 48], ⟨26, true, (113523/1000000)⟩⟩]
def state25 : List Endpoint := [⟨26, true, (113523/1000000)⟩, ⟨236, true, (757/6250)⟩, ⟨378, true, (170161/1000000)⟩, ⟨278, true, (203343/1000000)⟩, ⟨257, false, (248917/1000000)⟩, ⟨57, false, (195403/500000)⟩, ⟨168, false, (23831/62500)⟩, ⟨468, true, (186631/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,3, false⟩, [78, 54, 118, 119, 42, 48], ⟨36, true, (8153/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,1, true⟩, [79, 55, 119, 120, 57, 36], ⟨16, true, (197927/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [80, 56, 120, 121, 101, 113, 29], ⟨356, false, (182161/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [81, 57, 121, 122, 97, 29], ⟨568, false, (479289/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [95, 29, 73, 63, 34, 112, 107], ⟨569, true, (130273/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [95, 29, 120, 64, 77, 71], ⟨126, true, (19707/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [94, 68, 117, 57, 38, 77, 36], ⟨279, true, (219457/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [95, 69, 118, 58, 59, 31, 2], ⟨679, true, (220113/1000000)⟩⟩]
def state26 : List Endpoint := [⟨679, true, (220113/1000000)⟩, ⟨279, true, (219457/500000)⟩, ⟨126, true, (19707/200000)⟩, ⟨569, true, (130273/500000)⟩, ⟨568, false, (479289/1000000)⟩, ⟨356, false, (182161/500000)⟩, ⟨16, true, (197927/1000000)⟩, ⟨36, true, (8153/62500)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨679, true, (220113/1000000)⟩, ⟨279, true, (219457/500000)⟩, ⟨126, true, (19707/200000)⟩, ⟨569, true, (130273/500000)⟩, ⟨568, false, (479289/1000000)⟩, ⟨356, false, (182161/500000)⟩, ⟨16, true, (197927/1000000)⟩, ⟨36, true, (8153/62500)⟩, ⟨26, true, (113523/1000000)⟩, ⟨236, true, (757/6250)⟩, ⟨378, true, (170161/1000000)⟩, ⟨278, true, (203343/1000000)⟩, ⟨257, false, (248917/1000000)⟩, ⟨57, false, (195403/500000)⟩, ⟨168, false, (23831/62500)⟩, ⟨468, true, (186631/1000000)⟩, ⟨56, false, (342281/1000000)⟩, ⟨146, false, (570867/1000000)⟩, ⟨279, false, (117101/200000)⟩, ⟨567, true, (149327/1000000)⟩, ⟨156, false, (518271/1000000)⟩, ⟨169, true, (10593/100000)⟩, ⟨367, true, (148881/1000000)⟩, ⟨135, false, (667631/1000000)⟩, ⟨368, false, (297007/1000000)⟩, ⟨368, true, (184903/1000000)⟩, ⟨356, true, (241867/1000000)⟩, ⟨145, true, (39673/250000)⟩, ⟨248, true, (25583/200000)⟩, ⟨478, true, (23313/250000)⟩, ⟨146, true, (27681/62500)⟩, ⟨358, true, (176919/500000)⟩, ⟨258, true, (218323/500000)⟩, ⟨469, false, (587601/1000000)⟩, ⟨239, true, (329177/1000000)⟩, ⟨78, true, (86739/250000)⟩, ⟨15, false, (121213/200000)⟩, ⟨14, true, (271119/500000)⟩, ⟨35, true, (618751/1000000)⟩, ⟨234, true, (138613/1000000)⟩, ⟨38, true, (49993/250000)⟩, ⟨28, true, (2929/15625)⟩, ⟨168, true, (243757/1000000)⟩, ⟨678, true, (40239/250000)⟩, ⟨167, true, (4014/15625)⟩, ⟨268, true, (40859/250000)⟩, ⟨346, true, (3653/15625)⟩, ⟨246, true, (5041/31250)⟩, ⟨56, true, (124673/500000)⟩, ⟨457, true, (100271/1000000)⟩, ⟨149, true, (13459/125000)⟩, ⟨235, true, (3803/15625)⟩, ⟨124, true, (8837/12500)⟩, ⟨58, true, (5931/8000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨157, true, (19963/100000)⟩, ⟨378, false, (52839/250000)⟩, ⟨17, false, (259113/500000)⟩, ⟨456, false, (432935935791/1000000000000)⟩, ⟨145, false, (221466603189/500000000000)⟩, ⟨138, false, (645330360783/1000000000000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 33, 35, 37, 39, 40, 42, 45, 48, 51, 55, 56, 57, 58, 62, 63, 65, 66, 67, 68, 70, 72, 76, 80, 81, 84, 85, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 132, 133] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [62, 74, 10, 81, 38, 53], ⟨57, true, (318333/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [63, 75, 11, 82, 41, 70], ⟨78, false, (98771/250000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,4, true⟩, [64, 76, 12, 83, 41, 69, 30], ⟨247, false, (231291/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [65, 77, 13, 84, 54, 35], ⟨257, true, (159161/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,6, true⟩, [66, 78, 14, 85, 13, 90, 49], ⟨267, true, (58033/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,8, false⟩, [64, 24, 82, 54, 88, 36, 30], ⟨378, true, (42579/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 5,1, true⟩, [65, 25, 83, 55, 66, 26], ⟨157, false, (76191/200000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,4, false⟩, [24, 51, 84, 85, 59, 54], ⟨247, true, (2829/20000)⟩⟩]
def state27 : List Endpoint := [⟨247, true, (2829/20000)⟩, ⟨157, false, (76191/200000)⟩, ⟨378, true, (42579/250000)⟩, ⟨267, true, (58033/500000)⟩, ⟨257, true, (159161/1000000)⟩, ⟨247, false, (231291/1000000)⟩, ⟨78, false, (98771/250000)⟩, ⟨57, true, (318333/1000000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [41, 8, 84, 85, 47, 17, 42], ⟨237, true, (80301/500000)⟩⟩, ⟨.polynomial 65, [4, 86], ⟨124, true, (178979/250000)⟩⟩, ⟨.polynomial 66, [5, 87], ⟨249, true, (178979/250000)⟩⟩, ⟨.polynomial 67, [19, 103, 58], ⟨24, true, (73567/200000)⟩⟩, ⟨.polynomial 68, [20, 101, 7], ⟨27, true, (322589/1000000)⟩⟩, ⟨.polynomial 111, [20, 105, 59], ⟨34, true, (11431/25000)⟩⟩, ⟨.polynomial 112, [21, 62, 40], ⟨35, true, (621661/1000000)⟩⟩, ⟨.polynomial 69, [22, 21, 95], ⟨13, true, (3371/8000)⟩⟩]
def state28 : List Endpoint := [⟨13, true, (3371/8000)⟩, ⟨35, true, (621661/1000000)⟩, ⟨34, true, (11431/25000)⟩, ⟨27, true, (322589/1000000)⟩, ⟨24, true, (73567/200000)⟩, ⟨249, true, (178979/250000)⟩, ⟨124, true, (178979/250000)⟩, ⟨237, true, (80301/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 113, [108, 104, 31], ⟨48, true, (372631/1000000)⟩⟩, ⟨.polynomial 114, [16, 52, 91], ⟨58, true, (758289/1000000)⟩⟩, ⟨.polynomial 115, [24, 106, 60], ⟨18, true, (133671/250000)⟩⟩, ⟨.polynomial 70, [17, 108, 107], ⟨678, false, (52271/250000)⟩⟩, ⟨.polynomial 71, [29, 22, 100], ⟨123, true, (62531/200000)⟩⟩, ⟨.polynomial 72, [17, 32, 95], ⟨258, true, (28469/62500)⟩⟩, ⟨.polynomial 73, [108, 107, 25], ⟨259, true, (223273/500000)⟩⟩, ⟨.polynomial 3, [104, 17, 97], ⟨358, true, (89079/250000)⟩⟩]
def state29 : List Endpoint := [⟨358, true, (89079/250000)⟩, ⟨259, true, (223273/500000)⟩, ⟨258, true, (28469/62500)⟩, ⟨123, true, (62531/200000)⟩, ⟨678, false, (52271/250000)⟩, ⟨18, true, (133671/250000)⟩, ⟨58, true, (758289/1000000)⟩, ⟨48, true, (372631/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 74, [73, 101, 43], ⟨456, true, (171299/500000)⟩⟩, ⟨.polynomial 75, [44, 99, 68], ⟨568, true, (403283/1000000)⟩⟩, ⟨.polynomial 116, [18, 111, 15, 21, 44], ⟨246, true, (32877/200000)⟩⟩, ⟨.polynomial 6, [6, 3, 114, 109, 88], ⟨235, true, (253419/1000000)⟩⟩, ⟨.polynomial 80, [110, 53, 4, 108, 33], ⟨138, true, (375471/1000000)⟩⟩, ⟨.polynomial 117, [19, 106, 2, 107, 46], ⟨247, true, (143409/1000000)⟩⟩, ⟨.polynomial 118, [0, 80, 19, 108, 96], ⟨479, true, (18827/200000)⟩⟩, ⟨.polynomial 9, [16, 105, 13, 112, 93], ⟨57, true, (322973/1000000)⟩⟩]
def state30 : List Endpoint := [⟨57, true, (322973/1000000)⟩, ⟨479, true, (18827/200000)⟩, ⟨247, true, (143409/1000000)⟩, ⟨138, true, (375471/1000000)⟩, ⟨235, true, (253419/1000000)⟩, ⟨246, true, (32877/200000)⟩, ⟨568, true, (403283/1000000)⟩, ⟨456, true, (171299/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨57, true, (322973/1000000)⟩, ⟨479, true, (18827/200000)⟩, ⟨138, true, (375471/1000000)⟩, ⟨235, true, (253419/1000000)⟩, ⟨568, true, (403283/1000000)⟩, ⟨456, true, (171299/500000)⟩, ⟨358, true, (89079/250000)⟩, ⟨259, true, (223273/500000)⟩, ⟨258, true, (28469/62500)⟩, ⟨678, false, (52271/250000)⟩, ⟨18, true, (133671/250000)⟩, ⟨58, true, (758289/1000000)⟩, ⟨48, true, (372631/1000000)⟩, ⟨13, true, (3371/8000)⟩, ⟨35, true, (621661/1000000)⟩, ⟨34, true, (11431/25000)⟩, ⟨27, true, (322589/1000000)⟩, ⟨24, true, (73567/200000)⟩, ⟨124, true, (178979/250000)⟩, ⟨237, true, (80301/500000)⟩, ⟨157, false, (76191/200000)⟩, ⟨267, true, (58033/500000)⟩, ⟨247, false, (231291/1000000)⟩, ⟨78, false, (98771/250000)⟩, ⟨279, true, (219457/500000)⟩, ⟨569, true, (130273/500000)⟩, ⟨568, false, (479289/1000000)⟩, ⟨356, false, (182161/500000)⟩, ⟨236, true, (757/6250)⟩, ⟨257, false, (248917/1000000)⟩, ⟨57, false, (195403/500000)⟩, ⟨168, false, (23831/62500)⟩, ⟨56, false, (342281/1000000)⟩, ⟨169, true, (10593/100000)⟩, ⟨367, true, (148881/1000000)⟩, ⟨135, false, (667631/1000000)⟩, ⟨368, false, (297007/1000000)⟩, ⟨368, true, (184903/1000000)⟩, ⟨356, true, (241867/1000000)⟩, ⟨145, true, (39673/250000)⟩, ⟨478, true, (23313/250000)⟩, ⟨146, true, (27681/62500)⟩, ⟨78, true, (86739/250000)⟩, ⟨15, false, (121213/200000)⟩, ⟨14, true, (271119/500000)⟩, ⟨28, true, (2929/15625)⟩, ⟨168, true, (243757/1000000)⟩, ⟨167, true, (4014/15625)⟩, ⟨268, true, (40859/250000)⟩, ⟨149, true, (13459/125000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨157, true, (19963/100000)⟩, ⟨378, false, (52839/250000)⟩, ⟨17, false, (259113/500000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 25, 27, 29, 30, 33, 35, 36, 37, 41, 44, 45, 46, 48, 53, 54, 55, 56, 57, 58, 59, 61, 62, 67, 68, 69, 73, 74, 76, 77, 82, 86, 87, 88, 89, 90, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 10, [3, 67, 8, 73, 55], ⟨257, true, (165921/1000000)⟩⟩, ⟨.polynomial 119, [39, 68, 74, 5, 56], ⟨567, true, (30199/200000)⟩⟩, ⟨.polynomial 12, [87, 51, 84, 20, 66], ⟨129, true, (54381/500000)⟩⟩, ⟨.polynomial 13, [16, 71, 85, 77, 46], ⟨139, true, (150681/1000000)⟩⟩, ⟨.polynomial 82, [80, 72, 0, 43, 39], ⟨149, true, (56707/500000)⟩⟩, ⟨.polynomial 120, [86, 53, 85, 26, 14], ⟨26, true, (124321/1000000)⟩⟩, ⟨.polynomial 121, [87, 43, 86, 40, 15], ⟨36, true, (74233/500000)⟩⟩, ⟨.polynomial 84, [91, 11, 87, 12, 39], ⟨468, true, (10133/50000)⟩⟩]
def state31 : List Endpoint := [⟨468, true, (10133/50000)⟩, ⟨36, true, (74233/500000)⟩, ⟨26, true, (124321/1000000)⟩, ⟨149, true, (56707/500000)⟩, ⟨139, true, (150681/1000000)⟩, ⟨129, true, (54381/500000)⟩, ⟨567, true, (30199/200000)⟩, ⟨257, true, (165921/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 85, [89, 54, 88, 55, 17], ⟨16, true, (222689/1000000)⟩⟩, ⟨.polynomial 122, [37, 13, 87, 46, 36], ⟨268, true, (22659/125000)⟩⟩, ⟨.polynomial 123, [31, 2, 0, 79, 19], ⟨246, true, (193129/1000000)⟩⟩, ⟨.polynomial 124, [83, 3, 48, 52, 42], ⟨346, true, (66051/250000)⟩⟩, ⟨.polynomial 14, [28, 79, 54, 11, 42], ⟨278, true, (22407/100000)⟩⟩, ⟨.polynomial 125, [43, 66, 55, 86, 80], ⟨37, false, (67651/125000)⟩⟩, ⟨.polynomial 126, [33, 81, 1, 87, 67], ⟨257, true, (169261/1000000)⟩⟩, ⟨.polynomial 86, [36, 16, 39, 84, 37], ⟨679, true, (223721/1000000)⟩⟩]
def state32 : List Endpoint := [⟨679, true, (223721/1000000)⟩, ⟨257, true, (169261/1000000)⟩, ⟨37, false, (67651/125000)⟩, ⟨278, true, (22407/100000)⟩, ⟨346, true, (66051/250000)⟩, ⟨246, true, (193129/1000000)⟩, ⟨268, true, (22659/125000)⟩, ⟨16, true, (222689/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 87, [85, 83, 56, 14, 25], ⟨457, true, (10871/100000)⟩⟩, ⟨.polynomial 16, [62, 23, 28, 96, 74], ⟨38, true, (216041/1000000)⟩⟩, ⟨.polynomial 17, [97, 58, 5, 93, 71], ⟨248, true, (69813/500000)⟩⟩, ⟨.polynomial 88, [4, 31, 86, 36, 27, 102, 84], ⟨278, true, (28087/125000)⟩⟩, ⟨.polynomial 19, [93, 32, 87, 35, 26, 103, 85], ⟨378, true, (177507/1000000)⟩⟩, ⟨.polynomial 19, [94, 33, 88, 36, 27, 104, 74], ⟨45, true, (521941/1000000)⟩⟩, ⟨.polynomial 127, [55, 0, 47, 66, 90, 106, 85], ⟨156, true, (263081/1000000)⟩⟩, ⟨.polynomial 20, [96, 103, 90, 16, 29, 104, 76], ⟨56, true, (263033/1000000)⟩⟩]
def state33 : List Endpoint := [⟨56, true, (263033/1000000)⟩, ⟨156, true, (263081/1000000)⟩, ⟨45, true, (521941/1000000)⟩, ⟨378, true, (177507/1000000)⟩, ⟨278, true, (28087/125000)⟩, ⟨248, true, (69813/500000)⟩, ⟨38, true, (216041/1000000)⟩, ⟨457, true, (10871/100000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 21, [98, 104, 1, 6, 96, 35, 85], ⟨356, true, (127439/500000)⟩⟩, ⟨.polynomial 92, [99, 67, 77, 7, 98, 35, 87], ⟨137, true, (86473/250000)⟩⟩, ⟨.polynomial 93, [98, 68, 73, 8, 0, 106, 87], ⟨367, true, (170307/1000000)⟩⟩, ⟨.polynomial 128, [25, 39, 96, 38, 10, 107, 50], ⟨456, true, (346499/1000000)⟩⟩, ⟨.polynomial 129, [72, 105, 23, 22, 110, 17, 91], ⟨126, true, (26437/250000)⟩⟩, ⟨.polynomial 130, [68, 106, 70, 36, 1, 26, 87], ⟨156, true, (297201/1000000)⟩⟩, ⟨.polynomial 24, [74, 103, 100, 44, 113, 104, 86], ⟨17, true, (182829/500000)⟩⟩, ⟨.polynomial 27, [72, 104, 100, 105, 101, 6, 87], ⟨167, true, (266821/1000000)⟩⟩]
def state34 : List Endpoint := [⟨167, true, (266821/1000000)⟩, ⟨17, true, (182829/500000)⟩, ⟨156, true, (297201/1000000)⟩, ⟨126, true, (26437/250000)⟩, ⟨456, true, (346499/1000000)⟩, ⟨367, true, (170307/1000000)⟩, ⟨137, true, (86473/250000)⟩, ⟨356, true, (127439/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨167, true, (266821/1000000)⟩, ⟨17, true, (182829/500000)⟩, ⟨156, true, (297201/1000000)⟩, ⟨126, true, (26437/250000)⟩, ⟨367, true, (170307/1000000)⟩, ⟨356, true, (127439/500000)⟩, ⟨56, true, (263033/1000000)⟩, ⟨378, true, (177507/1000000)⟩, ⟨278, true, (28087/125000)⟩, ⟨248, true, (69813/500000)⟩, ⟨38, true, (216041/1000000)⟩, ⟨457, true, (10871/100000)⟩, ⟨679, true, (223721/1000000)⟩, ⟨257, true, (169261/1000000)⟩, ⟨37, false, (67651/125000)⟩, ⟨346, true, (66051/250000)⟩, ⟨246, true, (193129/1000000)⟩, ⟨16, true, (222689/1000000)⟩, ⟨468, true, (10133/50000)⟩, ⟨36, true, (74233/500000)⟩, ⟨26, true, (124321/1000000)⟩, ⟨149, true, (56707/500000)⟩, ⟨139, true, (150681/1000000)⟩, ⟨129, true, (54381/500000)⟩, ⟨567, true, (30199/200000)⟩, ⟨57, true, (322973/1000000)⟩, ⟨479, true, (18827/200000)⟩, ⟨138, true, (375471/1000000)⟩, ⟨568, true, (403283/1000000)⟩, ⟨358, true, (89079/250000)⟩, ⟨259, true, (223273/500000)⟩, ⟨258, true, (28469/62500)⟩, ⟨678, false, (52271/250000)⟩, ⟨157, false, (76191/200000)⟩, ⟨267, true, (58033/500000)⟩, ⟨247, false, (231291/1000000)⟩, ⟨78, false, (98771/250000)⟩, ⟨568, false, (479289/1000000)⟩, ⟨356, false, (182161/500000)⟩, ⟨236, true, (757/6250)⟩, ⟨257, false, (248917/1000000)⟩, ⟨57, false, (195403/500000)⟩, ⟨168, false, (23831/62500)⟩, ⟨368, false, (297007/1000000)⟩, ⟨368, true, (184903/1000000)⟩, ⟨478, true, (23313/250000)⟩, ⟨146, true, (27681/62500)⟩, ⟨78, true, (86739/250000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨378, false, (52839/250000)⟩, ⟨17, false, (259113/500000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 5, 7, 8, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 36, 38, 39, 40, 41, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 68, 69, 72, 73, 74, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112, 113, 114, 115, 116, 118] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 28, [65, 29, 45, 5, 18, 69, 53], ⟨678, true, (86357/500000)⟩⟩, ⟨.polynomial 28, [33, 54, 66, 30, 19, 70, 6], ⟨478, false, (77919/500000)⟩⟩, ⟨.polynomial 131, [71, 20, 65, 17, 31, 67, 52], ⟨456, true, (90553/250000)⟩⟩, ⟨.polynomial 95, [76, 29, 75, 14, 33, 68, 38], ⟨569, true, (130557/500000)⟩⟩, ⟨.polynomial 96, [9, 49, 48, 15, 33, 69, 41], ⟨347, true, (160667/1000000)⟩⟩, ⟨.polynomial 34, [73, 50, 49, 71, 32, 70, 53], ⟨168, true, (287371/1000000)⟩⟩, ⟨.polynomial 34, [48, 54, 74, 51, 50, 72, 71], ⟨138, false, (589101/1000000)⟩⟩, ⟨.polynomial 97, [87, 35, 81, 13, 17, 80, 45], ⟨28, true, (112619/500000)⟩⟩]
def state35 : List Endpoint := [⟨28, true, (112619/500000)⟩, ⟨138, false, (589101/1000000)⟩, ⟨168, true, (287371/1000000)⟩, ⟨347, true, (160667/1000000)⟩, ⟨569, true, (130557/500000)⟩, ⟨456, true, (90553/250000)⟩, ⟨478, false, (77919/500000)⟩, ⟨678, true, (86357/500000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 98, [88, 71, 82, 33, 0, 77, 48], ⟨38, true, (14973/62500)⟩⟩, ⟨.polynomial 99, [80, 12, 18, 77, 83, 55, 51], ⟨234, true, (2623/15625)⟩⟩, ⟨.polynomial 132, [39, 13, 41, 78, 84, 12, 52], ⟨235, true, (35301/125000)⟩⟩, ⟨.polynomial 37, [31, 90, 27], ⟨24, true, (8209/20000)⟩⟩, ⟨.polynomial 101, [32, 88, 46], ⟨27, true, (333387/1000000)⟩⟩, ⟨.polynomial 102, [32, 19, 18], ⟨35, true, (666377/1000000)⟩⟩, ⟨.polynomial 133, [28, 55, 83], ⟨35, false, (419507/500000)⟩⟩, ⟨.polynomial 40, [34, 91, 19], ⟨37, true, (411773/1000000)⟩⟩]
def state36 : List Endpoint := [⟨37, true, (411773/1000000)⟩, ⟨35, false, (419507/500000)⟩, ⟨35, true, (666377/1000000)⟩, ⟨27, true, (333387/1000000)⟩, ⟨24, true, (8209/20000)⟩, ⟨235, true, (35301/125000)⟩, ⟨234, true, (2623/15625)⟩, ⟨38, true, (14973/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 41, [94, 41, 27], ⟨45, true, (524683/1000000)⟩⟩, ⟨.polynomial 43, [95, 18, 83], ⟨14, true, (275829/500000)⟩⟩, ⟨.polynomial 44, [97, 93, 36], ⟨48, true, (19433/50000)⟩⟩, ⟨.polynomial 103, [97, 55, 17], ⟨48, false, (228961/500000)⟩⟩, ⟨.polynomial 104, [45, 71, 53], ⟨15, false, (36013/62500)⟩⟩, ⟨.polynomial 45, [27, 80, 96], ⟨568, false, (474729/1000000)⟩⟩, ⟨.polynomial 46, [47, 69, 85], ⟨58, true, (762929/1000000)⟩⟩, ⟨.polynomial 47, [40, 98, 17], ⟨18, true, (30153/50000)⟩⟩]
def state37 : List Endpoint := [⟨18, true, (30153/50000)⟩, ⟨58, true, (762929/1000000)⟩, ⟨568, false, (474729/1000000)⟩, ⟨15, false, (36013/62500)⟩, ⟨48, false, (228961/500000)⟩, ⟨48, true, (19433/50000)⟩, ⟨14, true, (275829/500000)⟩, ⟨45, true, (524683/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 48, [100, 99, 23], ⟨78, true, (179357/500000)⟩⟩, ⟨.polynomial 105, [64, 28, 93], ⟨123, true, (79967/250000)⟩⟩, ⟨.polynomial 134, [42, 29, 72], ⟨124, true, (741773/1000000)⟩⟩, ⟨.polynomial 106, [43, 82, 99], ⟨469, false, (69473/125000)⟩⟩, ⟨.polynomial 51, [101, 100, 24], ⟨259, true, (223557/500000)⟩⟩, ⟨.polynomial 52, [42, 37, 92], ⟨258, true, (486957/1000000)⟩⟩, ⟨.polynomial 53, [25, 99, 41], ⟨345, true, (362377/1000000)⟩⟩, ⟨.polynomial 53, [84, 26, 100], ⟨457, false, (184933/1000000)⟩⟩]
def state38 : List Endpoint := [⟨457, false, (184933/1000000)⟩, ⟨345, true, (362377/1000000)⟩, ⟨258, true, (486957/1000000)⟩, ⟨259, true, (223557/500000)⟩, ⟨469, false, (69473/125000)⟩, ⟨124, true, (741773/1000000)⟩, ⟨123, true, (79967/250000)⟩, ⟨78, true, (179357/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨457, false, (184933/1000000)⟩, ⟨345, true, (362377/1000000)⟩, ⟨258, true, (486957/1000000)⟩, ⟨259, true, (223557/500000)⟩, ⟨469, false, (69473/125000)⟩, ⟨124, true, (741773/1000000)⟩, ⟨123, true, (79967/250000)⟩, ⟨78, true, (179357/500000)⟩, ⟨18, true, (30153/50000)⟩, ⟨58, true, (762929/1000000)⟩, ⟨568, false, (474729/1000000)⟩, ⟨15, false, (36013/62500)⟩, ⟨48, false, (228961/500000)⟩, ⟨48, true, (19433/50000)⟩, ⟨14, true, (275829/500000)⟩, ⟨45, true, (524683/1000000)⟩, ⟨37, true, (411773/1000000)⟩, ⟨35, false, (419507/500000)⟩, ⟨35, true, (666377/1000000)⟩, ⟨27, true, (333387/1000000)⟩, ⟨24, true, (8209/20000)⟩, ⟨235, true, (35301/125000)⟩, ⟨234, true, (2623/15625)⟩, ⟨38, true, (14973/62500)⟩, ⟨138, false, (589101/1000000)⟩, ⟨168, true, (287371/1000000)⟩, ⟨347, true, (160667/1000000)⟩, ⟨456, true, (90553/250000)⟩, ⟨478, false, (77919/500000)⟩, ⟨678, true, (86357/500000)⟩, ⟨167, true, (266821/1000000)⟩, ⟨126, true, (26437/250000)⟩, ⟨367, true, (170307/1000000)⟩, ⟨356, true, (127439/500000)⟩, ⟨56, true, (263033/1000000)⟩, ⟨378, true, (177507/1000000)⟩, ⟨457, true, (10871/100000)⟩, ⟨679, true, (223721/1000000)⟩, ⟨246, true, (193129/1000000)⟩, ⟨468, true, (10133/50000)⟩, ⟨36, true, (74233/500000)⟩, ⟨149, true, (56707/500000)⟩, ⟨139, true, (150681/1000000)⟩, ⟨129, true, (54381/500000)⟩, ⟨567, true, (30199/200000)⟩, ⟨57, true, (322973/1000000)⟩, ⟨479, true, (18827/200000)⟩, ⟨358, true, (89079/250000)⟩, ⟨78, false, (98771/250000)⟩, ⟨168, false, (23831/62500)⟩, ⟨368, false, (297007/1000000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨378, false, (52839/250000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 35, 36, 37, 38, 39, 43, 44, 48, 50, 51, 53, 54, 55, 56, 57, 58, 61, 68, 74, 75, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 112] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 135, [72, 47, 24], ⟨158, true, (163903/500000)⟩⟩, ⟨.polynomial 54, [72, 36, 66], ⟨358, true, (363507/1000000)⟩⟩, ⟨.polynomial 54, [73, 56, 37], ⟨578, false, (126849/1000000)⟩⟩, ⟨.polynomial 136, [73, 53, 52], ⟨138, false, (585303/1000000)⟩⟩, ⟨.polynomial 137, [4, 32, 69], ⟨458, false, (247771/1000000)⟩⟩, ⟨.polynomial 55, [73, 72, 35], ⟨146, true, (452821/1000000)⟩⟩, ⟨.polynomial 138, [0, 45, 55], ⟨148, true, (54837/200000)⟩⟩, ⟨.polynomial 56, [74, 53, 44], ⟨469, true, (51357/125000)⟩⟩]
def state39 : List Endpoint := [⟨469, true, (51357/125000)⟩, ⟨148, true, (54837/200000)⟩, ⟨146, true, (452821/1000000)⟩, ⟨458, false, (247771/1000000)⟩, ⟨138, false, (585303/1000000)⟩, ⟨578, false, (126849/1000000)⟩, ⟨358, true, (363507/1000000)⟩, ⟨158, true, (163903/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 107, [52, 73, 37], ⟨568, true, (416709/1000000)⟩⟩, ⟨.polynomial 108, [22, 57], ⟨478, true, (20797/200000)⟩⟩, ⟨.polynomial 139, [11, 64], ⟨458, true, (95427/1000000)⟩⟩, ⟨.polynomial 140, [31, 23], ⟨28, true, (226721/1000000)⟩⟩, ⟨.polynomial 59, [27, 74], ⟨145, true, (81747/500000)⟩⟩, ⟨.polynomial 61, [11, 23], ⟨368, true, (194819/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 1,9, true⟩, [31, 47, 48, 54, 92, 56, 80], ⟨169, true, (111083/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [27, 54, 91, 94, 29, 23], ⟨16, true, (234513/1000000)⟩⟩]
def state40 : List Endpoint := [⟨16, true, (234513/1000000)⟩, ⟨169, true, (111083/1000000)⟩, ⟨368, true, (194819/1000000)⟩, ⟨145, true, (81747/500000)⟩, ⟨28, true, (226721/1000000)⟩, ⟨458, true, (95427/1000000)⟩, ⟨478, true, (20797/200000)⟩, ⟨568, true, (416709/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [28, 55, 92, 95, 79, 11], ⟨456, false, (2621/6250)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,8, false⟩, [29, 56, 93, 96, 77, 10], ⟨168, false, (362497/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,5, false⟩, [79, 9, 94, 52, 79], ⟨56, false, (321053/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 4,8, true⟩, [80, 10, 95, 53, 32, 8], ⟨468, true, (205633/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 0,5, false⟩, [81, 85, 27, 65, 81], ⟨57, false, (47381/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,8, false⟩, [82, 86, 28, 66, 9, 23], ⟨278, true, (235643/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 3,8, false⟩, [83, 87, 29, 67, 45, 20], ⟨378, true, (5743/31250)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [83, 48, 99, 7, 103, 29, 98], ⟨236, true, (1537/12500)⟩⟩]
def state41 : List Endpoint := [⟨236, true, (1537/12500)⟩, ⟨378, true, (5743/31250)⟩, ⟨278, true, (235643/1000000)⟩, ⟨57, false, (47381/125000)⟩, ⟨468, true, (205633/1000000)⟩, ⟨56, false, (321053/1000000)⟩, ⟨168, false, (362497/1000000)⟩, ⟨456, false, (2621/6250)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,2, false⟩, [72, 53, 100, 101, 43, 12], ⟨26, true, (26369/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,3, false⟩, [73, 54, 101, 102, 41, 48], ⟨36, true, (153321/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [74, 55, 102, 103, 43, 97, 24], ⟨356, false, (4207/12500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [75, 56, 103, 104, 88, 24], ⟨568, false, (469511/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [86, 22, 59, 66, 31, 97, 94], ⟨569, true, (34629/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [86, 21, 102, 67, 34, 72], ⟨126, true, (106887/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [85, 66, 101, 56, 6, 68, 104], ⟨267, true, (15207/125000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,5, true⟩, [85, 96, 8, 102, 49, 40], ⟨57, true, (13381/40000)⟩⟩]
def state42 : List Endpoint := [⟨57, true, (13381/40000)⟩, ⟨267, true, (15207/125000)⟩, ⟨126, true, (106887/1000000)⟩, ⟨569, true, (34629/125000)⟩, ⟨568, false, (469511/1000000)⟩, ⟨356, false, (4207/12500)⟩, ⟨36, true, (153321/1000000)⟩, ⟨26, true, (26369/200000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨57, true, (13381/40000)⟩, ⟨267, true, (15207/125000)⟩, ⟨126, true, (106887/1000000)⟩, ⟨569, true, (34629/125000)⟩, ⟨568, false, (469511/1000000)⟩, ⟨356, false, (4207/12500)⟩, ⟨36, true, (153321/1000000)⟩, ⟨26, true, (26369/200000)⟩, ⟨236, true, (1537/12500)⟩, ⟨378, true, (5743/31250)⟩, ⟨278, true, (235643/1000000)⟩, ⟨57, false, (47381/125000)⟩, ⟨468, true, (205633/1000000)⟩, ⟨56, false, (321053/1000000)⟩, ⟨168, false, (362497/1000000)⟩, ⟨456, false, (2621/6250)⟩, ⟨16, true, (234513/1000000)⟩, ⟨169, true, (111083/1000000)⟩, ⟨368, true, (194819/1000000)⟩, ⟨145, true, (81747/500000)⟩, ⟨28, true, (226721/1000000)⟩, ⟨478, true, (20797/200000)⟩, ⟨568, true, (416709/1000000)⟩, ⟨146, true, (452821/1000000)⟩, ⟨138, false, (585303/1000000)⟩, ⟨158, true, (163903/500000)⟩, ⟨258, true, (486957/1000000)⟩, ⟨469, false, (69473/125000)⟩, ⟨78, true, (179357/500000)⟩, ⟨15, false, (36013/62500)⟩, ⟨35, false, (419507/500000)⟩, ⟨235, true, (35301/125000)⟩, ⟨234, true, (2623/15625)⟩, ⟨38, true, (14973/62500)⟩, ⟨456, true, (90553/250000)⟩, ⟨678, true, (86357/500000)⟩, ⟨167, true, (266821/1000000)⟩, ⟨367, true, (170307/1000000)⟩, ⟨356, true, (127439/500000)⟩, ⟨56, true, (263033/1000000)⟩, ⟨457, true, (10871/100000)⟩, ⟨246, true, (193129/1000000)⟩, ⟨149, true, (56707/500000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨378, false, (52839/250000)⟩, ⟨358, false, (39735562281/100000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨14, false, (352113/500000)⟩, ⟨23, false, (65004725511/250000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 26, 28, 31, 34, 36, 39, 43, 49, 53, 54, 55, 59, 61, 62, 64, 65, 66, 68, 70, 73, 83, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 99, 102, 103, 104, 105, 106, 107, 108, 110, 111] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(3,8,5), 7, 0,6, true⟩, [46, 55, 9, 58, 6, 13, 63], ⟨67, false, (707/6250)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 0,8, true⟩, [47, 56, 10, 59, 34, 53], ⟨78, false, (385817/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 2,5, true⟩, [48, 57, 11, 60, 33, 28], ⟨257, true, (180067/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,1, false⟩, [49, 58, 12, 61, 62, 28], ⟨157, true, (207927/1000000)⟩⟩, ⟨.barycentric ⟨(3,8,5), 7, 5,6, false⟩, [50, 59, 13, 62, 42, 26], ⟨567, true, (157183/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,6, false⟩, [20, 0, 61, 45, 70, 44], ⟨67, true, (93189/1000000)⟩⟩, ⟨.polynomial 141, [13, 45, 67], ⟨25, true, (243939/500000)⟩⟩, ⟨.polynomial 68, [14, 1, 8], ⟨27, true, (34669/100000)⟩⟩]
def state43 : List Endpoint := [⟨27, true, (34669/100000)⟩, ⟨25, true, (243939/500000)⟩, ⟨67, true, (93189/1000000)⟩, ⟨567, true, (157183/1000000)⟩, ⟨157, true, (207927/1000000)⟩, ⟨257, true, (180067/1000000)⟩, ⟨78, false, (385817/1000000)⟩, ⟨67, false, (707/6250)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 69, [14, 24, 65], ⟨13, true, (240417/500000)⟩⟩, ⟨.polynomial 142, [15, 3, 46], ⟨37, true, (416817/1000000)⟩⟩, ⟨.polynomial 113, [75, 73, 22], ⟨48, true, (391633/1000000)⟩⟩, ⟨.polynomial 114, [11, 39, 66], ⟨58, true, (786239/1000000)⟩⟩, ⟨.polynomial 70, [6, 75, 47], ⟨78, true, (358903/1000000)⟩⟩, ⟨.polynomial 70, [11, 7, 76], ⟨678, false, (49907/250000)⟩⟩, ⟨.polynomial 71, [22, 16, 71], ⟨123, true, (322847/1000000)⟩⟩, ⟨.polynomial 143, [56, 17, 38], ⟨124, true, (752837/1000000)⟩⟩]
def state44 : List Endpoint := [⟨124, true, (752837/1000000)⟩, ⟨123, true, (322847/1000000)⟩, ⟨678, false, (49907/250000)⟩, ⟨78, true, (358903/1000000)⟩, ⟨58, true, (786239/1000000)⟩, ⟨48, true, (391633/1000000)⟩, ⟨37, true, (416817/1000000)⟩, ⟨13, true, (240417/500000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 72, [13, 26, 71], ⟨258, true, (50871/100000)⟩⟩, ⟨.polynomial 73, [78, 77, 20], ⟨259, true, (57879/125000)⟩⟩, ⟨.polynomial 3, [76, 27, 73], ⟨358, true, (23111/62500)⟩⟩, ⟨.polynomial 75, [14, 74, 54], ⟨568, true, (422897/1000000)⟩⟩, ⟨.polynomial 144, [13, 11, 74, 49, 50], ⟨12, true, (101027/1000000)⟩⟩, ⟨.polynomial 145, [11, 84, 54, 15, 19], ⟨36, true, (2474/15625)⟩⟩, ⟨.polynomial 77, [22, 85, 10, 16, 20], ⟨56, true, (270541/1000000)⟩⟩, ⟨.polynomial 6, [8, 4, 85, 82, 47], ⟨235, true, (146519/500000)⟩⟩]
def state45 : List Endpoint := [⟨235, true, (146519/500000)⟩, ⟨56, true, (270541/1000000)⟩, ⟨36, true, (2474/15625)⟩, ⟨12, true, (101027/1000000)⟩, ⟨568, true, (422897/1000000)⟩, ⟨358, true, (23111/62500)⟩, ⟨259, true, (57879/125000)⟩, ⟨258, true, (50871/100000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 80, [83, 42, 5, 81, 29], ⟨138, true, (426679/1000000)⟩⟩, ⟨.polynomial 10, [1, 80, 8, 83, 71], ⟨257, true, (93823/500000)⟩⟩, ⟨.polynomial 119, [64, 81, 84, 6, 72], ⟨567, true, (158631/1000000)⟩⟩, ⟨.polynomial 12, [6, 69, 91, 11, 80], ⟨129, true, (115689/1000000)⟩⟩, ⟨.polynomial 146, [6, 89, 5, 36, 33], ⟨26, true, (2228/15625)⟩⟩, ⟨.polynomial 147, [0, 85, 94, 30, 28], ⟨246, true, (217247/1000000)⟩⟩, ⟨.polynomial 148, [95, 3, 7, 86, 45], ⟨67, true, (3807/40000)⟩⟩, ⟨.polynomial 84, [96, 11, 94, 65, 44], ⟨468, true, (227423/1000000)⟩⟩]
def state46 : List Endpoint := [⟨468, true, (227423/1000000)⟩, ⟨67, true, (3807/40000)⟩, ⟨246, true, (217247/1000000)⟩, ⟨26, true, (2228/15625)⟩, ⟨129, true, (115689/1000000)⟩, ⟨567, true, (158631/1000000)⟩, ⟨257, true, (93823/500000)⟩, ⟨138, true, (426679/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨468, true, (227423/1000000)⟩, ⟨67, true, (3807/40000)⟩, ⟨246, true, (217247/1000000)⟩, ⟨129, true, (115689/1000000)⟩, ⟨567, true, (158631/1000000)⟩, ⟨257, true, (93823/500000)⟩, ⟨138, true, (426679/1000000)⟩, ⟨235, true, (146519/500000)⟩, ⟨568, true, (422897/1000000)⟩, ⟨358, true, (23111/62500)⟩, ⟨259, true, (57879/125000)⟩, ⟨124, true, (752837/1000000)⟩, ⟨123, true, (322847/1000000)⟩, ⟨678, false, (49907/250000)⟩, ⟨78, true, (358903/1000000)⟩, ⟨58, true, (786239/1000000)⟩, ⟨48, true, (391633/1000000)⟩, ⟨37, true, (416817/1000000)⟩, ⟨27, true, (34669/100000)⟩, ⟨157, true, (207927/1000000)⟩, ⟨78, false, (385817/1000000)⟩, ⟨267, true, (15207/125000)⟩, ⟨569, true, (34629/125000)⟩, ⟨568, false, (469511/1000000)⟩, ⟨236, true, (1537/12500)⟩, ⟨57, false, (47381/125000)⟩, ⟨56, false, (321053/1000000)⟩, ⟨168, false, (362497/1000000)⟩, ⟨456, false, (2621/6250)⟩, ⟨169, true, (111083/1000000)⟩, ⟨368, true, (194819/1000000)⟩, ⟨145, true, (81747/500000)⟩, ⟨28, true, (226721/1000000)⟩, ⟨478, true, (20797/200000)⟩, ⟨146, true, (452821/1000000)⟩, ⟨469, false, (69473/125000)⟩, ⟨234, true, (2623/15625)⟩, ⟨456, true, (90553/250000)⟩, ⟨678, true, (86357/500000)⟩, ⟨167, true, (266821/1000000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨378, false, (52839/250000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨578, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 4, 5, 6, 7, 8, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 28, 30, 33, 35, 36, 40, 43, 45, 46, 47, 49, 50, 51, 52, 53, 55, 59, 64, 66, 67, 68, 75, 76, 77, 79, 80, 81, 82, 83, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 149, [2, 29, 53, 34, 35], ⟨126, true, (119191/1000000)⟩⟩, ⟨.polynomial 150, [51, 39, 31, 40, 28], ⟨367, true, (187709/1000000)⟩⟩, ⟨.polynomial 151, [39, 31, 36, 24, 37], ⟨156, true, (37263/125000)⟩⟩, ⟨.polynomial 152, [52, 11, 3, 7, 31], ⟨678, true, (179811/1000000)⟩⟩, ⟨.polynomial 14, [22, 52, 18, 9, 29], ⟨278, true, (131367/500000)⟩⟩, ⟨.polynomial 125, [22, 53, 19, 56, 47], ⟨57, true, (341329/1000000)⟩⟩, ⟨.polynomial 125, [23, 54, 20, 57, 31], ⟨378, true, (47581/250000)⟩⟩, ⟨.polynomial 125, [32, 49, 21, 58, 55], ⟨37, false, (502539/1000000)⟩⟩]
def state47 : List Endpoint := [⟨37, false, (502539/1000000)⟩, ⟨378, true, (47581/250000)⟩, ⟨57, true, (341329/1000000)⟩, ⟨278, true, (131367/500000)⟩, ⟨678, true, (179811/1000000)⟩, ⟨156, true, (37263/125000)⟩, ⟨367, true, (187709/1000000)⟩, ⟨126, true, (119191/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 153, [29, 41, 3, 57, 21], ⟨247, true, (23221/125000)⟩⟩, ⟨.polynomial 154, [7, 42, 2, 58, 22], ⟨347, true, (93221/500000)⟩⟩, ⟨.polynomial 155, [61, 6, 8, 58, 52], ⟨567, true, (80857/500000)⟩⟩, ⟨.polynomial 87, [60, 59, 44, 0, 24], ⟨457, true, (127561/1000000)⟩⟩, ⟨.polynomial 16, [44, 21, 27, 67, 56], ⟨38, true, (7717/31250)⟩⟩, ⟨.polynomial 156, [20, 27, 22, 31, 68, 7, 5], ⟨258, true, (131887/250000)⟩⟩, ⟨.polynomial 21, [66, 70, 11, 1, 64, 29, 61], ⟨356, true, (56479/200000)⟩⟩, ⟨.polynomial 128, [4, 31, 64, 30, 3, 71, 35], ⟨456, true, (19221/50000)⟩⟩]
def state48 : List Endpoint := [⟨456, true, (19221/50000)⟩, ⟨356, true, (56479/200000)⟩, ⟨258, true, (131887/250000)⟩, ⟨38, true, (7717/31250)⟩, ⟨457, true, (127561/1000000)⟩, ⟨567, true, (80857/500000)⟩, ⟨347, true, (93221/500000)⟩, ⟨247, true, (23221/125000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 157, [68, 7, 35, 52, 67, 27, 62], ⟨137, true, (378653/1000000)⟩⟩, ⟨.polynomial 158, [30, 63, 66, 3, 50, 71, 17], ⟨257, false, (113191/500000)⟩⟩, ⟨.polynomial 130, [49, 71, 52, 28, 2, 21, 63], ⟨156, true, (79981/250000)⟩⟩, ⟨.polynomial 28, [68, 28, 52, 4, 19, 70, 62], ⟨678, true, (9679/50000)⟩⟩, ⟨.polynomial 28, [33, 63, 69, 29, 20, 71, 5], ⟨478, false, (56689/500000)⟩⟩, ⟨.polynomial 28, [34, 64, 70, 30, 21, 72, 54], ⟨356, false, (4811/15625)⟩⟩, ⟨.polynomial 159, [23, 28, 36, 72, 78, 5, 35], ⟨13, true, (273513/500000)⟩⟩, ⟨.polynomial 160, [79, 11, 38, 72, 49, 2, 46], ⟨47, true, (4139/40000)⟩⟩]
def state49 : List Endpoint := [⟨47, true, (4139/40000)⟩, ⟨13, true, (273513/500000)⟩, ⟨356, false, (4811/15625)⟩, ⟨478, false, (56689/500000)⟩, ⟨678, true, (9679/50000)⟩, ⟨156, true, (79981/250000)⟩, ⟨257, false, (113191/500000)⟩, ⟨137, true, (378653/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨47, true, (4139/40000)⟩, ⟨13, true, (273513/500000)⟩, ⟨356, false, (4811/15625)⟩, ⟨478, false, (56689/500000)⟩, ⟨678, true, (9679/50000)⟩, ⟨156, true, (79981/250000)⟩, ⟨257, false, (113191/500000)⟩, ⟨457, true, (127561/1000000)⟩, ⟨347, true, (93221/500000)⟩, ⟨37, false, (502539/1000000)⟩, ⟨126, true, (119191/1000000)⟩, ⟨468, true, (227423/1000000)⟩, ⟨138, true, (426679/1000000)⟩, ⟨235, true, (146519/500000)⟩, ⟨568, true, (422897/1000000)⟩, ⟨358, true, (23111/62500)⟩, ⟨123, true, (322847/1000000)⟩, ⟨157, true, (207927/1000000)⟩, ⟨236, true, (1537/12500)⟩, ⟨168, false, (362497/1000000)⟩, ⟨478, true, (20797/200000)⟩, ⟨347, false, (26441/125000)⟩, ⟨278, false, (31631/100000)⟩, ⟨18, false, (352113/500000)⟩, ⟨578, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 12, 14, 16, 23, 24, 30, 31, 32, 33, 36, 43, 48, 51, 57, 64, 65, 71, 72, 73, 74, 75, 78, 79, 80, 81] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 161, [13, 25, 28, 8, 18, 7, 2], ⟨247, true, (48941/250000)⟩⟩, ⟨.polynomial 162, [14, 21, 16, 0, 30, 8, 22], ⟨258, true, (135589/250000)⟩⟩, ⟨.polynomial 163, [18, 16, 14, 30, 31, 7, 4], ⟨128, true, (334463/500000)⟩⟩, ⟨.polynomial 164, [19, 27, 0, 30, 32, 20, 9], ⟨138, true, (30803/62500)⟩⟩, ⟨.polynomial 132, [19, 14, 2, 30, 33, 9, 23], ⟨235, true, (68561/200000)⟩⟩, ⟨.polynomial 165, [7, 27, 0, 9, 23, 29, 33], ⟨378, false, (26341/125000)⟩⟩, ⟨.polynomial 166, [7, 29, 2], ⟨38, true, (10489/31250)⟩⟩, ⟨.polynomial 167, [16, 0, 1], ⟨78, false, (377619/1000000)⟩⟩]
def state50 : List Endpoint := [⟨78, false, (377619/1000000)⟩, ⟨38, true, (10489/31250)⟩, ⟨378, false, (26341/125000)⟩, ⟨235, true, (68561/200000)⟩, ⟨138, true, (30803/62500)⟩, ⟨128, true, (334463/500000)⟩, ⟨258, true, (135589/250000)⟩, ⟨247, true, (48941/250000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨78, false, (377619/1000000)⟩, ⟨47, true, (4139/40000)⟩, ⟨478, false, (56689/500000)⟩, ⟨468, true, (227423/1000000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 8, 11, 19, 38, 39] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.polynomial 44, [5, 4, 3], ⟨48, true, (413423/1000000)⟩⟩, ⟨.polynomial 103, [0, 1, 3], ⟨47, false, (38787/500000)⟩⟩]
def state51 : List Endpoint := [⟨47, false, (38787/500000)⟩, ⟨48, true, (413423/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hkept13 := retain_endpoints hstate12 retainChecked13
  have hstate13 := replayWithCorners_sound hs hx hr hkept13 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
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
  have hkept43 := retain_endpoints hstate42 retainChecked43
  have hstate43 := replayWithCorners_sound hs hx hr hkept43 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hkept51 := retain_endpoints hstate50 retainChecked51
  have hstate51 := replayWithCorners_sound hs hx hr hkept51 checked51
  exact false_of_endpoints (index := areaIndex (0,4,7))
    (l := 3) (u := 0) (low := (4139/40000)) (high := (38787/500000))
    hstate51 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds true (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmpmp
