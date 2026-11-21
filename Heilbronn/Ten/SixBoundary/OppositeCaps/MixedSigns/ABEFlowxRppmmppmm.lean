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

/-! The scalar contradiction of the AB/EF route Rppmmppmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmppmm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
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
  have hf20 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb21 := (Bracket.fact (2,5,7) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb22 := (Bracket.fact (2,5,6) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨589, false, (321945349457/500000000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨125, false, (102832067061/125000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨48, false, (10901/15625)⟩, ⟨14, false, (352113/500000)⟩, ⟨45, false, (621470046881/1000000000000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨34, false, (101961601337/125000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨349, true, (205485720581/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (177237533991/1000000000000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨345, true, (66549/500000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (66847060261/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨28, true, (71071582719/500000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨24, true, (4610126773/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (321945349457/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((321945349457/500000000000))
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
    cap_seed hs (2,5,1) true (102832067061/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((102832067061/125000000000))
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
    cap_seed hs (2,3,9) true (269643/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((269643/500000))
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
    cap_seed hs (2,3,4) true (116877027993/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((116877027993/250000000000))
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
    cap_seed hs (0,4,8) false (10901/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((10901/15625))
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
    cap_seed hs (0,3,4) true (101961601337/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((101961601337/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (35036995811/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-35036995811/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (205485720581/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-205485720581/500000000000))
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
    floor_seed hs (3,4,5) true (66549/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-66549/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (227057259277/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-227057259277/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (66847060261/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-66847060261/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (425827790941/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-425827790941/1000000000000))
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
    floor_seed hs (0,2,5) true (182203409029/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-182203409029/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.plucker ⟨0,3,4,5,6⟩
def clause : Clause := [[(1,[34, 56]), (-1,[35, 46]), (-1,[36, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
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
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 5 0 2 7 8
def clause : Clause := [[(-1,[27, 358]), (1,[278, 35]), (-1,[78, 235]), (-1,[28, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C40

namespace C41
def rel : Relation := Relation.supportPent (9,7,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C41

namespace C42
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [[(1,[235, 579]), (-1,[257, 359]), (-1,[259, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.supportPent (0,2,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel false (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel false (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,8,3,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,7) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [73, 67, 71, 69, 18], ⟨56, true, (22187/200000)⟩⟩, ⟨.polynomial 1, [74, 61, 71, 0, 12], ⟨36, true, (47771/500000)⟩⟩, ⟨.polynomial 2, [71, 62, 69, 66, 15], ⟨56, true, (64851/500000)⟩⟩, ⟨.polynomial 3, [57, 48, 55, 53, 4], ⟨246, true, (6157/50000)⟩⟩, ⟨.polynomial 4, [85, 40, 77, 59, 13], ⟨38, true, (67859/500000)⟩⟩, ⟨.polynomial 5, [78, 46, 0, 49, 23], ⟨358, true, (10127/100000)⟩⟩, ⟨.polynomial 6, [63, 47, 61, 49, 16], ⟨138, true, (41579/250000)⟩⟩, ⟨.polynomial 7, [87, 35, 73, 60, 21], ⟨247, true, (130613/1000000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (130613/1000000)⟩, ⟨138, true, (41579/250000)⟩, ⟨358, true, (10127/100000)⟩, ⟨38, true, (67859/500000)⟩, ⟨246, true, (6157/50000)⟩, ⟨56, true, (64851/500000)⟩, ⟨36, true, (47771/500000)⟩, ⟨56, true, (22187/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [87, 45, 81, 57, 17], ⟨57, true, (91261/500000)⟩⟩, ⟨.polynomial 9, [0, 3, 73, 46, 26], ⟨578, true, (95773/1000000)⟩⟩, ⟨.polynomial 10, [88, 37, 72, 63, 24], ⟨129, true, (103931/1000000)⟩⟩, ⟨.polynomial 11, [83, 33, 73, 50, 23], ⟨139, true, (127899/1000000)⟩⟩, ⟨.polynomial 12, [7, 43, 76, 53, 25], ⟨358, true, (110603/1000000)⟩⟩, ⟨.polynomial 13, [65, 35, 2, 43, 14], ⟨149, true, (12623/125000)⟩⟩, ⟨.polynomial 14, [72, 80, 51, 94, 63, 88, 29], ⟨237, true, (74813/500000)⟩⟩, ⟨.polynomial 15, [53, 81, 36, 89, 52, 82, 30], ⟨367, true, (119391/1000000)⟩⟩]
def state1 : List Endpoint := [⟨367, true, (119391/1000000)⟩, ⟨237, true, (74813/500000)⟩, ⟨149, true, (12623/125000)⟩, ⟨358, true, (110603/1000000)⟩, ⟨139, true, (127899/1000000)⟩, ⟨129, true, (103931/1000000)⟩, ⟨578, true, (95773/1000000)⟩, ⟨57, true, (91261/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 16, [37, 81, 6, 83, 36, 82, 31], ⟨678, true, (97833/1000000)⟩⟩, ⟨.polynomial 17, [85, 66, 45, 96, 83, 68, 23], ⟨17, true, (184871/1000000)⟩⟩, ⟨.polynomial 18, [47, 67, 44, 69, 46, 68, 24], ⟨167, true, (69577/500000)⟩⟩, ⟨.polynomial 19, [45, 67, 42, 69, 44, 68, 25], ⟨679, true, (109657/1000000)⟩⟩, ⟨.polynomial 20, [96, 7, 79, 78, 95, 57, 37], ⟨278, true, (140637/1000000)⟩⟩, ⟨.polynomial 21, [88, 14, 81, 64, 86, 56, 37], ⟨468, true, (76349/500000)⟩⟩, ⟨.polynomial 22, [72, 10, 67, 61, 70, 57, 30], ⟨569, true, (95507/500000)⟩⟩, ⟨.polynomial 23, [9, 79, 12, 65, 75, 58, 28], ⟨369, true, (105993/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (105993/1000000)⟩, ⟨569, true, (95507/500000)⟩, ⟨468, true, (76349/500000)⟩, ⟨278, true, (140637/1000000)⟩, ⟨679, true, (109657/1000000)⟩, ⟨167, true, (69577/500000)⟩, ⟨17, true, (184871/1000000)⟩, ⟨678, true, (97833/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 24, [77, 43, 10, 3, 13, 48, 28], ⟨178, true, (10501/100000)⟩⟩, ⟨.polynomial 25, [102, 92, 21], ⟨24, true, (15457/50000)⟩⟩, ⟨.polynomial 26, [24, 89, 61], ⟨13, true, (140771/500000)⟩⟩, ⟨.polynomial 27, [25, 88, 11], ⟨37, true, (307933/1000000)⟩⟩, ⟨.polynomial 28, [94, 19, 60], ⟨45, true, (184261/500000)⟩⟩, ⟨.polynomial 29, [95, 11, 57], ⟨14, true, (370871/1000000)⟩⟩, ⟨.polynomial 30, [97, 90, 8], ⟨48, true, (169349/500000)⟩⟩, ⟨.polynomial 31, [92, 91, 14], ⟨78, true, (283833/1000000)⟩⟩]
def state3 : List Endpoint := [⟨78, true, (283833/1000000)⟩, ⟨48, true, (169349/500000)⟩, ⟨14, true, (370871/1000000)⟩, ⟨45, true, (184261/500000)⟩, ⟨37, true, (307933/1000000)⟩, ⟨13, true, (140771/500000)⟩, ⟨24, true, (15457/50000)⟩, ⟨178, true, (10501/100000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 32, [17, 81, 69], ⟨235, true, (167813/500000)⟩⟩, ⟨.polynomial 33, [25, 82, 65], ⟨245, true, (316613/1000000)⟩⟩, ⟨.polynomial 34, [84, 79, 11], ⟨259, true, (188507/500000)⟩⟩, ⟨.polynomial 35, [82, 81, 16], ⟨127, true, (162577/500000)⟩⟩, ⟨.polynomial 36, [82, 81, 16], ⟨279, true, (295657/1000000)⟩⟩, ⟨.polynomial 37, [74, 21, 58], ⟨356, true, (305391/1000000)⟩⟩, ⟨.polynomial 38, [66, 64, 19], ⟨146, true, (162577/500000)⟩⟩, ⟨.polynomial 39, [60, 29, 22], ⟨568, true, (143303/500000)⟩⟩]
def state4 : List Endpoint := [⟨568, true, (143303/500000)⟩, ⟨146, true, (162577/500000)⟩, ⟨356, true, (305391/1000000)⟩, ⟨279, true, (295657/1000000)⟩, ⟨127, true, (162577/500000)⟩, ⟨259, true, (188507/500000)⟩, ⟨245, true, (316613/1000000)⟩, ⟨235, true, (167813/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨568, true, (143303/500000)⟩, ⟨146, true, (162577/500000)⟩, ⟨356, true, (305391/1000000)⟩, ⟨279, true, (295657/1000000)⟩, ⟨127, true, (162577/500000)⟩, ⟨259, true, (188507/500000)⟩, ⟨245, true, (316613/1000000)⟩, ⟨235, true, (167813/500000)⟩, ⟨78, true, (283833/1000000)⟩, ⟨48, true, (169349/500000)⟩, ⟨14, true, (370871/1000000)⟩, ⟨45, true, (184261/500000)⟩, ⟨37, true, (307933/1000000)⟩, ⟨13, true, (140771/500000)⟩, ⟨24, true, (15457/50000)⟩, ⟨178, true, (10501/100000)⟩, ⟨369, true, (105993/1000000)⟩, ⟨167, true, (69577/500000)⟩, ⟨17, true, (184871/1000000)⟩, ⟨149, true, (12623/125000)⟩, ⟨358, true, (110603/1000000)⟩, ⟨139, true, (127899/1000000)⟩, ⟨129, true, (103931/1000000)⟩, ⟨57, true, (91261/500000)⟩, ⟨138, true, (41579/250000)⟩, ⟨38, true, (67859/500000)⟩, ⟨246, true, (6157/50000)⟩, ⟨56, true, (64851/500000)⟩, ⟨36, true, (47771/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨125, false, (102832067061/125000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨48, false, (10901/15625)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨349, true, (205485720581/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (71071582719/500000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 21, 22, 26, 27, 28, 29, 31, 33, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56, 57, 59, 61, 62, 63, 66, 68, 70, 71, 73, 74, 75, 77, 79, 80, 81, 83, 85, 86, 87, 89, 90, 91, 92, 93, 95, 100, 101, 102, 103, 104, 106, 107, 113, 115, 116, 117, 118, 119, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 40, [6, 38], ⟨345, true, (74853/500000)⟩⟩, ⟨.polynomial 41, [4, 37], ⟨379, true, (69899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [47, 4, 29, 30, 11, 62, 55], ⟨468, true, (89777/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [48, 60, 26, 15, 28, 43], ⟨78, false, (67269/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [49, 61, 27, 16, 13, 64, 57], ⟨478, true, (59679/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [50, 62, 28, 17, 80, 25], ⟨578, true, (48869/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [50, 62, 80, 34, 14, 61, 21], ⟨678, true, (2479/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [50, 58, 25, 83, 21, 76], ⟨247, true, (66237/500000)⟩⟩]
def state5 : List Endpoint := [⟨247, true, (66237/500000)⟩, ⟨678, true, (2479/20000)⟩, ⟨578, true, (48869/500000)⟩, ⟨478, true, (59679/500000)⟩, ⟨78, false, (67269/125000)⟩, ⟨468, true, (89777/500000)⟩, ⟨379, true, (69899/500000)⟩, ⟨345, true, (74853/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [51, 59, 26, 84, 33, 68, 32], ⟨378, true, (108323/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [51, 6, 80, 86, 20, 84], ⟨56, true, (35409/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [50, 10, 81, 0, 88, 35], ⟨36, true, (25207/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 11, 82, 1, 95, 18, 81], ⟨236, true, (751/6250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [52, 6, 20, 35, 96, 19, 82], ⟨237, true, (87947/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [9, 6, 84, 85, 36, 88], ⟨56, true, (75737/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [52, 71, 79, 1, 98, 59], ⟨37, false, (55187/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [53, 72, 80, 2, 94, 40, 55], ⟨78, false, (99263/200000)⟩⟩]
def state6 : List Endpoint := [⟨78, false, (99263/200000)⟩, ⟨37, false, (55187/100000)⟩, ⟨56, true, (75737/500000)⟩, ⟨237, true, (87947/500000)⟩, ⟨236, true, (751/6250)⟩, ⟨36, true, (25207/250000)⟩, ⟨56, true, (35409/250000)⟩, ⟨378, true, (108323/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [54, 73, 81, 3, 53, 48], ⟨127, false, (124031/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,9, false⟩, [55, 74, 82, 4, 53, 47], ⟨279, false, (143599/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 75, 83, 5, 40, 39, 66], ⟨179, true, (100903/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 75, 83, 7, 22, 17, 0], ⟨679, true, (18379/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [56, 36, 82, 8, 102, 33, 93], ⟨16, true, (62757/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [55, 22, 85, 47, 26, 73, 69], ⟨569, true, (198987/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [56, 73, 26, 14, 27, 74, 70], ⟨579, true, (61657/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [56, 72, 26, 15, 105, 33, 96], ⟨17, true, (9529/50000)⟩⟩]
def state7 : List Endpoint := [⟨17, true, (9529/50000)⟩, ⟨579, true, (61657/500000)⟩, ⟨569, true, (198987/1000000)⟩, ⟨16, true, (62757/500000)⟩, ⟨679, true, (18379/125000)⟩, ⟨179, true, (100903/1000000)⟩, ⟨279, false, (143599/250000)⟩, ⟨127, false, (124031/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [7, 41, 87, 88, 94, 48, 15], ⟨368, true, (26573/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [7, 5, 87, 88, 17, 93], ⟨246, true, (133813/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [55, 72, 3, 20, 28, 1, 42], ⟨367, true, (2697/20000)⟩⟩, ⟨.polynomial 42, [108, 104, 1], ⟨24, true, (319813/1000000)⟩⟩, ⟨.polynomial 43, [17, 7, 84], ⟨13, true, (159671/500000)⟩⟩, ⟨.polynomial 44, [105, 5, 80], ⟨14, true, (18829/50000)⟩⟩, ⟨.polynomial 45, [107, 101, 27], ⟨48, true, (182777/500000)⟩⟩, ⟨.polynomial 46, [103, 102, 24], ⟨78, true, (6199/20000)⟩⟩]
def state8 : List Endpoint := [⟨78, true, (6199/20000)⟩, ⟨48, true, (182777/500000)⟩, ⟨14, true, (18829/50000)⟩, ⟨13, true, (159671/500000)⟩, ⟨24, true, (319813/1000000)⟩, ⟨367, true, (2697/20000)⟩, ⟨246, true, (133813/1000000)⟩, ⟨368, true, (26573/250000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨78, true, (6199/20000)⟩, ⟨48, true, (182777/500000)⟩, ⟨14, true, (18829/50000)⟩, ⟨13, true, (159671/500000)⟩, ⟨24, true, (319813/1000000)⟩, ⟨367, true, (2697/20000)⟩, ⟨246, true, (133813/1000000)⟩, ⟨579, true, (61657/500000)⟩, ⟨569, true, (198987/1000000)⟩, ⟨16, true, (62757/500000)⟩, ⟨679, true, (18379/125000)⟩, ⟨279, false, (143599/250000)⟩, ⟨127, false, (124031/200000)⟩, ⟨78, false, (99263/200000)⟩, ⟨37, false, (55187/100000)⟩, ⟨56, true, (75737/500000)⟩, ⟨237, true, (87947/500000)⟩, ⟨236, true, (751/6250)⟩, ⟨378, true, (108323/1000000)⟩, ⟨678, true, (2479/20000)⟩, ⟨578, true, (48869/500000)⟩, ⟨478, true, (59679/500000)⟩, ⟨379, true, (69899/500000)⟩, ⟨345, true, (74853/500000)⟩, ⟨146, true, (162577/500000)⟩, ⟨369, true, (105993/1000000)⟩, ⟨149, true, (12623/125000)⟩, ⟨358, true, (110603/1000000)⟩, ⟨129, true, (103931/1000000)⟩, ⟨57, true, (91261/500000)⟩, ⟨38, true, (67859/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨258, false, (317796590971/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨48, false, (10901/15625)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨349, true, (205485720581/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 23, 25, 26, 27, 30, 31, 33, 48, 51, 52, 54, 55, 57, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 112, 113, 114, 115, 116] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [16, 65, 57], ⟨235, true, (180947/500000)⟩⟩, ⟨.polynomial 48, [18, 65, 57], ⟨123, true, (3827/12500)⟩⟩, ⟨.polynomial 49, [19, 64, 27], ⟨239, true, (319153/1000000)⟩⟩, ⟨.polynomial 50, [69, 65, 11], ⟨259, true, (384987/1000000)⟩⟩, ⟨.polynomial 51, [67, 66, 14], ⟨279, true, (41629/125000)⟩⟩, ⟨.polynomial 52, [62, 10, 53], ⟨356, true, (6417/20000)⟩⟩, ⟨.polynomial 53, [63, 28, 13], ⟨359, true, (22257/62500)⟩⟩, ⟨.polynomial 54, [58, 57, 17], ⟨469, true, (41629/125000)⟩⟩]
def state9 : List Endpoint := [⟨469, true, (41629/125000)⟩, ⟨359, true, (22257/62500)⟩, ⟨356, true, (6417/20000)⟩, ⟨279, true, (41629/125000)⟩, ⟨259, true, (384987/1000000)⟩, ⟨239, true, (319153/1000000)⟩, ⟨123, true, (3827/12500)⟩, ⟨235, true, (180947/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [56, 28, 27], ⟨568, true, (4917/15625)⟩⟩, ⟨.polynomial 1, [86, 80, 39, 24, 50], ⟨36, true, (20487/200000)⟩⟩, ⟨.polynomial 56, [39, 81, 84, 82, 23], ⟨56, true, (164243/1000000)⟩⟩, ⟨.polynomial 57, [80, 73, 17, 39, 45], ⟨126, true, (93179/1000000)⟩⟩, ⟨.polynomial 4, [94, 39, 89, 82, 51], ⟨38, true, (138753/1000000)⟩⟩, ⟨.polynomial 6, [11, 73, 83, 74, 53], ⟨138, true, (171719/1000000)⟩⟩, ⟨.polynomial 58, [84, 73, 11, 74, 54], ⟨389, true, (145241/1000000)⟩⟩, ⟨.polynomial 7, [19, 67, 90, 84, 59], ⟨247, true, (33471/250000)⟩⟩]
def state10 : List Endpoint := [⟨247, true, (33471/250000)⟩, ⟨389, true, (145241/1000000)⟩, ⟨138, true, (171719/1000000)⟩, ⟨38, true, (138753/1000000)⟩, ⟨126, true, (93179/1000000)⟩, ⟨56, true, (164243/1000000)⟩, ⟨36, true, (20487/200000)⟩, ⟨568, true, (4917/15625)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [81, 9, 12, 73, 55], ⟨579, true, (63901/500000)⟩⟩, ⟨.polynomial 10, [97, 43, 90, 86, 61], ⟨129, true, (20997/200000)⟩⟩, ⟨.polynomial 11, [21, 67, 91, 76, 60], ⟨139, true, (26809/200000)⟩⟩, ⟨.polynomial 12, [6, 73, 93, 79, 62], ⟨358, true, (111007/1000000)⟩⟩, ⟨.polynomial 13, [88, 69, 2, 73, 52], ⟨149, true, (101117/1000000)⟩⟩, ⟨.polynomial 60, [44, 92, 76, 8, 15, 22, 62], ⟨346, true, (102269/500000)⟩⟩, ⟨.polynomial 17, [24, 87, 74, 103, 97, 89, 58], ⟨17, true, (201307/1000000)⟩⟩, ⟨.polynomial 61, [41, 19, 70, 22, 8, 88, 56], ⟨379, true, (17477/125000)⟩⟩]
def state11 : List Endpoint := [⟨379, true, (17477/125000)⟩, ⟨17, true, (201307/1000000)⟩, ⟨346, true, (102269/500000)⟩, ⟨149, true, (101117/1000000)⟩, ⟨358, true, (111007/1000000)⟩, ⟨139, true, (26809/200000)⟩, ⟨129, true, (20997/200000)⟩, ⟨579, true, (63901/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [48, 89, 75, 91, 76, 90, 60], ⟨167, true, (9183/62500)⟩⟩, ⟨.polynomial 22, [91, 6, 87, 83, 21, 81, 63], ⟨569, true, (6661/31250)⟩⟩, ⟨.polynomial 23, [5, 43, 8, 4, 94, 82, 61], ⟨369, true, (112663/1000000)⟩⟩, ⟨.polynomial 62, [109, 47, 26, 27, 108, 45, 73], ⟨278, true, (18541/100000)⟩⟩, ⟨.polynomial 24, [97, 75, 7, 0, 10, 49, 62], ⟨178, true, (113813/1000000)⟩⟩, ⟨.polynomial 26, [19, 38, 85], ⟨13, true, (320949/1000000)⟩⟩, ⟨.polynomial 27, [20, 102, 35], ⟨37, true, (66057/200000)⟩⟩, ⟨.polynomial 29, [106, 8, 83], ⟨14, true, (387307/1000000)⟩⟩]
def state12 : List Endpoint := [⟨14, true, (387307/1000000)⟩, ⟨37, true, (66057/200000)⟩, ⟨13, true, (320949/1000000)⟩, ⟨178, true, (113813/1000000)⟩, ⟨278, true, (18541/100000)⟩, ⟨369, true, (112663/1000000)⟩, ⟨569, true, (6661/31250)⟩, ⟨167, true, (9183/62500)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 34, [98, 94, 6], ⟨259, true, (24947/62500)⟩⟩, ⟨.polynomial 63, [90, 9, 16], ⟨359, true, (180309/500000)⟩⟩, ⟨.polynomial 38, [86, 85, 9], ⟨146, true, (5202/15625)⟩⟩, ⟨.polynomial 64, [113, 48], ⟨28, true, (143641/1000000)⟩⟩, ⟨.polynomial 65, [35, 72], ⟨234, true, (8329/50000)⟩⟩, ⟨.polynomial 41, [32, 74], ⟨379, true, (15747/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 32, 27, 28, 39, 98, 92], ⟨468, true, (1551/8000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [85, 96, 68, 8, 40, 99, 93], ⟨478, true, (122239/1000000)⟩⟩]
def state13 : List Endpoint := [⟨478, true, (122239/1000000)⟩, ⟨468, true, (1551/8000)⟩, ⟨379, true, (15747/100000)⟩, ⟨234, true, (8329/50000)⟩, ⟨28, true, (143641/1000000)⟩, ⟨146, true, (5202/15625)⟩, ⟨359, true, (180309/500000)⟩, ⟨259, true, (24947/62500)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨478, true, (122239/1000000)⟩, ⟨468, true, (1551/8000)⟩, ⟨379, true, (15747/100000)⟩, ⟨234, true, (8329/50000)⟩, ⟨28, true, (143641/1000000)⟩, ⟨146, true, (5202/15625)⟩, ⟨359, true, (180309/500000)⟩, ⟨259, true, (24947/62500)⟩, ⟨14, true, (387307/1000000)⟩, ⟨37, true, (66057/200000)⟩, ⟨13, true, (320949/1000000)⟩, ⟨178, true, (113813/1000000)⟩, ⟨369, true, (112663/1000000)⟩, ⟨167, true, (9183/62500)⟩, ⟨17, true, (201307/1000000)⟩, ⟨149, true, (101117/1000000)⟩, ⟨358, true, (111007/1000000)⟩, ⟨139, true, (26809/200000)⟩, ⟨129, true, (20997/200000)⟩, ⟨247, true, (33471/250000)⟩, ⟨138, true, (171719/1000000)⟩, ⟨38, true, (138753/1000000)⟩, ⟨126, true, (93179/1000000)⟩, ⟨56, true, (164243/1000000)⟩, ⟨36, true, (20487/200000)⟩, ⟨568, true, (4917/15625)⟩, ⟨469, true, (41629/125000)⟩, ⟨356, true, (6417/20000)⟩, ⟨279, true, (41629/125000)⟩, ⟨235, true, (180947/500000)⟩, ⟨78, true, (6199/20000)⟩, ⟨367, true, (2697/20000)⟩, ⟨246, true, (133813/1000000)⟩, ⟨16, true, (62757/500000)⟩, ⟨279, false, (143599/250000)⟩, ⟨127, false, (124031/200000)⟩, ⟨37, false, (55187/100000)⟩, ⟨378, true, (108323/1000000)⟩, ⟨57, true, (91261/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨48, false, (10901/15625)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 39, 40, 45, 46, 49, 51, 52, 54, 58, 69, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [53, 63, 38, 9, 78, 16], ⟨578, true, (97823/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [54, 64, 39, 10, 78, 18, 57], ⟨179, true, (101641/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [54, 64, 35, 26, 32, 39, 13], ⟨678, true, (139959/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [39, 34, 79, 27, 80, 20, 1], ⟨169, true, (1269/12500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [55, 63, 18, 83, 25, 69, 24], ⟨378, true, (109437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [53, 30, 80, 28, 86, 26], ⟨36, true, (105121/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 31, 81, 29, 92, 35, 80], ⟨236, true, (123101/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [55, 6, 37, 45, 93, 36, 81], ⟨237, true, (193321/1000000)⟩⟩]
def state14 : List Endpoint := [⟨237, true, (193321/1000000)⟩, ⟨236, true, (123101/1000000)⟩, ⟨36, true, (105121/1000000)⟩, ⟨378, true, (109437/1000000)⟩, ⟨169, true, (1269/12500)⟩, ⟨678, true, (139959/1000000)⟩, ⟨179, true, (101641/1000000)⟩, ⟨578, true, (97823/1000000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [54, 71, 77, 0, 12, 29, 56], ⟨78, false, (495533/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [55, 72, 78, 1, 16, 15], ⟨579, true, (65511/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 73, 79, 2, 28, 27, 66], ⟨179, true, (20429/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 73, 33, 4, 39, 13, 0], ⟨679, true, (158673/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [56, 24, 79, 5, 96, 22, 89], ⟨16, true, (132309/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [54, 39, 80, 45, 86, 31], ⟨126, true, (93347/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [55, 71, 42, 33, 98, 22, 91], ⟨17, true, (209417/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [50, 28, 83, 1, 89, 35, 10], ⟨368, true, (107279/1000000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (107279/1000000)⟩, ⟨17, true, (209417/1000000)⟩, ⟨126, true, (93347/1000000)⟩, ⟨16, true, (132309/1000000)⟩, ⟨679, true, (158673/1000000)⟩, ⟨179, true, (20429/200000)⟩, ⟨579, true, (65511/500000)⟩, ⟨78, false, (495533/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [50, 4, 83, 84, 35, 88], ⟨246, true, (67021/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [56, 71, 7, 16, 44, 1, 29], ⟨367, true, (138943/1000000)⟩⟩, ⟨.polynomial 42, [101, 98, 1], ⟨24, true, (160021/500000)⟩⟩, ⟨.polynomial 43, [13, 6, 81], ⟨13, true, (33043/100000)⟩⟩, ⟨.polynomial 66, [14, 96, 2], ⟨37, true, (42133/125000)⟩⟩, ⟨.polynomial 44, [100, 6, 80], ⟨14, true, (395417/1000000)⟩⟩, ⟨.polynomial 45, [102, 97, 23], ⟨48, true, (3039/8000)⟩⟩, ⟨.polynomial 46, [99, 98, 20], ⟨78, true, (325959/1000000)⟩⟩]
def state16 : List Endpoint := [⟨78, true, (325959/1000000)⟩, ⟨48, true, (3039/8000)⟩, ⟨14, true, (395417/1000000)⟩, ⟨37, true, (42133/125000)⟩, ⟨13, true, (33043/100000)⟩, ⟨24, true, (160021/500000)⟩, ⟨367, true, (138943/1000000)⟩, ⟨246, true, (67021/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 47, [16, 93, 87], ⟨235, true, (379321/1000000)⟩⟩, ⟨.polynomial 48, [18, 11, 87], ⟨123, true, (38681/125000)⟩⟩, ⟨.polynomial 51, [94, 93, 14], ⟨279, true, (344673/1000000)⟩⟩, ⟨.polynomial 52, [90, 9, 82], ⟨356, true, (324943/1000000)⟩⟩, ⟨.polynomial 53, [91, 30, 18], ⟨359, true, (95373/250000)⟩⟩, ⟨.polynomial 54, [87, 86, 17], ⟨469, true, (344673/1000000)⟩⟩, ⟨.polynomial 55, [85, 29, 27], ⟨568, true, (165391/500000)⟩⟩, ⟨.polynomial 56, [69, 106, 109, 107, 22], ⟨56, true, (82251/500000)⟩⟩]
def state17 : List Endpoint := [⟨56, true, (82251/500000)⟩, ⟨568, true, (165391/500000)⟩, ⟨469, true, (344673/1000000)⟩, ⟨359, true, (95373/250000)⟩, ⟨356, true, (324943/1000000)⟩, ⟨279, true, (344673/1000000)⟩, ⟨123, true, (38681/125000)⟩, ⟨235, true, (379321/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨56, true, (82251/500000)⟩, ⟨568, true, (165391/500000)⟩, ⟨469, true, (344673/1000000)⟩, ⟨359, true, (95373/250000)⟩, ⟨356, true, (324943/1000000)⟩, ⟨279, true, (344673/1000000)⟩, ⟨123, true, (38681/125000)⟩, ⟨235, true, (379321/1000000)⟩, ⟨78, true, (325959/1000000)⟩, ⟨48, true, (3039/8000)⟩, ⟨14, true, (395417/1000000)⟩, ⟨37, true, (42133/125000)⟩, ⟨13, true, (33043/100000)⟩, ⟨24, true, (160021/500000)⟩, ⟨367, true, (138943/1000000)⟩, ⟨246, true, (67021/500000)⟩, ⟨17, true, (209417/1000000)⟩, ⟨16, true, (132309/1000000)⟩, ⟨179, true, (20429/200000)⟩, ⟨78, false, (495533/1000000)⟩, ⟨36, true, (105121/1000000)⟩, ⟨378, true, (109437/1000000)⟩, ⟨169, true, (1269/12500)⟩, ⟨578, true, (97823/1000000)⟩, ⟨478, true, (122239/1000000)⟩, ⟨379, true, (15747/100000)⟩, ⟨234, true, (8329/50000)⟩, ⟨146, true, (5202/15625)⟩, ⟨259, true, (24947/62500)⟩, ⟨149, true, (101117/1000000)⟩, ⟨358, true, (111007/1000000)⟩, ⟨129, true, (20997/200000)⟩, ⟨279, false, (143599/250000)⟩, ⟨127, false, (124031/200000)⟩, ⟨37, false, (55187/100000)⟩, ⟨57, true, (91261/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨48, false, (10901/15625)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 21, 23, 26, 27, 28, 31, 32, 34, 35, 37, 39, 47, 48, 50, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 57, [70, 64, 15, 31, 38], ⟨126, true, (747/8000)⟩⟩, ⟨.polynomial 4, [83, 31, 79, 72, 44], ⟨38, true, (138823/1000000)⟩⟩, ⟨.polynomial 6, [8, 64, 73, 65, 46], ⟨138, true, (172373/1000000)⟩⟩, ⟨.polynomial 7, [16, 59, 79, 73, 51], ⟨247, true, (66957/500000)⟩⟩, ⟨.polynomial 59, [70, 7, 32, 64, 47], ⟨579, true, (67311/500000)⟩⟩, ⟨.polynomial 10, [85, 34, 79, 75, 53], ⟨129, true, (105003/1000000)⟩⟩, ⟨.polynomial 11, [18, 59, 80, 67, 52], ⟨139, true, (67867/500000)⟩⟩, ⟨.polynomial 12, [5, 65, 82, 69, 54], ⟨358, true, (13877/125000)⟩⟩]
def state18 : List Endpoint := [⟨358, true, (13877/125000)⟩, ⟨139, true, (67867/500000)⟩, ⟨129, true, (105003/1000000)⟩, ⟨579, true, (67311/500000)⟩, ⟨247, true, (66957/500000)⟩, ⟨138, true, (172373/1000000)⟩, ⟨38, true, (138823/1000000)⟩, ⟨126, true, (747/8000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 13, [77, 61, 2, 65, 45], ⟨149, true, (101119/1000000)⟩⟩, ⟨.polynomial 67, [68, 78, 31, 35, 2, 24, 48], ⟨369, true, (28591/250000)⟩⟩, ⟨.polynomial 18, [37, 76, 65, 78, 66, 77, 50], ⟨167, true, (74119/500000)⟩⟩, ⟨.polynomial 22, [78, 4, 75, 72, 39, 70, 53], ⟨569, true, (216283/1000000)⟩⟩, ⟨.polynomial 62, [94, 35, 19, 20, 93, 33, 62], ⟨278, true, (199123/1000000)⟩⟩, ⟨.polynomial 24, [83, 64, 4, 0, 7, 37, 51], ⟨178, true, (57911/500000)⟩⟩, ⟨.polynomial 34, [81, 78, 2], ⟨259, true, (402283/1000000)⟩⟩, ⟨.polynomial 63, [75, 40, 10], ⟨359, true, (96273/250000)⟩⟩]
def state19 : List Endpoint := [⟨359, true, (96273/250000)⟩, ⟨259, true, (402283/1000000)⟩, ⟨178, true, (57911/500000)⟩, ⟨278, true, (199123/1000000)⟩, ⟨569, true, (216283/1000000)⟩, ⟨167, true, (74119/500000)⟩, ⟨369, true, (28591/250000)⟩, ⟨149, true, (101119/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 38, [72, 71, 5], ⟨146, true, (167119/500000)⟩⟩, ⟨.polynomial 64, [96, 36], ⟨28, true, (71927/500000)⟩⟩, ⟨.polynomial 65, [25, 58], ⟨234, true, (87301/500000)⟩⟩, ⟨.polynomial 41, [24, 60], ⟨379, true, (81487/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [70, 24, 20, 40, 29, 82, 78], ⟨468, true, (20053/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [71, 81, 56, 32, 30, 83, 79], ⟨478, true, (4951/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [72, 82, 57, 33, 97, 14], ⟨578, true, (3913/40000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [72, 82, 40, 43, 31, 44, 9], ⟨678, true, (897/6250)⟩⟩]
def state20 : List Endpoint := [⟨678, true, (897/6250)⟩, ⟨578, true, (3913/40000)⟩, ⟨478, true, (4951/40000)⟩, ⟨468, true, (20053/100000)⟩, ⟨379, true, (81487/500000)⟩, ⟨234, true, (87301/500000)⟩, ⟨28, true, (71927/500000)⟩, ⟨146, true, (167119/500000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [58, 38, 97, 44, 98, 17, 42], ⟨169, true, (101943/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [73, 81, 41, 101, 23, 87, 22], ⟨378, true, (109533/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [71, 27, 98, 26, 104, 24], ⟨36, true, (52589/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [72, 28, 99, 27, 109, 34, 98], ⟨236, true, (31263/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [73, 5, 36, 63, 110, 35, 99], ⟨237, true, (205341/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [72, 89, 95, 0, 11, 27, 74], ⟨78, false, (99097/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [73, 90, 96, 1, 15, 14], ⟨579, true, (135783/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [74, 91, 97, 2, 25, 24, 84], ⟨179, true, (102439/1000000)⟩⟩]
def state21 : List Endpoint := [⟨179, true, (102439/1000000)⟩, ⟨579, true, (135783/1000000)⟩, ⟨78, false, (99097/200000)⟩, ⟨237, true, (205341/1000000)⟩, ⟨236, true, (31263/250000)⟩, ⟨36, true, (52589/500000)⟩, ⟨378, true, (109533/1000000)⟩, ⟨169, true, (101943/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def kept22 : List Endpoint := [⟨179, true, (102439/1000000)⟩, ⟨579, true, (135783/1000000)⟩, ⟨78, false, (99097/200000)⟩, ⟨237, true, (205341/1000000)⟩, ⟨236, true, (31263/250000)⟩, ⟨36, true, (52589/500000)⟩, ⟨378, true, (109533/1000000)⟩, ⟨169, true, (101943/1000000)⟩, ⟨678, true, (897/6250)⟩, ⟨578, true, (3913/40000)⟩, ⟨478, true, (4951/40000)⟩, ⟨468, true, (20053/100000)⟩, ⟨379, true, (81487/500000)⟩, ⟨234, true, (87301/500000)⟩, ⟨146, true, (167119/500000)⟩, ⟨259, true, (402283/1000000)⟩, ⟨167, true, (74119/500000)⟩, ⟨369, true, (28591/250000)⟩, ⟨149, true, (101119/1000000)⟩, ⟨358, true, (13877/125000)⟩, ⟨129, true, (105003/1000000)⟩, ⟨247, true, (66957/500000)⟩, ⟨138, true, (172373/1000000)⟩, ⟨126, true, (747/8000)⟩, ⟨469, true, (344673/1000000)⟩, ⟨356, true, (324943/1000000)⟩, ⟨279, true, (344673/1000000)⟩, ⟨14, true, (395417/1000000)⟩, ⟨13, true, (33043/100000)⟩, ⟨246, true, (67021/500000)⟩, ⟨279, false, (143599/250000)⟩, ⟨127, false, (124031/200000)⟩, ⟨37, false, (55187/100000)⟩, ⟨57, true, (91261/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨27, true, (279/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked22 : references state21 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 17, 21, 22, 23, 24, 26, 28, 29, 31, 34, 36, 37, 42, 44, 47, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept22 := by decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [39, 54, 23, 4, 26, 12, 0], ⟨679, true, (162263/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [39, 18, 60, 5, 76, 29, 70], ⟨16, true, (16743/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [37, 26, 61, 31, 67, 22], ⟨126, true, (46689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [38, 53, 29, 24, 78, 30, 72], ⟨17, true, (216807/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [35, 20, 64, 1, 70, 26, 10], ⟨368, true, (1678/15625)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [35, 4, 64, 65, 26, 69], ⟨246, true, (67023/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [40, 53, 7, 15, 31, 1, 23], ⟨367, true, (139873/1000000)⟩⟩, ⟨.polynomial 43, [12, 5, 61], ⟨13, true, (166061/500000)⟩⟩]
def state22 : List Endpoint := [⟨13, true, (166061/500000)⟩, ⟨367, true, (139873/1000000)⟩, ⟨246, true, (67023/500000)⟩, ⟨368, true, (1678/15625)⟩, ⟨17, true, (216807/1000000)⟩, ⟨126, true, (46689/500000)⟩, ⟨16, true, (16743/125000)⟩, ⟨679, true, (162263/1000000)⟩] ++ kept22
theorem checked22 : replayWithCorners facts clauses kept22 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 66, [13, 76, 1], ⟨37, true, (338051/1000000)⟩⟩, ⟨.polynomial 44, [80, 5, 61], ⟨14, true, (402807/1000000)⟩⟩, ⟨.polynomial 45, [82, 77, 21], ⟨48, true, (38653/100000)⟩⟩, ⟨.polynomial 46, [79, 78, 19], ⟨78, true, (4119/12500)⟩⟩, ⟨.polynomial 47, [15, 73, 67], ⟨235, true, (391341/1000000)⟩⟩, ⟨.polynomial 48, [17, 10, 67], ⟨123, true, (31143/100000)⟩⟩, ⟨.polynomial 51, [74, 73, 13], ⟨279, true, (348263/1000000)⟩⟩, ⟨.polynomial 52, [70, 8, 63], ⟨356, true, (325873/1000000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (325873/1000000)⟩, ⟨279, true, (348263/1000000)⟩, ⟨123, true, (31143/100000)⟩, ⟨235, true, (391341/1000000)⟩, ⟨78, true, (4119/12500)⟩, ⟨48, true, (38653/100000)⟩, ⟨14, true, (402807/1000000)⟩, ⟨37, true, (338051/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 53, [71, 28, 17], ⟨359, true, (391757/1000000)⟩⟩, ⟨.polynomial 55, [65, 26, 25], ⟨568, true, (66869/200000)⟩⟩, ⟨.polynomial 56, [51, 85, 88, 86, 20], ⟨56, true, (82259/500000)⟩⟩, ⟨.polynomial 57, [84, 78, 13, 39, 54], ⟨126, true, (93379/1000000)⟩⟩, ⟨.polynomial 4, [97, 39, 93, 86, 60], ⟨38, true, (5553/40000)⟩⟩, ⟨.polynomial 6, [7, 78, 87, 79, 62], ⟨138, true, (172767/1000000)⟩⟩, ⟨.polynomial 59, [83, 5, 37, 77, 62], ⟨579, true, (34233/250000)⟩⟩, ⟨.polynomial 11, [15, 72, 92, 79, 66], ⟨139, true, (135991/1000000)⟩⟩]
def state24 : List Endpoint := [⟨139, true, (135991/1000000)⟩, ⟨579, true, (34233/250000)⟩, ⟨138, true, (172767/1000000)⟩, ⟨38, true, (5553/40000)⟩, ⟨126, true, (93379/1000000)⟩, ⟨56, true, (82259/500000)⟩, ⟨568, true, (66869/200000)⟩, ⟨359, true, (391757/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 67, [78, 88, 31, 37, 0, 18, 60], ⟨369, true, (115423/1000000)⟩⟩, ⟨.polynomial 18, [39, 86, 76, 88, 77, 87, 62], ⟨167, true, (74229/500000)⟩⟩, ⟨.polynomial 22, [88, 2, 85, 82, 41, 80, 65], ⟨569, true, (216951/1000000)⟩⟩, ⟨.polynomial 62, [104, 36, 14, 15, 103, 33, 73], ⟨278, true, (20529/100000)⟩⟩, ⟨.polynomial 24, [93, 75, 46, 0, 48, 38, 63], ⟨178, true, (58377/500000)⟩⟩, ⟨.polynomial 34, [91, 88, 2], ⟨259, true, (402951/1000000)⟩⟩, ⟨.polynomial 63, [85, 42, 7], ⟨359, true, (196453/500000)⟩⟩, ⟨.polynomial 38, [83, 82, 5], ⟨146, true, (167229/500000)⟩⟩]
def state25 : List Endpoint := [⟨146, true, (167229/500000)⟩, ⟨359, true, (196453/500000)⟩, ⟨259, true, (402951/1000000)⟩, ⟨178, true, (58377/500000)⟩, ⟨278, true, (20529/100000)⟩, ⟨569, true, (216951/1000000)⟩, ⟨167, true, (74229/500000)⟩, ⟨369, true, (115423/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 64, [106, 34], ⟨28, true, (143867/1000000)⟩⟩, ⟨.polynomial 65, [20, 70], ⟨234, true, (90067/500000)⟩⟩, ⟨.polynomial 41, [19, 72], ⟨379, true, (2573/15625)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 19, 16, 40, 24, 92, 88], ⟨468, true, (203339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 91, 69, 27, 25, 93, 89], ⟨478, true, (124489/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [82, 91, 35, 42, 25, 43, 8], ⟨678, true, (4509/31250)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [70, 31, 106, 43, 107, 14, 38], ⟨169, true, (102043/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [83, 91, 35, 110, 18, 96, 17], ⟨378, true, (21917/200000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (21917/200000)⟩, ⟨169, true, (102043/1000000)⟩, ⟨678, true, (4509/31250)⟩, ⟨478, true, (124489/1000000)⟩, ⟨468, true, (203339/1000000)⟩, ⟨379, true, (2573/15625)⟩, ⟨234, true, (90067/500000)⟩, ⟨28, true, (143867/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def kept27 : List Endpoint := [⟨378, true, (21917/200000)⟩, ⟨169, true, (102043/1000000)⟩, ⟨678, true, (4509/31250)⟩, ⟨478, true, (124489/1000000)⟩, ⟨468, true, (203339/1000000)⟩, ⟨379, true, (2573/15625)⟩, ⟨234, true, (90067/500000)⟩, ⟨28, true, (143867/1000000)⟩, ⟨146, true, (167229/500000)⟩, ⟨359, true, (196453/500000)⟩, ⟨259, true, (402951/1000000)⟩, ⟨167, true, (74229/500000)⟩, ⟨369, true, (115423/1000000)⟩, ⟨139, true, (135991/1000000)⟩, ⟨138, true, (172767/1000000)⟩, ⟨38, true, (5553/40000)⟩, ⟨126, true, (93379/1000000)⟩, ⟨56, true, (82259/500000)⟩, ⟨568, true, (66869/200000)⟩, ⟨356, true, (325873/1000000)⟩, ⟨279, true, (348263/1000000)⟩, ⟨235, true, (391341/1000000)⟩, ⟨78, true, (4119/12500)⟩, ⟨14, true, (402807/1000000)⟩, ⟨13, true, (166061/500000)⟩, ⟨246, true, (67023/500000)⟩, ⟨578, true, (3913/40000)⟩, ⟨149, true, (101119/1000000)⟩, ⟨129, true, (105003/1000000)⟩, ⟨247, true, (66957/500000)⟩, ⟨127, false, (124031/200000)⟩, ⟨37, false, (55187/100000)⟩, ⟨57, true, (91261/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked27 : references state26 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 15, 16, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 32, 34, 49, 58, 60, 61, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 115, 116, 117] = some kept27 := by decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [41, 18, 66, 17, 72, 15], ⟨36, true, (52591/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [42, 19, 67, 18, 76, 22, 66], ⟨236, true, (126397/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [43, 28, 24, 34, 77, 23, 67], ⟨237, true, (26417/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [42, 57, 63, 0, 10, 18, 44], ⟨78, false, (247741/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [43, 58, 64, 1, 14, 13], ⟨579, true, (27449/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [44, 59, 65, 2, 33, 18, 53], ⟨179, true, (102483/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [44, 59, 22, 4, 26, 11, 0], ⟨679, true, (20417/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 19, 65, 5, 80, 31, 75], ⟨16, true, (33559/250000)⟩⟩]
def state27 : List Endpoint := [⟨16, true, (33559/250000)⟩, ⟨679, true, (20417/125000)⟩, ⟨179, true, (102483/1000000)⟩, ⟨579, true, (27449/200000)⟩, ⟨78, false, (247741/500000)⟩, ⟨237, true, (26417/125000)⟩, ⟨236, true, (126397/1000000)⟩, ⟨36, true, (52591/500000)⟩] ++ kept27
theorem checked27 : replayWithCorners facts clauses kept27 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [42, 57, 28, 37, 81, 31, 76], ⟨17, true, (221153/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [39, 20, 68, 25, 74, 23, 9], ⟨368, true, (107459/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [43, 56, 5, 36, 29, 0, 22], ⟨367, true, (28043/200000)⟩⟩, ⟨.polynomial 43, [10, 3, 64], ⟨13, true, (166209/500000)⟩⟩, ⟨.polynomial 66, [11, 79, 1], ⟨37, true, (338397/1000000)⟩⟩, ⟨.polynomial 44, [83, 4, 64], ⟨14, true, (407153/1000000)⟩⟩, ⟨.polynomial 45, [85, 80, 18], ⟨48, true, (389339/1000000)⟩⟩, ⟨.polynomial 46, [82, 81, 17], ⟨78, true, (20643/62500)⟩⟩]
def state28 : List Endpoint := [⟨78, true, (20643/62500)⟩, ⟨48, true, (389339/1000000)⟩, ⟨14, true, (407153/1000000)⟩, ⟨37, true, (338397/1000000)⟩, ⟨13, true, (166209/500000)⟩, ⟨367, true, (28043/200000)⟩, ⟨368, true, (107459/1000000)⟩, ⟨17, true, (221153/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 47, [13, 76, 70], ⟨235, true, (49667/125000)⟩⟩, ⟨.polynomial 48, [15, 33, 70], ⟨123, true, (39097/125000)⟩⟩, ⟨.polynomial 51, [77, 76, 11], ⟨279, true, (43667/125000)⟩⟩, ⟨.polynomial 52, [73, 8, 66], ⟨356, true, (65243/200000)⟩⟩, ⟨.polynomial 53, [74, 25, 15], ⟨359, true, (394917/1000000)⟩⟩, ⟨.polynomial 55, [68, 47, 23], ⟨568, true, (335113/1000000)⟩⟩, ⟨.polynomial 56, [54, 88, 91, 89, 18], ⟨56, true, (164519/1000000)⟩⟩, ⟨.polynomial 6, [5, 79, 88, 80, 63], ⟨138, true, (34607/200000)⟩⟩]
def state29 : List Endpoint := [⟨138, true, (34607/200000)⟩, ⟨56, true, (164519/1000000)⟩, ⟨568, true, (335113/1000000)⟩, ⟨359, true, (394917/1000000)⟩, ⟨356, true, (65243/200000)⟩, ⟨279, true, (43667/125000)⟩, ⟨123, true, (39097/125000)⟩, ⟨235, true, (49667/125000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 59, [84, 3, 34, 78, 63], ⟨579, true, (17199/125000)⟩⟩, ⟨.polynomial 11, [13, 73, 93, 80, 67], ⟨139, true, (136037/1000000)⟩⟩, ⟨.polynomial 67, [79, 89, 27, 32, 0, 51, 61], ⟨369, true, (58049/500000)⟩⟩, ⟨.polynomial 18, [35, 87, 77, 89, 78, 88, 63], ⟨167, true, (29699/200000)⟩⟩, ⟨.polynomial 22, [89, 2, 86, 83, 38, 81, 66], ⟨569, true, (54273/250000)⟩⟩, ⟨.polynomial 62, [104, 55, 12, 13, 103, 29, 74], ⟨278, true, (207943/1000000)⟩⟩, ⟨.polynomial 24, [94, 76, 57, 0, 58, 33, 64], ⟨178, true, (58581/500000)⟩⟩, ⟨.polynomial 34, [92, 89, 2], ⟨259, true, (100773/250000)⟩⟩]
def state30 : List Endpoint := [⟨259, true, (100773/250000)⟩, ⟨178, true, (58581/500000)⟩, ⟨278, true, (207943/1000000)⟩, ⟨569, true, (54273/250000)⟩, ⟨167, true, (29699/200000)⟩, ⟨369, true, (58049/500000)⟩, ⟨139, true, (136037/1000000)⟩, ⟨579, true, (17199/125000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨259, true, (100773/250000)⟩, ⟨178, true, (58581/500000)⟩, ⟨167, true, (29699/200000)⟩, ⟨369, true, (58049/500000)⟩, ⟨139, true, (136037/1000000)⟩, ⟨579, true, (17199/125000)⟩, ⟨138, true, (34607/200000)⟩, ⟨56, true, (164519/1000000)⟩, ⟨568, true, (335113/1000000)⟩, ⟨356, true, (65243/200000)⟩, ⟨279, true, (43667/125000)⟩, ⟨235, true, (49667/125000)⟩, ⟨78, true, (20643/62500)⟩, ⟨48, true, (389339/1000000)⟩, ⟨14, true, (407153/1000000)⟩, ⟨37, true, (338397/1000000)⟩, ⟨13, true, (166209/500000)⟩, ⟨367, true, (28043/200000)⟩, ⟨17, true, (221153/1000000)⟩, ⟨16, true, (33559/250000)⟩, ⟨179, true, (102483/1000000)⟩, ⟨36, true, (52591/500000)⟩, ⟨378, true, (21917/200000)⟩, ⟨379, true, (2573/15625)⟩, ⟨38, true, (5553/40000)⟩, ⟨126, true, (93379/1000000)⟩, ⟨246, true, (67023/500000)⟩, ⟨578, true, (3913/40000)⟩, ⟨149, true, (101119/1000000)⟩, ⟨129, true, (105003/1000000)⟩, ⟨247, true, (66957/500000)⟩, ⟨127, false, (124031/200000)⟩, ⟨37, false, (55187/100000)⟩, ⟨57, true, (91261/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 19, 20, 21, 23, 24, 26, 31, 32, 37, 47, 48, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 63, [55, 23, 5], ⟨359, true, (6176/15625)⟩⟩, ⟨.polynomial 38, [53, 52, 3], ⟨146, true, (66899/200000)⟩⟩, ⟨.polynomial 65, [13, 39], ⟨234, true, (91447/500000)⟩⟩, ⟨.polynomial 41, [13, 41], ⟨379, true, (165179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [50, 13, 11, 25, 17, 61, 57], ⟨468, true, (6391/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [51, 60, 38, 20, 18, 62, 58], ⟨478, true, (12479/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [51, 60, 25, 27, 18, 28, 7], ⟨678, true, (144511/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [39, 24, 75, 28, 76, 11, 27], ⟨169, true, (102059/1000000)⟩⟩]
def state31 : List Endpoint := [⟨169, true, (102059/1000000)⟩, ⟨678, true, (144511/1000000)⟩, ⟨478, true, (12479/100000)⟩, ⟨468, true, (6391/31250)⟩, ⟨379, true, (165179/1000000)⟩, ⟨234, true, (91447/500000)⟩, ⟨146, true, (66899/200000)⟩, ⟨359, true, (6176/15625)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [52, 60, 26, 79, 32, 65, 14], ⟨378, true, (109621/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [51, 17, 76, 16, 84, 20, 75], ⟨236, true, (127069/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [52, 37, 22, 43, 85, 21, 76], ⟨237, true, (42799/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [51, 66, 72, 0, 11, 10], ⟨579, true, (34419/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [52, 67, 73, 1, 41, 16, 61], ⟨179, true, (102491/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 67, 38, 3, 23, 9, 0], ⟨679, true, (163653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [52, 17, 73, 4, 87, 30, 83], ⟨16, true, (134287/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [50, 65, 25, 45, 88, 29, 84], ⟨17, true, (223351/1000000)⟩⟩]
def state32 : List Endpoint := [⟨17, true, (223351/1000000)⟩, ⟨16, true, (134287/1000000)⟩, ⟨679, true, (163653/1000000)⟩, ⟨179, true, (102491/1000000)⟩, ⟨579, true, (34419/250000)⟩, ⟨237, true, (42799/200000)⟩, ⟨236, true, (127069/1000000)⟩, ⟨378, true, (109621/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [47, 18, 76, 41, 82, 22, 7], ⟨368, true, (6719/62500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [51, 64, 5, 44, 26, 0, 20], ⟨367, true, (140399/1000000)⟩⟩, ⟨.polynomial 43, [39, 3, 72], ⟨13, true, (332469/1000000)⟩⟩, ⟨.polynomial 66, [40, 87, 1], ⟨37, true, (338581/1000000)⟩⟩, ⟨.polynomial 44, [91, 4, 72], ⟨14, true, (409351/1000000)⟩⟩, ⟨.polynomial 45, [93, 88, 16], ⟨48, true, (24407/62500)⟩⟩, ⟨.polynomial 46, [90, 89, 15], ⟨78, true, (330511/1000000)⟩⟩, ⟨.polynomial 47, [12, 84, 78], ⟨235, true, (79999/200000)⟩⟩]
def state33 : List Endpoint := [⟨235, true, (79999/200000)⟩, ⟨78, true, (330511/1000000)⟩, ⟨48, true, (24407/62500)⟩, ⟨14, true, (409351/1000000)⟩, ⟨37, true, (338581/1000000)⟩, ⟨13, true, (332469/1000000)⟩, ⟨367, true, (140399/1000000)⟩, ⟨368, true, (6719/62500)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 48, [14, 49, 78], ⟨123, true, (39181/125000)⟩⟩, ⟨.polynomial 51, [85, 84, 11], ⟨279, true, (349653/1000000)⟩⟩, ⟨.polynomial 52, [81, 8, 74], ⟨356, true, (326399/1000000)⟩⟩, ⟨.polynomial 53, [82, 23, 15], ⟨359, true, (79171/200000)⟩⟩, ⟨.polynomial 55, [76, 55, 21], ⟨568, true, (41917/125000)⟩⟩, ⟨.polynomial 6, [4, 86, 95, 87, 70], ⟨138, true, (10823/62500)⟩⟩, ⟨.polynomial 59, [91, 2, 30, 85, 70], ⟨579, true, (68889/500000)⟩⟩, ⟨.polynomial 11, [12, 80, 100, 87, 74], ⟨139, true, (34011/250000)⟩⟩]
def state34 : List Endpoint := [⟨139, true, (34011/250000)⟩, ⟨579, true, (68889/500000)⟩, ⟨138, true, (10823/62500)⟩, ⟨568, true, (41917/125000)⟩, ⟨359, true, (79171/200000)⟩, ⟨356, true, (326399/1000000)⟩, ⟨279, true, (349653/1000000)⟩, ⟨123, true, (39181/125000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 67, [86, 96, 24, 29, 0, 58, 68], ⟨369, true, (58213/500000)⟩⟩, ⟨.polynomial 18, [31, 94, 84, 96, 85, 95, 70], ⟨167, true, (74251/500000)⟩⟩, ⟨.polynomial 22, [96, 2, 93, 90, 34, 88, 73], ⟨569, true, (108561/500000)⟩⟩, ⟨.polynomial 62, [110, 62, 11, 12, 109, 26, 81], ⟨278, true, (104537/500000)⟩⟩, ⟨.polynomial 24, [101, 83, 64, 0, 65, 30, 71], ⟨178, true, (14667/125000)⟩⟩, ⟨.polynomial 34, [99, 96, 2], ⟨259, true, (201561/500000)⟩⟩, ⟨.polynomial 63, [93, 34, 7], ⟨359, true, (395957/1000000)⟩⟩, ⟨.polynomial 38, [91, 90, 5], ⟨146, true, (167251/500000)⟩⟩]
def state35 : List Endpoint := [⟨146, true, (167251/500000)⟩, ⟨359, true, (395957/1000000)⟩, ⟨259, true, (201561/500000)⟩, ⟨178, true, (14667/125000)⟩, ⟨278, true, (104537/500000)⟩, ⟨569, true, (108561/500000)⟩, ⟨167, true, (74251/500000)⟩, ⟨369, true, (58213/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def kept36 : List Endpoint := [⟨146, true, (167251/500000)⟩, ⟨359, true, (395957/1000000)⟩, ⟨259, true, (201561/500000)⟩, ⟨178, true, (14667/125000)⟩, ⟨167, true, (74251/500000)⟩, ⟨369, true, (58213/500000)⟩, ⟨139, true, (34011/250000)⟩, ⟨138, true, (10823/62500)⟩, ⟨568, true, (41917/125000)⟩, ⟨356, true, (326399/1000000)⟩, ⟨279, true, (349653/1000000)⟩, ⟨235, true, (79999/200000)⟩, ⟨78, true, (330511/1000000)⟩, ⟨48, true, (24407/62500)⟩, ⟨14, true, (409351/1000000)⟩, ⟨37, true, (338581/1000000)⟩, ⟨13, true, (332469/1000000)⟩, ⟨367, true, (140399/1000000)⟩, ⟨17, true, (223351/1000000)⟩, ⟨16, true, (134287/1000000)⟩, ⟨179, true, (102491/1000000)⟩, ⟨378, true, (109621/1000000)⟩, ⟨56, true, (164519/1000000)⟩, ⟨36, true, (52591/500000)⟩, ⟨38, true, (5553/40000)⟩, ⟨126, true, (93379/1000000)⟩, ⟨246, true, (67023/500000)⟩, ⟨578, true, (3913/40000)⟩, ⟨149, true, (101119/1000000)⟩, ⟨129, true, (105003/1000000)⟩, ⟨247, true, (66957/500000)⟩, ⟨127, false, (124031/200000)⟩, ⟨37, false, (55187/100000)⟩, ⟨57, true, (91261/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked36 : references state35 [0, 1, 2, 3, 6, 7, 8, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 31, 47, 61, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept36 := by decide +kernel

def steps36 : List Step := [⟨.polynomial 65, [11, 37], ⟨234, true, (92059/500000)⟩⟩, ⟨.polynomial 41, [11, 39], ⟨379, true, (165329/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [48, 11, 24, 25, 15, 59, 55], ⟨468, true, (25627/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [49, 58, 36, 18, 16, 60, 56], ⟨478, true, (31229/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [49, 58, 23, 27, 16, 25, 7], ⟨678, true, (144599/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [37, 22, 73, 28, 74, 11, 25], ⟨169, true, (51031/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [50, 58, 24, 77, 30, 63, 13], ⟨378, true, (54819/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [49, 15, 74, 29, 82, 18, 73], ⟨236, true, (63683/500000)⟩⟩]
def state36 : List Endpoint := [⟨236, true, (63683/500000)⟩, ⟨378, true, (54819/500000)⟩, ⟨169, true, (51031/500000)⟩, ⟨678, true, (144599/1000000)⟩, ⟨478, true, (31229/250000)⟩, ⟨468, true, (25627/125000)⟩, ⟨379, true, (165329/1000000)⟩, ⟨234, true, (92059/500000)⟩] ++ kept36
theorem checked36 : replayWithCorners facts clauses kept36 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [50, 35, 20, 41, 83, 19, 74], ⟨237, true, (43027/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [49, 64, 70, 0, 11, 10], ⟨579, true, (137801/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [50, 65, 71, 1, 39, 16, 59], ⟨179, true, (25623/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [50, 65, 36, 3, 21, 9, 0], ⟨679, true, (81873/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [50, 17, 71, 4, 85, 28, 81], ⟨16, true, (16787/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [48, 63, 23, 43, 86, 27, 82], ⟨17, true, (224383/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [45, 18, 74, 39, 80, 21, 7], ⟨368, true, (107527/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [49, 62, 5, 42, 24, 0, 20], ⟨367, true, (140491/1000000)⟩⟩]
def state37 : List Endpoint := [⟨367, true, (140491/1000000)⟩, ⟨368, true, (107527/1000000)⟩, ⟨17, true, (224383/1000000)⟩, ⟨16, true, (16787/125000)⟩, ⟨679, true, (81873/500000)⟩, ⟨179, true, (25623/250000)⟩, ⟨579, true, (137801/1000000)⟩, ⟨237, true, (43027/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 43, [39, 3, 70], ⟨13, true, (166239/500000)⟩⟩, ⟨.polynomial 66, [40, 85, 1], ⟨37, true, (338673/1000000)⟩⟩, ⟨.polynomial 44, [89, 4, 70], ⟨14, true, (410383/1000000)⟩⟩, ⟨.polynomial 45, [91, 86, 16], ⟨48, true, (48877/125000)⟩⟩, ⟨.polynomial 46, [88, 87, 15], ⟨78, true, (330599/1000000)⟩⟩, ⟨.polynomial 47, [12, 82, 76], ⟨235, true, (80227/200000)⟩⟩, ⟨.polynomial 48, [14, 47, 76], ⟨123, true, (62749/200000)⟩⟩, ⟨.polynomial 51, [83, 82, 11], ⟨279, true, (174873/500000)⟩⟩]
def state38 : List Endpoint := [⟨279, true, (174873/500000)⟩, ⟨123, true, (62749/200000)⟩, ⟨235, true, (80227/200000)⟩, ⟨78, true, (330599/1000000)⟩, ⟨48, true, (48877/125000)⟩, ⟨14, true, (410383/1000000)⟩, ⟨37, true, (338673/1000000)⟩, ⟨13, true, (166239/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 52, [79, 8, 72], ⟨356, true, (326491/1000000)⟩⟩, ⟨.polynomial 53, [80, 23, 15], ⟨359, true, (39613/100000)⟩⟩, ⟨.polynomial 55, [74, 53, 21], ⟨568, true, (5241/15625)⟩⟩, ⟨.polynomial 6, [4, 84, 93, 85, 68], ⟨138, true, (43307/250000)⟩⟩, ⟨.polynomial 59, [89, 2, 30, 83, 68], ⟨579, true, (137831/1000000)⟩⟩, ⟨.polynomial 11, [12, 78, 98, 85, 72], ⟨139, true, (68023/500000)⟩⟩, ⟨.polynomial 67, [84, 94, 24, 29, 0, 56, 66], ⟨369, true, (11657/100000)⟩⟩, ⟨.polynomial 18, [31, 92, 82, 94, 83, 93, 68], ⟨167, true, (148503/1000000)⟩⟩]
def state39 : List Endpoint := [⟨167, true, (148503/1000000)⟩, ⟨369, true, (11657/100000)⟩, ⟨139, true, (68023/500000)⟩, ⟨579, true, (137831/1000000)⟩, ⟨138, true, (43307/250000)⟩, ⟨568, true, (5241/15625)⟩, ⟨359, true, (39613/100000)⟩, ⟨356, true, (326491/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def kept40 : List Endpoint := [⟨167, true, (148503/1000000)⟩, ⟨369, true, (11657/100000)⟩, ⟨139, true, (68023/500000)⟩, ⟨579, true, (137831/1000000)⟩, ⟨138, true, (43307/250000)⟩, ⟨568, true, (5241/15625)⟩, ⟨356, true, (326491/1000000)⟩, ⟨279, true, (174873/500000)⟩, ⟨235, true, (80227/200000)⟩, ⟨78, true, (330599/1000000)⟩, ⟨48, true, (48877/125000)⟩, ⟨14, true, (410383/1000000)⟩, ⟨37, true, (338673/1000000)⟩, ⟨13, true, (166239/500000)⟩, ⟨367, true, (140491/1000000)⟩, ⟨17, true, (224383/1000000)⟩, ⟨16, true, (16787/125000)⟩, ⟨179, true, (25623/250000)⟩, ⟨378, true, (54819/500000)⟩, ⟨478, true, (31229/250000)⟩, ⟨379, true, (165329/1000000)⟩, ⟨259, true, (201561/500000)⟩, ⟨56, true, (164519/1000000)⟩, ⟨36, true, (52591/500000)⟩, ⟨38, true, (5553/40000)⟩, ⟨126, true, (93379/1000000)⟩, ⟨246, true, (67023/500000)⟩, ⟨578, true, (3913/40000)⟩, ⟨149, true, (101119/1000000)⟩, ⟨129, true, (105003/1000000)⟩, ⟨247, true, (66957/500000)⟩, ⟨127, false, (124031/200000)⟩, ⟨37, false, (55187/100000)⟩, ⟨57, true, (91261/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked40 : references state39 [0, 1, 2, 3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 25, 28, 30, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept40 := by decide +kernel

def steps40 : List Step := [⟨.polynomial 22, [61, 2, 58, 55, 21, 53, 39], ⟨569, true, (27141/125000)⟩⟩, ⟨.polynomial 62, [74, 28, 9, 10, 73, 19, 46], ⟨278, true, (209557/1000000)⟩⟩, ⟨.polynomial 24, [65, 48, 30, 0, 31, 21, 37], ⟨178, true, (117409/1000000)⟩⟩, ⟨.polynomial 34, [64, 61, 2], ⟨259, true, (50391/125000)⟩⟩, ⟨.polynomial 63, [58, 24, 7], ⟨359, true, (1238/3125)⟩⟩, ⟨.polynomial 65, [13, 42], ⟨234, true, (184643/1000000)⟩⟩, ⟨.polynomial 41, [13, 44], ⟨379, true, (165373/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 13, 29, 30, 17, 63, 59], ⟨468, true, (102619/500000)⟩⟩]
def state40 : List Endpoint := [⟨468, true, (102619/500000)⟩, ⟨379, true, (165373/1000000)⟩, ⟨234, true, (184643/1000000)⟩, ⟨359, true, (1238/3125)⟩, ⟨259, true, (50391/125000)⟩, ⟨178, true, (117409/1000000)⟩, ⟨278, true, (209557/1000000)⟩, ⟨569, true, (27141/125000)⟩] ++ kept40
theorem checked40 : replayWithCorners facts clauses kept40 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [53, 62, 41, 20, 18, 64, 60], ⟨478, true, (12497/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [53, 62, 25, 32, 18, 27, 6], ⟨678, true, (144637/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [42, 24, 76, 33, 77, 12, 27], ⟨169, true, (102063/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [54, 62, 26, 80, 35, 67, 15], ⟨378, true, (54823/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [54, 17, 77, 34, 85, 20, 76], ⟨236, true, (63747/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [55, 40, 22, 46, 86, 21, 77], ⟨237, true, (215621/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [54, 68, 74, 0, 10, 9], ⟨579, true, (137837/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [55, 69, 75, 1, 44, 17, 63], ⟨179, true, (102493/1000000)⟩⟩]
def state41 : List Endpoint := [⟨179, true, (102493/1000000)⟩, ⟨579, true, (137837/1000000)⟩, ⟨237, true, (215621/1000000)⟩, ⟨236, true, (63747/500000)⟩, ⟨378, true, (54823/500000)⟩, ⟨169, true, (102063/1000000)⟩, ⟨678, true, (144637/1000000)⟩, ⟨478, true, (12497/100000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [55, 69, 41, 3, 23, 9, 0], ⟨679, true, (163773/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [55, 18, 75, 4, 88, 30, 84], ⟨16, true, (67149/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [53, 67, 25, 48, 89, 29, 85], ⟨17, true, (112423/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [50, 19, 78, 44, 83, 23, 7], ⟨368, true, (107537/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [54, 66, 5, 47, 26, 0, 21], ⟨367, true, (140533/1000000)⟩⟩, ⟨.polynomial 66, [44, 87, 0], ⟨37, true, (67743/200000)⟩⟩, ⟨.polynomial 44, [91, 3, 73], ⟨14, true, (205423/500000)⟩⟩, ⟨.polynomial 45, [93, 88, 15], ⟨48, true, (195619/500000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (195619/500000)⟩, ⟨14, true, (205423/500000)⟩, ⟨37, true, (67743/200000)⟩, ⟨367, true, (140533/1000000)⟩, ⟨368, true, (107537/1000000)⟩, ⟨17, true, (112423/500000)⟩, ⟨16, true, (67149/500000)⟩, ⟨679, true, (163773/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 46, [90, 89, 14], ⟨78, true, (330637/1000000)⟩⟩, ⟨.polynomial 47, [11, 85, 79], ⟨235, true, (401621/1000000)⟩⟩, ⟨.polynomial 48, [13, 51, 79], ⟨123, true, (313873/1000000)⟩⟩, ⟨.polynomial 51, [86, 85, 10], ⟨279, true, (349773/1000000)⟩⟩, ⟨.polynomial 52, [82, 7, 75], ⟨356, true, (326533/1000000)⟩⟩, ⟨.polynomial 53, [83, 22, 14], ⟨359, true, (39621/100000)⟩⟩, ⟨.polynomial 55, [77, 57, 20], ⟨568, true, (167731/500000)⟩⟩, ⟨.polynomial 6, [4, 87, 95, 88, 72], ⟨138, true, (173253/1000000)⟩⟩]
def state43 : List Endpoint := [⟨138, true, (173253/1000000)⟩, ⟨568, true, (167731/500000)⟩, ⟨359, true, (39621/100000)⟩, ⟨356, true, (326533/1000000)⟩, ⟨279, true, (349773/1000000)⟩, ⟨123, true, (313873/1000000)⟩, ⟨235, true, (401621/1000000)⟩, ⟨78, true, (330637/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨138, true, (173253/1000000)⟩, ⟨568, true, (167731/500000)⟩, ⟨359, true, (39621/100000)⟩, ⟨356, true, (326533/1000000)⟩, ⟨279, true, (349773/1000000)⟩, ⟨235, true, (401621/1000000)⟩, ⟨78, true, (330637/1000000)⟩, ⟨48, true, (195619/500000)⟩, ⟨14, true, (205423/500000)⟩, ⟨37, true, (67743/200000)⟩, ⟨17, true, (112423/500000)⟩, ⟨16, true, (67149/500000)⟩, ⟨179, true, (102493/1000000)⟩, ⟨378, true, (54823/500000)⟩, ⟨169, true, (102063/1000000)⟩, ⟨478, true, (12497/100000)⟩, ⟨379, true, (165373/1000000)⟩, ⟨234, true, (184643/1000000)⟩, ⟨259, true, (50391/125000)⟩, ⟨167, true, (148503/1000000)⟩, ⟨139, true, (68023/500000)⟩, ⟨56, true, (164519/1000000)⟩, ⟨36, true, (52591/500000)⟩, ⟨38, true, (5553/40000)⟩, ⟨126, true, (93379/1000000)⟩, ⟨246, true, (67023/500000)⟩, ⟨578, true, (3913/40000)⟩, ⟨149, true, (101119/1000000)⟩, ⟨129, true, (105003/1000000)⟩, ⟨247, true, (66957/500000)⟩, ⟨127, false, (124031/200000)⟩, ⟨57, true, (91261/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨239, false, (269643/500000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 13, 14, 16, 20, 21, 23, 25, 26, 28, 32, 34, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.polynomial 59, [58, 2, 18, 52, 38], ⟨579, true, (68923/500000)⟩⟩, ⟨.polynomial 67, [52, 61, 15, 18, 21, 26, 35], ⟨369, true, (14579/125000)⟩⟩, ⟨.polynomial 22, [61, 22, 58, 55, 20, 53, 39], ⟨569, true, (217129/1000000)⟩⟩, ⟨.polynomial 62, [74, 29, 8, 9, 73, 16, 46], ⟨278, true, (209763/1000000)⟩⟩, ⟨.polynomial 24, [65, 48, 31, 0, 32, 19, 37], ⟨178, true, (117441/1000000)⟩⟩, ⟨.polynomial 34, [64, 61, 2], ⟨259, true, (403129/1000000)⟩⟩, ⟨.polynomial 63, [58, 22, 5], ⟨359, true, (396219/1000000)⟩⟩, ⟨.polynomial 65, [12, 42], ⟨234, true, (92433/500000)⟩⟩]
def state44 : List Endpoint := [⟨234, true, (92433/500000)⟩, ⟨359, true, (396219/1000000)⟩, ⟨259, true, (403129/1000000)⟩, ⟨178, true, (117441/1000000)⟩, ⟨278, true, (209763/1000000)⟩, ⟨569, true, (217129/1000000)⟩, ⟨369, true, (14579/125000)⟩, ⟨579, true, (68923/500000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 41, [12, 44], ⟨379, true, (82693/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 12, 30, 31, 16, 63, 59], ⟨468, true, (25667/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [53, 62, 41, 19, 17, 64, 60], ⟨478, true, (62497/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [53, 62, 22, 33, 17, 24, 6], ⟨678, true, (144653/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [53, 61, 22, 79, 35, 66, 12], ⟨378, true, (109649/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 14, 76, 34, 84, 18, 75], ⟨236, true, (31887/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [54, 40, 20, 45, 85, 19, 76], ⟨237, true, (53957/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [53, 67, 73, 0, 9, 8], ⟨579, true, (137847/1000000)⟩⟩]
def state45 : List Endpoint := [⟨579, true, (137847/1000000)⟩, ⟨237, true, (53957/250000)⟩, ⟨236, true, (31887/250000)⟩, ⟨378, true, (109649/1000000)⟩, ⟨678, true, (144653/1000000)⟩, ⟨478, true, (62497/500000)⟩, ⟨468, true, (25667/125000)⟩, ⟨379, true, (82693/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [53, 67, 40, 2, 20, 7, 28], ⟨679, true, (163781/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [50, 64, 21, 46, 86, 25, 82], ⟨17, true, (225049/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [48, 37, 75, 42, 80, 18, 5], ⟨368, true, (107541/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [51, 63, 3, 45, 22, 0, 17], ⟨367, true, (17569/125000)⟩⟩, ⟨.polynomial 44, [87, 2, 69], ⟨14, true, (411049/1000000)⟩⟩, ⟨.polynomial 45, [89, 84, 11], ⟨48, true, (48917/125000)⟩⟩, ⟨.polynomial 46, [86, 85, 10], ⟨78, true, (330653/1000000)⟩⟩, ⟨.polynomial 47, [8, 81, 75], ⟨235, true, (100457/250000)⟩⟩]
def state46 : List Endpoint := [⟨235, true, (100457/250000)⟩, ⟨78, true, (330653/1000000)⟩, ⟨48, true, (48917/125000)⟩, ⟨14, true, (411049/1000000)⟩, ⟨367, true, (17569/125000)⟩, ⟨368, true, (107541/1000000)⟩, ⟨17, true, (225049/1000000)⟩, ⟨679, true, (163781/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨235, true, (100457/250000)⟩, ⟨78, true, (330653/1000000)⟩, ⟨48, true, (48917/125000)⟩, ⟨14, true, (411049/1000000)⟩, ⟨367, true, (17569/125000)⟩, ⟨17, true, (225049/1000000)⟩, ⟨679, true, (163781/1000000)⟩, ⟨579, true, (137847/1000000)⟩, ⟨236, true, (31887/250000)⟩, ⟨378, true, (109649/1000000)⟩, ⟨478, true, (62497/500000)⟩, ⟨379, true, (82693/500000)⟩, ⟨234, true, (92433/500000)⟩, ⟨259, true, (403129/1000000)⟩, ⟨16, true, (67149/500000)⟩, ⟨169, true, (102063/1000000)⟩, ⟨167, true, (148503/1000000)⟩, ⟨139, true, (68023/500000)⟩, ⟨56, true, (164519/1000000)⟩, ⟨36, true, (52591/500000)⟩, ⟨38, true, (5553/40000)⟩, ⟨126, true, (93379/1000000)⟩, ⟨246, true, (67023/500000)⟩, ⟨578, true, (3913/40000)⟩, ⟨149, true, (101119/1000000)⟩, ⟨129, true, (105003/1000000)⟩, ⟨247, true, (66957/500000)⟩, ⟨127, false, (124031/200000)⟩, ⟨57, true, (91261/500000)⟩, ⟨589, false, (321945349457/500000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨58, false, (415381/500000)⟩, ⟨14, false, (352113/500000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨35, false, (433451/500000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (182203409029/500000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 6, 7, 8, 10, 11, 13, 15, 16, 18, 35, 38, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 48, [8, 21, 45], ⟨123, true, (313927/1000000)⟩⟩, ⟨.polynomial 51, [51, 50, 7], ⟨279, true, (349781/1000000)⟩⟩, ⟨.polynomial 52, [48, 6, 41], ⟨356, true, (40819/125000)⟩⟩, ⟨.polynomial 53, [49, 14, 10], ⟨359, true, (396233/1000000)⟩⟩, ⟨.polynomial 6, [3, 51, 58, 52, 37], ⟨138, true, (10829/62500)⟩⟩, ⟨.polynomial 59, [56, 1, 18, 51, 37], ⟨579, true, (2757/20000)⟩⟩, ⟨.polynomial 67, [51, 58, 21, 18, 23, 28, 37], ⟨369, true, (58329/500000)⟩⟩, ⟨.polynomial 62, [70, 30, 7, 8, 69, 16, 44], ⟨278, true, (4197/20000)⟩⟩]
def state47 : List Endpoint := [⟨278, true, (4197/20000)⟩, ⟨369, true, (58329/500000)⟩, ⟨579, true, (2757/20000)⟩, ⟨138, true, (10829/62500)⟩, ⟨359, true, (396233/1000000)⟩, ⟨356, true, (40819/125000)⟩, ⟨279, true, (349781/1000000)⟩, ⟨123, true, (313927/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 24, [61, 46, 32, 0, 33, 18, 38], ⟨178, true, (58727/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [46, 6, 27, 28, 11, 56, 53], ⟨468, true, (205379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [46, 55, 24, 29, 11, 19, 1], ⟨678, true, (7233/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [46, 54, 16, 70, 31, 58, 6], ⟨378, true, (109651/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [46, 35, 13, 40, 75, 12, 66], ⟨237, true, (215917/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 54, 11, 39, 74, 16, 70], ⟨17, true, (14071/62500)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [41, 30, 64, 35, 68, 9, 2], ⟨368, true, (107543/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [44, 53, 9, 38, 12, 0, 8], ⟨367, true, (1757/12500)⟩⟩]
def state48 : List Endpoint := [⟨367, true, (1757/12500)⟩, ⟨368, true, (107543/1000000)⟩, ⟨17, true, (14071/62500)⟩, ⟨237, true, (215917/1000000)⟩, ⟨378, true, (109651/1000000)⟩, ⟨678, true, (7233/50000)⟩, ⟨468, true, (205379/1000000)⟩, ⟨178, true, (58727/500000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨367, true, (1757/12500)⟩, ⟨17, true, (14071/62500)⟩, ⟨237, true, (215917/1000000)⟩, ⟨678, true, (7233/50000)⟩, ⟨468, true, (205379/1000000)⟩, ⟨36, true, (52591/500000)⟩, ⟨57, true, (91261/500000)⟩, ⟨35, false, (433451/500000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 2, 3, 5, 6, 35, 44, 53, 56, 58, 59, 60, 61, 62, 63, 65, 67, 68, 70, 71, 72, 73, 74, 75, 76, 79] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 66, [5, 20, 0], ⟨37, true, (169371/500000)⟩⟩, ⟨.polynomial 44, [24, 2, 11], ⟨14, true, (6424/15625)⟩⟩, ⟨.polynomial 45, [26, 21, 6], ⟨48, true, (391379/1000000)⟩⟩, ⟨.polynomial 46, [23, 22, 6], ⟨78, true, (16533/50000)⟩⟩, ⟨.polynomial 47, [6, 20, 17], ⟨235, true, (401917/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [12, 18, 11, 4, 2, 19, 16], ⟨478, true, (125009/1000000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (125009/1000000)⟩, ⟨235, true, (401917/1000000)⟩, ⟨78, true, (16533/50000)⟩, ⟨48, true, (391379/1000000)⟩, ⟨14, true, (6424/15625)⟩, ⟨37, true, (169371/500000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-391379/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-6424/15625),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-401917/1000000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-125009/1000000),[])]
def factor12 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-16533/50000),[])]
def factor18 : Polynomial := [(1,[2]),(-1,[4])]
def factor19 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor26 : Polynomial := [(-1,[6]), (1,[1])]
def factor27 : Polynomial := [(1,[4]),(-1,[3])]
def factor28 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor29 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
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
  · have he := hb (⟨48, true, (391379/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((391379/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (6424/15625)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((6424/15625):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨235, true, (401917/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((401917/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (125009/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((125009/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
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
  · have he := hb (⟨78, true, (16533/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((16533/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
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
  · have he := p.projected_budgets.2.t7
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((178007/1000000),(461821/1000000)), ((173873/500000),(115847/250000)), ((744193/1000000),(54043/62500)), ((570329/1000000),(54043/62500)), ((113393/200000),(54043/62500)), ((622179/1000000),(872761/1000000)), ((173873/500000),(115847/250000)), ((27081/100000),(209911/500000)), ((275401/500000),(48261/62500)), ((50847/100000),(12121/15625)), ((452117/500000),1), ((178007/1000000),(405061/1000000)), ((6693/50000),(150177/500000)), ((777163/1000000),1)]

def box0 : Box := [((3449/20000),(57791/125000)), ((5119/15625),(103447/200000)), ((668173/1000000),(433451/500000)), ((560617/1000000),(433451/500000)), ((545007/1000000),(433451/500000)), ((291793/500000),(109183/125000)), ((5119/15625),(126229/250000)), ((32741/125000),(55811/125000)), ((33167/62500),(866961/1000000)), ((58123/125000),(194423/250000)), ((839901/1000000),1), ((3449/20000),(417493/1000000)), ((16583/125000),(15213/50000)), ((374487/500000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(3449/20000)⟩, ⟨1,3,true,(560617/1000000)⟩, ⟨1,11,false,(475523/1000000)⟩, ⟨2,11,false,(417493/1000000)⟩, ⟨3,0,false,(57791/125000)⟩, ⟨3,5,true,(291793/500000)⟩, ⟨4,12,true,(16583/125000)⟩, ⟨5,11,true,(3449/20000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((3449/20000),(57791/125000)), ((5119/15625),(92997/200000)), ((729533/1000000),(433041/500000)), ((560617/1000000),(433451/500000)), ((545007/1000000),(433451/500000)), ((148501/250000),(873339/1000000)), ((5119/15625),(126229/250000)), ((32741/125000),(55811/125000)), ((33167/62500),(866961/1000000)), ((58123/125000),(194423/250000)), ((445307/500000),1), ((3449/20000),(417493/1000000)), ((16583/125000),(151341/500000)), ((758689/1000000),1)]
def cutGroup1 : List Cut := [⟨6,1,false,(92997/200000)⟩, ⟨6,2,true,(729533/1000000)⟩, ⟨7,12,false,(151341/500000)⟩, ⟨7,13,true,(758689/1000000)⟩, ⟨8,2,false,(433041/500000)⟩, ⟨8,10,true,(445307/500000)⟩, ⟨9,5,false,(873339/1000000)⟩, ⟨10,5,true,(148501/250000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((3449/20000),(57791/125000)), ((5119/15625),(92997/200000)), ((729533/1000000),(433041/500000)), ((560617/1000000),(433451/500000)), ((545007/1000000),(433451/500000)), ((148501/250000),(873339/1000000)), ((67139/200000),(499843/1000000)), ((5309/20000),(217799/500000)), ((33167/62500),(19343/25000)), ((11657/25000),(194231/250000)), ((445307/500000),1), ((3449/20000),(417493/1000000)), ((16583/125000),(151341/500000)), ((758689/1000000),1)]
def cutGroup2 : List Cut := [⟨10,6,false,(499843/1000000)⟩, ⟨10,7,false,(217799/500000)⟩, ⟨11,8,false,(819989/1000000)⟩, ⟨12,9,true,(11657/25000)⟩, ⟨13,9,false,(194231/250000)⟩, ⟨14,7,true,(5309/20000)⟩, ⟨15,6,true,(67139/200000)⟩, ⟨16,8,false,(19343/25000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((21589/125000),(57791/125000)), ((5119/15625),(92997/200000)), ((729533/1000000),(866031/1000000)), ((560617/1000000),(433451/500000)), ((545007/1000000),(866031/1000000)), ((148501/250000),(218297/250000)), ((67139/200000),(499843/1000000)), ((5309/20000),(217799/500000)), ((33167/62500),(19343/25000)), ((50311/100000),(194231/250000)), ((445307/500000),1), ((21589/125000),(417493/1000000)), ((66383/500000),(151341/500000)), ((758689/1000000),1)]
def cutGroup3 : List Cut := [⟨17,9,true,(50311/100000)⟩, ⟨18,4,false,(433041/500000)⟩, ⟨19,0,true,(21589/125000)⟩, ⟨20,11,true,(21589/125000)⟩, ⟨21,2,false,(866031/1000000)⟩, ⟨22,4,false,(866031/1000000)⟩, ⟨23,5,false,(218297/250000)⟩, ⟨24,12,true,(66383/500000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((548/3125),(57791/125000)), ((67139/200000),(92997/200000)), ((729533/1000000),(866031/1000000)), ((564091/1000000),(866031/1000000)), ((560617/1000000),(866031/1000000)), ((148501/250000),(218297/250000)), ((67139/200000),(92997/200000)), ((5309/20000),(217799/500000)), ((538751/1000000),(19343/25000)), ((50311/100000),(194231/250000)), ((445307/500000),1), ((21589/125000),(408389/1000000)), ((66383/500000),(151341/500000)), ((758689/1000000),1)]
def cutGroup4 : List Cut := [⟨25,8,true,(538751/1000000)⟩, ⟨26,1,true,(67139/200000)⟩, ⟨26,6,false,(92997/200000)⟩, ⟨27,3,false,(866031/1000000)⟩, ⟨27,4,true,(560617/1000000)⟩, ⟨0,0,true,(548/3125)⟩, ⟨1,3,true,(564091/1000000)⟩, ⟨2,11,false,(408389/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((548/3125),(115513/250000)), ((67139/200000),(232057/500000)), ((184403/250000),(865349/1000000)), ((564091/1000000),(866031/1000000)), ((560617/1000000),(866031/1000000)), ((148501/250000),(218297/250000)), ((67139/200000),(92997/200000)), ((5309/20000),(217799/500000)), ((538751/1000000),(19343/25000)), ((50311/100000),(194231/250000)), ((445307/500000),1), ((548/3125),(408389/1000000)), ((13327/100000),(301407/1000000)), ((760383/1000000),1)]
def cutGroup5 : List Cut := [⟨3,0,false,(115513/250000)⟩, ⟨4,12,true,(13327/100000)⟩, ⟨5,11,true,(548/3125)⟩, ⟨6,1,false,(232057/500000)⟩, ⟨6,2,true,(184403/250000)⟩, ⟨7,12,false,(301407/1000000)⟩, ⟨7,13,true,(760383/1000000)⟩, ⟨8,2,false,(865349/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((548/3125),(115513/250000)), ((67139/200000),(232057/500000)), ((184403/250000),(865349/1000000)), ((564091/1000000),(866031/1000000)), ((560617/1000000),(866031/1000000)), ((304639/500000),(873083/1000000)), ((85569/250000),(92997/200000)), ((6709/25000),(426917/1000000)), ((538751/1000000),(19343/25000)), ((50311/100000),(194071/250000)), ((56133/62500),1), ((548/3125),(408389/1000000)), ((13327/100000),(301407/1000000)), ((763867/1000000),1)]
def cutGroup6 : List Cut := [⟨8,10,true,(56133/62500)⟩, ⟨9,5,false,(873083/1000000)⟩, ⟨9,13,true,(763867/1000000)⟩, ⟨10,5,true,(304639/500000)⟩, ⟨10,7,false,(426917/1000000)⟩, ⟨13,9,false,(194071/250000)⟩, ⟨14,7,true,(6709/25000)⟩, ⟨15,6,true,(85569/250000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((87793/500000),(115513/250000)), ((67139/200000),(232057/500000)), ((184403/250000),(173061/200000)), ((564091/1000000),(866031/1000000)), ((560617/1000000),(173061/200000)), ((304639/500000),(873083/1000000)), ((85569/250000),(92997/200000)), ((6709/25000),(426917/1000000)), ((54251/100000),(772879/1000000)), ((25301/50000),(194071/250000)), ((56133/62500),1), ((87793/500000),(408389/1000000)), ((13327/100000),(301407/1000000)), ((763867/1000000),1)]
def cutGroup7 : List Cut := [⟨16,8,false,(772879/1000000)⟩, ⟨17,9,true,(25301/50000)⟩, ⟨28,8,true,(54251/100000)⟩, ⟨18,4,false,(865349/1000000)⟩, ⟨19,0,true,(87793/500000)⟩, ⟨20,11,true,(87793/500000)⟩, ⟨21,2,false,(173061/200000)⟩, ⟨22,4,false,(173061/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((87793/500000),(115513/250000)), ((85569/250000),(232057/500000)), ((184403/250000),(173061/200000)), ((282793/500000),(173061/200000)), ((564091/1000000),(173061/200000)), ((304639/500000),(872957/1000000)), ((85569/250000),(232057/500000)), ((6709/25000),(426917/1000000)), ((136333/250000),(772879/1000000)), ((25301/50000),(194071/250000)), ((56133/62500),1), ((87793/500000),(408389/1000000)), ((133357/1000000),(301407/1000000)), ((763867/1000000),1)]
def cutGroup8 : List Cut := [⟨23,5,false,(872957/1000000)⟩, ⟨24,12,true,(133357/1000000)⟩, ⟨25,8,true,(136333/250000)⟩, ⟨26,1,true,(85569/250000)⟩, ⟨26,6,false,(232057/500000)⟩, ⟨27,3,false,(173061/200000)⟩, ⟨27,4,true,(564091/1000000)⟩, ⟨29,3,true,(282793/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((17781/100000),(461821/1000000)), ((85569/250000),(115847/250000)), ((744193/1000000),(173061/200000)), ((113393/200000),(173061/200000)), ((564091/1000000),(173061/200000)), ((304639/500000),(872957/1000000)), ((85569/250000),(232057/500000)), ((6709/25000),(426917/1000000)), ((136333/250000),(772879/1000000)), ((25301/50000),(194071/250000)), ((56133/62500),1), ((17781/100000),(405061/1000000)), ((16723/125000),(301407/1000000)), ((763867/1000000),1)]
def cutGroup9 : List Cut := [⟨0,0,true,(17781/100000)⟩, ⟨1,3,true,(113393/200000)⟩, ⟨2,11,false,(405061/1000000)⟩, ⟨3,0,false,(461821/1000000)⟩, ⟨4,12,true,(16723/125000)⟩, ⟨5,11,true,(17781/100000)⟩, ⟨6,1,false,(115847/250000)⟩, ⟨6,2,true,(744193/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((17781/100000),(461821/1000000)), ((85569/250000),(115847/250000)), ((744193/1000000),(864727/1000000)), ((113393/200000),(173061/200000)), ((564091/1000000),(173061/200000)), ((622179/1000000),(218217/250000)), ((85569/250000),(232057/500000)), ((6709/25000),(209911/500000)), ((136333/250000),(772879/1000000)), ((25301/50000),(12121/15625)), ((452117/500000),1), ((17781/100000),(405061/1000000)), ((16723/125000),(150177/500000)), ((777163/1000000),1)]
def cutGroup10 : List Cut := [⟨7,12,false,(150177/500000)⟩, ⟨8,2,false,(864727/1000000)⟩, ⟨8,10,true,(452117/500000)⟩, ⟨9,5,false,(218217/250000)⟩, ⟨9,13,true,(777163/1000000)⟩, ⟨10,5,true,(622179/1000000)⟩, ⟨10,7,false,(209911/500000)⟩, ⟨13,9,false,(12121/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((178007/1000000),(461821/1000000)), ((85569/250000),(115847/250000)), ((744193/1000000),(864727/1000000)), ((113393/200000),(173061/200000)), ((564091/1000000),(864727/1000000)), ((622179/1000000),(218217/250000)), ((173873/500000),(232057/500000)), ((27081/100000),(209911/500000)), ((274031/500000),(48261/62500)), ((50847/100000),(12121/15625)), ((452117/500000),1), ((178007/1000000),(405061/1000000)), ((16723/125000),(150177/500000)), ((777163/1000000),1)]
def cutGroup11 : List Cut := [⟨14,7,true,(27081/100000)⟩, ⟨15,6,true,(173873/500000)⟩, ⟨16,8,false,(48261/62500)⟩, ⟨17,9,true,(50847/100000)⟩, ⟨28,8,true,(274031/500000)⟩, ⟨18,4,false,(864727/1000000)⟩, ⟨19,0,true,(178007/1000000)⟩, ⟨20,11,true,(178007/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((178007/1000000),(461821/1000000)), ((173873/500000),(115847/250000)), ((744193/1000000),(54043/62500)), ((113393/200000),(54043/62500)), ((564091/1000000),(54043/62500)), ((622179/1000000),(872761/1000000)), ((173873/500000),(115847/250000)), ((27081/100000),(209911/500000)), ((275401/500000),(48261/62500)), ((50847/100000),(12121/15625)), ((452117/500000),1), ((178007/1000000),(405061/1000000)), ((6693/50000),(150177/500000)), ((777163/1000000),1)]
def cutGroup12 : List Cut := [⟨21,2,false,(54043/62500)⟩, ⟨22,4,false,(54043/62500)⟩, ⟨23,5,false,(872761/1000000)⟩, ⟨24,12,true,(6693/50000)⟩, ⟨25,8,true,(275401/500000)⟩, ⟨26,1,true,(173873/500000)⟩, ⟨26,6,false,(115847/250000)⟩, ⟨27,3,false,(54043/62500)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨27,4,true,(113393/200000)⟩, ⟨29,3,true,(570329/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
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
  have hbox := refineBox_sound hbox hf cutCheck13
  exact hbox

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hHQR hQRS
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
  have hstate35 := replayWithCorners_sound hs hx hr hstate34 checked35
  have hkept36 := retain_endpoints hstate35 retainChecked36
  have hstate36 := replayWithCorners_sound hs hx hr hkept36 checked36
  have hstate37 := replayWithCorners_sound hs hx hr hstate36 checked37
  have hstate38 := replayWithCorners_sound hs hx hr hstate37 checked38
  have hstate39 := replayWithCorners_sound hs hx hr hstate38 checked39
  have hkept40 := retain_endpoints hstate39 retainChecked40
  have hstate40 := replayWithCorners_sound hs hx hr hkept40 checked40
  have hstate41 := replayWithCorners_sound hs hx hr hstate40 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hkept44 := retain_endpoints hstate43 retainChecked44
  have hstate44 := replayWithCorners_sound hs hx hr hkept44 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hkept49 := retain_endpoints hstate48 retainChecked49
  have hstate49 := replayWithCorners_sound hs hx hr hkept49 checked49
  exact coordinate_bounds p hbox hs hstate49


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-289087789699/1000000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-14410113159/125000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-36722566693/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-39701487771/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,9) true) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((5627530261/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (2,5,6) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-145003025733/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,1,7) false) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-51930225559/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,6,8) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-6192436847/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,7,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-75416412231/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,9) true) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-25800098323/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((37999964511/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((1346954551/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,7,9) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-891651661/5000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,1,6) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-21629122693/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,6,9) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-51459610137/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (5,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((11422947599/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-38923768583/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (6,8,9) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  let tb19 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,5) true) :: tb17
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht17 (by rfl)
  have hf19 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht19 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht19 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb20 := (Bracket.fact (0,4,7) true) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    List.forall_mem_cons.mpr ⟨hf19,ht19⟩
  have hf20 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb21 := (Bracket.fact (0,4,6) false) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb22 := (Bracket.fact (2,5,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨589, false, (157722005087/250000000000)⟩, ⟨158, false, (5952274987/7812500000)⟩, ⟨478, false, (154227865919/500000000000)⟩, ⟨456, false, (409956838599/1000000000000)⟩, ⟨349, false, (48972163819/62500000000)⟩, ⟨279, false, (2306057739/3906250000)⟩, ⟨259, false, (182707/250000)⟩, ⟨258, false, (613231483467/1000000000000)⟩, ⟨125, false, (8136269893/10000000000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨245, false, (527227046949/1000000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨49, false, (19236919427/25000000000)⟩, ⟨48, false, (686681/1000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨45, false, (59956015727/100000000000)⟩, ⟨39, false, (382116298831/500000000000)⟩, ⟨37, false, (20447148259/31250000000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨34, false, (50635953781/62500000000)⟩, ⟨25, false, (6487167673/10000000000)⟩, ⟨23, false, (119367335691/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨569, true, (21166346491/200000000000)⟩, ⟨568, true, (279/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (190111680213/500000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (26363221689/200000000000)⟩, ⟨379, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (3570504151/20000000000)⟩, ⟨137, true, (82860224057/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨349, true, (213507762871/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (45885265703/200000000000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨345, true, (8457/62500)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (484139458201/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨247, true, (93/1000)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (2855618367/20000000000)⟩, ⟨236, true, (93/1000)⟩, ⟨234, true, (32030246969/200000000000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨57, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (234985143073/500000000000)⟩, ⟨29, true, (10717392387/62500000000)⟩, ⟨28, true, (80479990819/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨24, true, (78608851553/250000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (157722005087/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((157722005087/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (5952274987/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((5952274987/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,7,8) true (154227865919/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 7 8 true
              [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10])] ((154227865919/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (409956838599/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((409956838599/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (48972163819/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((48972163819/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,7,9) true (2306057739/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 7 9 true
              [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9])] ((2306057739/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (182707/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((182707/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (613231483467/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((613231483467/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,1) true (8136269893/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((8136269893/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (26162458049/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((26162458049/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (434976823271/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((434976823271/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (527227046949/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((527227046949/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (258471/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((258471/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (225583408431/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((225583408431/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (258471/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((258471/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (13968548253/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((13968548253/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (821993/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((821993/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (18773295211/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((18773295211/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (19236919427/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((19236919427/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (686681/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((686681/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (347377/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((347377/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (59956015727/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((59956015727/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (382116298831/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((382116298831/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (20447148259/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((20447148259/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (18773295211/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((18773295211/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (54043/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((54043/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (50635953781/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((50635953781/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (6487167673/10000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((6487167673/10000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,3) true (119367335691/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 3 true
              [(-1,[0, 1]), (1,[0, 2])] ((119367335691/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,6,9) false (21166346491/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 9 true
              [(1,[6, 13]), (-1,[6]), (-1,[4, 13]), (-1,[7, 12]), (1,[4, 7]), (1,[12])] ((-21166346491/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (5,6,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (190111680213/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-190111680213/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (26363221689/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-26363221689/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,8) false (3570504151/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 true
              [(-1,[2, 11]), (-1,[5, 10]), (1,[2, 5])] ((-3570504151/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,7) false (82860224057/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 true
              [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5])] ((-82860224057/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (147378828373/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-147378828373/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (213507762871/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-213507762871/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (45885265703/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-45885265703/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (721681159/1250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-721681159/1250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (8457/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-8457/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (484139458201/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-484139458201/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (2855618367/20000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-2855618367/20000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,4) true (32030246969/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 false
              [(-1,[2, 3]), (1,[1, 3])] ((-32030246969/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,8) true (80479990819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 8 false
              [(-1,[2, 11]), (1,[0, 2]), (-1,[0, 10])] ((-80479990819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (234985143073/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-234985143073/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (10717392387/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-10717392387/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (80479990819/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-80479990819/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (386768516533/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-386768516533/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (78608851553/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-78608851553/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,3,5,6,7⟩
def clause : Clause := [[(-1,[35, 67]), (-1,[36, 57]), (1,[37, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(1,[237, 579]), (-1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 0 6 2 3 5 7
def clause : Clause := [[(-1,[235, 67]), (-1,[357, 26]), (-1,[257, 36]), (1,[237, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 2 9 0 3 1 6
def clause : Clause := [[(-1,[13, 269]), (-1,[136, 29]), (1,[16, 239]), (-1,[36, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 2 6 7 9
def clause : Clause := [[(-1,[267, 139]), (1,[679, 123]), (-1,[279, 136]), (-1,[269, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (9,7,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (3,5,9) 7
def clause : Clause := [[(1,[359]), (-1,[357]), (-1,[579]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [[(1,[235, 579]), (-1,[257, 359]), (-1,[259, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.six 2 4 3 1 6 9
def clause : Clause := [[(-1,[136, 249]), (-1,[169, 234]), (1,[369, 124]), (-1,[139, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.six 2 5 3 7 8 9
def clause : Clause := [[(-1,[378, 259]), (-1,[789, 235]), (-1,[389, 257]), (1,[379, 258])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.six 7 8 0 2 3 5
def clause : Clause := [[(-1,[23, 578]), (-1,[235, 78]), (1,[35, 278]), (-1,[25, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 7 8 2 4 1 9
def clause : Clause := [[(-1,[124, 789]), (-1,[149, 278]), (-1,[129, 478]), (1,[249, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (1,[78]), (-1,[48]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C71

namespace C72
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,7,8,3,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel false (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [72, 64, 52], ⟨235, true, (16439/50000)⟩⟩, ⟨.polynomial 0, [15, 65, 53], ⟨237, false, (165471/500000)⟩⟩, ⟨.polynomial 1, [67, 63, 34], ⟨259, true, (291831/1000000)⟩⟩, ⟨.polynomial 2, [92, 80, 91, 82, 25], ⟨15, true, (23681/200000)⟩⟩, ⟨.polynomial 3, [93, 80, 91, 85, 27], ⟨56, true, (5593/50000)⟩⟩, ⟨.polynomial 4, [94, 80, 91, 0, 21], ⟨36, true, (50211/500000)⟩⟩, ⟨.polynomial 5, [74, 67, 73, 68, 11], ⟨246, true, (61989/500000)⟩⟩, ⟨.polynomial 6, [96, 63, 93, 66, 33], ⟨358, true, (106547/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (106547/1000000)⟩, ⟨246, true, (61989/500000)⟩, ⟨36, true, (50211/500000)⟩, ⟨56, true, (5593/50000)⟩, ⟨15, true, (23681/200000)⟩, ⟨259, true, (291831/1000000)⟩, ⟨237, false, (165471/500000)⟩, ⟨235, true, (16439/50000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [79, 63, 78, 64, 23], ⟨389, true, (146891/1000000)⟩⟩, ⟨.polynomial 8, [105, 50, 92, 78, 29], ⟨247, true, (134989/1000000)⟩⟩, ⟨.polynomial 9, [84, 47, 77, 66, 14], ⟨248, true, (27879/200000)⟩⟩, ⟨.polynomial 10, [106, 63, 100, 75, 25], ⟨57, true, (97217/500000)⟩⟩, ⟨.polynomial 11, [0, 4, 92, 64, 37], ⟨578, true, (493/5000)⟩⟩, ⟨.polynomial 12, [9, 44, 93, 48, 14], ⟨59, true, (16009/125000)⟩⟩, ⟨.polynomial 13, [108, 54, 91, 83, 34], ⟨129, true, (26337/250000)⟩⟩, ⟨.polynomial 14, [103, 50, 92, 69, 32], ⟨139, true, (33613/250000)⟩⟩]
def state1 : List Endpoint := [⟨139, true, (33613/250000)⟩, ⟨129, true, (26337/250000)⟩, ⟨59, true, (16009/125000)⟩, ⟨578, true, (493/5000)⟩, ⟨57, true, (97217/500000)⟩, ⟨248, true, (27879/200000)⟩, ⟨247, true, (134989/1000000)⟩, ⟨389, true, (146891/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [94, 51, 93, 52, 33], ⟨189, true, (25513/250000)⟩⟩, ⟨.polynomial 16, [86, 52, 2, 63, 25], ⟨149, true, (96393/1000000)⟩⟩, ⟨.polynomial 17, [82, 65, 78, 70, 16], ⟨579, true, (104537/1000000)⟩⟩, ⟨.polynomial 18, [105, 63, 99, 75, 38], ⟨358, true, (11579/100000)⟩⟩, ⟨.polynomial 19, [111, 2, 97, 87, 38], ⟨129, true, (105359/1000000)⟩⟩, ⟨.polynomial 20, [88, 56, 0, 64, 27], ⟨149, true, (2543/25000)⟩⟩, ⟨.polynomial 21, [21, 105, 74, 118, 86, 112, 43], ⟨237, true, (17267/100000)⟩⟩, ⟨.polynomial 22, [76, 106, 57, 113, 75, 107, 44], ⟨367, true, (130601/1000000)⟩⟩]
def state2 : List Endpoint := [⟨367, true, (130601/1000000)⟩, ⟨237, true, (17267/100000)⟩, ⟨149, true, (2543/25000)⟩, ⟨129, true, (105359/1000000)⟩, ⟨358, true, (11579/100000)⟩, ⟨579, true, (104537/1000000)⟩, ⟨149, true, (96393/1000000)⟩, ⟨189, true, (25513/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [58, 106, 11, 108, 57, 107, 45], ⟨678, true, (101847/1000000)⟩⟩, ⟨.polynomial 24, [73, 11, 54, 114, 16, 13, 41], ⟨379, true, (63877/500000)⟩⟩, ⟨.polynomial 25, [25, 102, 78, 119, 90, 20, 24], ⟨56, true, (146747/1000000)⟩⟩, ⟨.polynomial 26, [56, 96, 10, 17, 57, 16, 36], ⟨178, true, (13629/125000)⟩⟩, ⟨.polynomial 27, [113, 92, 69, 123, 111, 94, 39], ⟨17, true, (202837/1000000)⟩⟩, ⟨.polynomial 28, [71, 93, 68, 95, 70, 94, 40], ⟨167, true, (75509/500000)⟩⟩, ⟨.polynomial 29, [118, 91, 81, 121, 24, 9, 42], ⟨16, true, (10151/100000)⟩⟩, ⟨.polynomial 30, [115, 80, 106, 89, 113, 82, 55], ⟨468, true, (32041/200000)⟩⟩]
def state3 : List Endpoint := [⟨468, true, (32041/200000)⟩, ⟨16, true, (10151/100000)⟩, ⟨167, true, (75509/500000)⟩, ⟨17, true, (202837/1000000)⟩, ⟨178, true, (13629/125000)⟩, ⟨56, true, (146747/1000000)⟩, ⟨379, true, (63877/500000)⟩, ⟨678, true, (101847/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨468, true, (32041/200000)⟩, ⟨16, true, (10151/100000)⟩, ⟨167, true, (75509/500000)⟩, ⟨17, true, (202837/1000000)⟩, ⟨178, true, (13629/125000)⟩, ⟨56, true, (146747/1000000)⟩, ⟨379, true, (63877/500000)⟩, ⟨678, true, (101847/1000000)⟩, ⟨367, true, (130601/1000000)⟩, ⟨237, true, (17267/100000)⟩, ⟨149, true, (2543/25000)⟩, ⟨129, true, (105359/1000000)⟩, ⟨358, true, (11579/100000)⟩, ⟨579, true, (104537/1000000)⟩, ⟨139, true, (33613/250000)⟩, ⟨578, true, (493/5000)⟩, ⟨57, true, (97217/500000)⟩, ⟨247, true, (134989/1000000)⟩, ⟨246, true, (61989/500000)⟩, ⟨36, true, (50211/500000)⟩, ⟨259, true, (291831/1000000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨478, false, (154227865919/500000000000)⟩, ⟨456, false, (409956838599/1000000000000)⟩, ⟨259, false, (182707/250000)⟩, ⟨258, false, (613231483467/1000000000000)⟩, ⟨125, false, (8136269893/10000000000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨245, false, (527227046949/1000000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨49, false, (19236919427/25000000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨25, false, (6487167673/10000000000)⟩, ⟨23, false, (119367335691/500000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨138, true, (3570504151/20000000000)⟩, ⟨137, true, (82860224057/500000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨349, true, (213507762871/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (45885265703/200000000000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (484139458201/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (10717392387/62500000000)⟩, ⟨28, true, (80479990819/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 19, 20, 22, 25, 26, 29, 32, 34, 35, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 56, 57, 59, 60, 61, 66, 67, 70, 71, 73, 75, 76, 77, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 101, 103, 105, 107, 108, 109, 112, 115, 116, 118, 121, 123, 124, 125, 126, 127, 129] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [66, 14, 62, 56, 20, 54, 31], ⟨569, true, (52347/250000)⟩⟩, ⟨.polynomial 32, [64, 15, 62, 55, 63, 54, 32], ⟨679, true, (59693/500000)⟩⟩, ⟨.polynomial 33, [12, 73, 13, 61, 70, 56, 30], ⟨369, true, (112849/1000000)⟩⟩, ⟨.polynomial 34, [42, 19, 58], ⟨37, false, (288627/500000)⟩⟩, ⟨.polynomial 35, [23, 5, 58], ⟨13, true, (73733/250000)⟩⟩, ⟨.polynomial 36, [24, 78, 13], ⟨37, true, (324023/1000000)⟩⟩, ⟨.polynomial 37, [82, 9, 53], ⟨14, true, (388837/1000000)⟩⟩, ⟨.polynomial 38, [84, 79, 7], ⟨48, true, (69241/200000)⟩⟩]
def state4 : List Endpoint := [⟨48, true, (69241/200000)⟩, ⟨14, true, (388837/1000000)⟩, ⟨37, true, (324023/1000000)⟩, ⟨13, true, (73733/250000)⟩, ⟨37, false, (288627/500000)⟩, ⟨369, true, (112849/1000000)⟩, ⟨679, true, (59693/500000)⟩, ⟨569, true, (52347/250000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [81, 80, 15], ⟨78, true, (287847/1000000)⟩⟩, ⟨.polynomial 40, [18, 74, 64], ⟨235, true, (35867/100000)⟩⟩, ⟨.polynomial 41, [76, 72, 9], ⟨259, true, (98847/250000)⟩⟩, ⟨.polynomial 42, [74, 73, 9], ⟨279, true, (152693/500000)⟩⟩, ⟨.polynomial 43, [67, 20, 55], ⟨356, true, (316601/1000000)⟩⟩, ⟨.polynomial 44, [68, 19, 26], ⟨359, true, (325291/1000000)⟩⟩, ⟨.polynomial 45, [61, 60, 16], ⟨146, true, (168509/500000)⟩⟩, ⟨.polynomial 46, [58, 30, 22], ⟨568, true, (293447/1000000)⟩⟩]
def state5 : List Endpoint := [⟨568, true, (293447/1000000)⟩, ⟨146, true, (168509/500000)⟩, ⟨359, true, (325291/1000000)⟩, ⟨356, true, (316601/1000000)⟩, ⟨279, true, (152693/500000)⟩, ⟨259, true, (98847/250000)⟩, ⟨235, true, (35867/100000)⟩, ⟨78, true, (287847/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [6, 45], ⟨234, true, (173821/1000000)⟩⟩, ⟨.polynomial 48, [5, 47], ⟨379, true, (37767/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 5, 23, 37, 10, 76, 67], ⟨468, true, (185709/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 0,8, true⟩, [58, 74, 35, 13, 97, 53], ⟨78, false, (256279/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [59, 75, 36, 14, 12, 78, 69], ⟨478, true, (120233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [60, 76, 37, 15, 96, 33], ⟨578, true, (50339/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [61, 77, 38, 16, 96, 36, 66], ⟨179, true, (1279/12500)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [61, 77, 24, 42, 14, 74, 27], ⟨678, true, (125843/1000000)⟩⟩]
def state6 : List Endpoint := [⟨678, true, (125843/1000000)⟩, ⟨179, true, (1279/12500)⟩, ⟨578, true, (50339/500000)⟩, ⟨478, true, (120233/1000000)⟩, ⟨78, false, (256279/500000)⟩, ⟨468, true, (185709/1000000)⟩, ⟨379, true, (37767/250000)⟩, ⟨234, true, (173821/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [20, 32, 97, 43, 98, 38, 1], ⟨169, true, (101299/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [62, 72, 28, 101, 103, 83, 77], ⟨378, true, (22709/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [60, 10, 98, 31, 105, 104], ⟨36, true, (53627/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [61, 11, 99, 32, 112, 17, 97], ⟨236, true, (123057/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [62, 6, 19, 44, 113, 18, 98], ⟨237, true, (11627/62500)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [9, 5, 101, 102, 45, 104], ⟨56, true, (403/2500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,2, true⟩, [62, 85, 95, 1, 71, 70], ⟨27, false, (458253/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [63, 86, 96, 2, 116, 70], ⟨37, false, (134209/250000)⟩⟩]
def state7 : List Endpoint := [⟨37, false, (134209/250000)⟩, ⟨27, false, (458253/1000000)⟩, ⟨56, true, (403/2500)⟩, ⟨237, true, (11627/62500)⟩, ⟨236, true, (123057/1000000)⟩, ⟨36, true, (53627/500000)⟩, ⟨378, true, (22709/200000)⟩, ⟨169, true, (101299/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [64, 87, 97, 3, 113, 110, 66], ⟨78, false, (468319/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [65, 88, 98, 4, 64, 59], ⟨127, false, (120409/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,9, false⟩, [66, 89, 99, 5, 64, 58], ⟨279, false, (560871/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [67, 90, 100, 6, 24, 21], ⟨579, true, (129653/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [68, 91, 101, 7, 47, 50, 80], ⟨179, true, (2567/25000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 91, 101, 9, 25, 19, 0], ⟨679, true, (77219/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [68, 35, 100, 10, 121, 33, 112], ⟨16, true, (8083/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [67, 24, 103, 57, 28, 87, 83], ⟨569, true, (6567/31250)⟩⟩]
def state8 : List Endpoint := [⟨569, true, (6567/31250)⟩, ⟨16, true, (8083/62500)⟩, ⟨679, true, (77219/500000)⟩, ⟨179, true, (2567/25000)⟩, ⟨579, true, (129653/1000000)⟩, ⟨279, false, (560871/1000000)⟩, ⟨127, false, (120409/200000)⟩, ⟨78, false, (468319/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨569, true, (6567/31250)⟩, ⟨16, true, (8083/62500)⟩, ⟨679, true, (77219/500000)⟩, ⟨579, true, (129653/1000000)⟩, ⟨279, false, (560871/1000000)⟩, ⟨127, false, (120409/200000)⟩, ⟨78, false, (468319/1000000)⟩, ⟨37, false, (134209/250000)⟩, ⟨27, false, (458253/1000000)⟩, ⟨56, true, (403/2500)⟩, ⟨236, true, (123057/1000000)⟩, ⟨36, true, (53627/500000)⟩, ⟨378, true, (22709/200000)⟩, ⟨169, true, (101299/1000000)⟩, ⟨678, true, (125843/1000000)⟩, ⟨578, true, (50339/500000)⟩, ⟨478, true, (120233/1000000)⟩, ⟨468, true, (185709/1000000)⟩, ⟨379, true, (37767/250000)⟩, ⟨234, true, (173821/1000000)⟩, ⟨356, true, (316601/1000000)⟩, ⟨235, true, (35867/100000)⟩, ⟨14, true, (388837/1000000)⟩, ⟨369, true, (112849/1000000)⟩, ⟨167, true, (75509/500000)⟩, ⟨149, true, (2543/25000)⟩, ⟨129, true, (105359/1000000)⟩, ⟨57, true, (97217/500000)⟩, ⟨247, true, (134989/1000000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨478, false, (154227865919/500000000000)⟩, ⟨456, false, (409956838599/1000000000000)⟩, ⟨259, false, (182707/250000)⟩, ⟨258, false, (613231483467/1000000000000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨245, false, (527227046949/1000000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨49, false, (19236919427/25000000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨138, true, (3570504151/20000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨349, true, (213507762871/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (484139458201/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (10717392387/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23, 27, 30, 33, 37, 42, 50, 51, 56, 57, 61, 62, 63, 64, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 94, 95, 96, 97, 98, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 122, 123, 124, 125] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [5, 24, 64, 65, 71, 56, 12], ⟨368, true, (21877/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [5, 3, 64, 65, 29, 70], ⟨246, true, (137457/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 2,3, false⟩, [33, 50, 53, 57, 21, 23, 12], ⟨237, true, (94011/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [32, 50, 6, 18, 23, 2, 26], ⟨367, true, (140483/1000000)⟩⟩, ⟨.polynomial 49, [85, 81, 2], ⟨24, true, (323457/1000000)⟩⟩, ⟨.polynomial 50, [16, 6, 62], ⟨13, true, (164791/500000)⟩⟩, ⟨.polynomial 51, [83, 78, 23], ⟨48, true, (371709/1000000)⟩⟩, ⟨.polynomial 52, [80, 79, 21], ⟨78, true, (311843/1000000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (311843/1000000)⟩, ⟨48, true, (371709/1000000)⟩, ⟨13, true, (164791/500000)⟩, ⟨24, true, (323457/1000000)⟩, ⟨367, true, (140483/1000000)⟩, ⟨237, true, (94011/500000)⟩, ⟨246, true, (137457/1000000)⟩, ⟨368, true, (21877/200000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 0, [5, 74, 66], ⟨235, true, (187011/500000)⟩⟩, ⟨.polynomial 53, [19, 74, 66], ⟨123, true, (309057/1000000)⟩⟩, ⟨.polynomial 54, [20, 73, 33], ⟨239, true, (164453/500000)⟩⟩, ⟨.polynomial 1, [78, 74, 11], ⟨259, true, (24759/62500)⟩⟩, ⟨.polynomial 55, [76, 75, 14], ⟨279, true, (170219/500000)⟩⟩, ⟨.polynomial 56, [71, 9, 61], ⟨356, true, (326483/1000000)⟩⟩, ⟨.polynomial 57, [72, 32, 17], ⟨359, true, (373721/1000000)⟩⟩, ⟨.polynomial 58, [66, 65, 17], ⟨469, true, (170219/500000)⟩⟩]
def state10 : List Endpoint := [⟨469, true, (170219/500000)⟩, ⟨359, true, (373721/1000000)⟩, ⟨356, true, (326483/1000000)⟩, ⟨279, true, (170219/500000)⟩, ⟨259, true, (24759/62500)⟩, ⟨239, true, (164453/500000)⟩, ⟨123, true, (309057/1000000)⟩, ⟨235, true, (187011/500000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [64, 31, 30], ⟨568, true, (319521/1000000)⟩⟩, ⟨.polynomial 4, [96, 89, 95, 26, 58], ⟨36, true, (27521/250000)⟩⟩, ⟨.polynomial 60, [45, 90, 93, 91, 24], ⟨56, true, (176427/1000000)⟩⟩, ⟨.polynomial 61, [89, 82, 17, 45, 53], ⟨126, true, (94391/1000000)⟩⟩, ⟨.polynomial 62, [10, 81, 91, 82, 60], ⟨138, true, (184421/1000000)⟩⟩, ⟨.polynomial 7, [92, 81, 10, 82, 61], ⟨389, true, (78637/500000)⟩⟩, ⟨.polynomial 8, [17, 74, 98, 92, 66], ⟨247, true, (136197/1000000)⟩⟩, ⟨.polynomial 63, [89, 8, 11, 81, 62], ⟨579, true, (138501/1000000)⟩⟩]
def state11 : List Endpoint := [⟨579, true, (138501/1000000)⟩, ⟨247, true, (136197/1000000)⟩, ⟨389, true, (78637/500000)⟩, ⟨138, true, (184421/1000000)⟩, ⟨126, true, (94391/1000000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨36, true, (27521/250000)⟩, ⟨568, true, (319521/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 14, [18, 73, 98, 83, 66], ⟨139, true, (142283/1000000)⟩⟩, ⟨.polynomial 19, [105, 50, 99, 94, 68], ⟨129, true, (53273/500000)⟩⟩, ⟨.polynomial 20, [95, 75, 0, 79, 58], ⟨149, true, (101871/1000000)⟩⟩, ⟨.polynomial 64, [84, 96, 40, 46, 2, 25, 62], ⟨369, true, (116911/1000000)⟩⟩, ⟨.polynomial 27, [50, 94, 80, 111, 104, 96, 64], ⟨17, true, (55553/250000)⟩⟩, ⟨.polynomial 65, [41, 17, 76, 20, 7, 95, 62], ⟨379, true, (153923/1000000)⟩⟩, ⟨.polynomial 31, [97, 5, 93, 89, 18, 87, 68], ⟨569, true, (46501/200000)⟩⟩, ⟨.polynomial 66, [115, 46, 22, 23, 114, 43, 77], ⟨278, true, (24563/125000)⟩⟩]
def state12 : List Endpoint := [⟨278, true, (24563/125000)⟩, ⟨569, true, (46501/200000)⟩, ⟨379, true, (153923/1000000)⟩, ⟨17, true, (55553/250000)⟩, ⟨369, true, (116911/1000000)⟩, ⟨149, true, (101871/1000000)⟩, ⟨129, true, (53273/500000)⟩, ⟨139, true, (142283/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨278, true, (24563/125000)⟩, ⟨569, true, (46501/200000)⟩, ⟨379, true, (153923/1000000)⟩, ⟨17, true, (55553/250000)⟩, ⟨369, true, (116911/1000000)⟩, ⟨149, true, (101871/1000000)⟩, ⟨129, true, (53273/500000)⟩, ⟨139, true, (142283/1000000)⟩, ⟨579, true, (138501/1000000)⟩, ⟨247, true, (136197/1000000)⟩, ⟨138, true, (184421/1000000)⟩, ⟨126, true, (94391/1000000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨36, true, (27521/250000)⟩, ⟨568, true, (319521/1000000)⟩, ⟨469, true, (170219/500000)⟩, ⟨356, true, (326483/1000000)⟩, ⟨279, true, (170219/500000)⟩, ⟨235, true, (187011/500000)⟩, ⟨78, true, (311843/1000000)⟩, ⟨48, true, (371709/1000000)⟩, ⟨367, true, (140483/1000000)⟩, ⟨246, true, (137457/1000000)⟩, ⟨16, true, (8083/62500)⟩, ⟨279, false, (560871/1000000)⟩, ⟨78, false, (468319/1000000)⟩, ⟨37, false, (134209/250000)⟩, ⟨27, false, (458253/1000000)⟩, ⟨378, true, (22709/200000)⟩, ⟨578, true, (50339/500000)⟩, ⟨478, true, (120233/1000000)⟩, ⟨57, true, (97217/500000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨478, false, (154227865919/500000000000)⟩, ⟨259, false, (182707/250000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨245, false, (527227046949/1000000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨49, false, (19236919427/25000000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (484139458201/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨35, true, (347/500)⟩, ⟨29, true, (10717392387/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 18, 19, 23, 24, 25, 28, 30, 33, 36, 38, 39, 40, 44, 47, 48, 59, 61, 62, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 95, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 67, [68, 48, 5, 0, 6, 30, 35], ⟨178, true, (23261/200000)⟩⟩, ⟨.polynomial 35, [14, 24, 58], ⟨13, true, (83103/250000)⟩⟩, ⟨.polynomial 36, [15, 73, 23], ⟨37, true, (343567/1000000)⟩⟩, ⟨.polynomial 37, [77, 6, 56], ⟨14, true, (102053/250000)⟩⟩, ⟨.polynomial 68, [78, 29, 37], ⟨48, false, (27351/40000)⟩⟩, ⟨.polynomial 41, [70, 67, 6], ⟨259, true, (83701/200000)⟩⟩, ⟨.polynomial 44, [64, 8, 14], ⟨359, true, (24089/62500)⟩⟩, ⟨.polynomial 47, [25, 44], ⟨234, true, (9063/50000)⟩⟩]
def state13 : List Endpoint := [⟨234, true, (9063/50000)⟩, ⟨359, true, (24089/62500)⟩, ⟨259, true, (83701/200000)⟩, ⟨48, false, (27351/40000)⟩, ⟨14, true, (102053/250000)⟩, ⟨37, true, (343567/1000000)⟩, ⟨13, true, (83103/250000)⟩, ⟨178, true, (23261/200000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 48, [25, 46], ⟨379, true, (168407/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [36, 72, 80, 88, 85, 78, 37], ⟨368, true, (110961/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 26, 22, 23, 30, 70, 65], ⟨468, true, (198233/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [58, 69, 42, 8, 31, 71, 66], ⟨478, true, (3843/31250)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [59, 70, 43, 9, 84, 19, 62], ⟨179, true, (104081/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [59, 70, 36, 26, 32, 41, 12], ⟨678, true, (36187/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [40, 35, 85, 27, 86, 21, 1], ⟨169, true, (103809/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [60, 68, 18, 89, 91, 75, 25], ⟨378, true, (57167/500000)⟩⟩]
def state14 : List Endpoint := [⟨378, true, (57167/500000)⟩, ⟨169, true, (103809/1000000)⟩, ⟨678, true, (36187/250000)⟩, ⟨179, true, (104081/1000000)⟩, ⟨478, true, (3843/31250)⟩, ⟨468, true, (198233/1000000)⟩, ⟨368, true, (110961/1000000)⟩, ⟨379, true, (168407/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [58, 30, 86, 28, 93, 92], ⟨36, true, (56533/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [59, 31, 87, 29, 99, 35, 86], ⟨236, true, (62397/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [60, 47, 37, 49, 100, 36, 87], ⟨237, true, (49903/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [59, 77, 83, 0, 13, 12], ⟨579, true, (14463/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [60, 78, 84, 1, 26, 27, 70], ⟨179, true, (104303/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 78, 32, 3, 38, 12, 0], ⟨679, true, (166389/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [60, 26, 84, 4, 102, 20, 94], ⟨16, true, (136071/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [58, 38, 85, 45, 91, 29], ⟨126, true, (47293/500000)⟩⟩]
def state15 : List Endpoint := [⟨126, true, (47293/500000)⟩, ⟨16, true, (136071/1000000)⟩, ⟨679, true, (166389/1000000)⟩, ⟨179, true, (104303/1000000)⟩, ⟨579, true, (14463/100000)⟩, ⟨237, true, (49903/250000)⟩, ⟨236, true, (62397/500000)⟩, ⟨36, true, (56533/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [48, 2, 86, 87, 33, 91], ⟨246, true, (137657/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 73, 5, 54, 41, 15, 29], ⟨367, true, (449/3125)⟩⟩, ⟨.polynomial 49, [105, 101, 1], ⟨24, true, (323657/1000000)⟩⟩, ⟨.polynomial 50, [10, 4, 84], ⟨13, true, (342137/1000000)⟩⟩, ⟨.polynomial 69, [11, 99, 2], ⟨37, true, (174873/500000)⟩⟩, ⟨.polynomial 51, [104, 99, 18], ⟨48, true, (384233/1000000)⟩⟩, ⟨.polynomial 52, [101, 100, 16], ⟨78, true, (82687/250000)⟩⟩, ⟨.polynomial 0, [12, 95, 89], ⟨235, true, (96403/250000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (96403/250000)⟩, ⟨78, true, (82687/250000)⟩, ⟨48, true, (384233/1000000)⟩, ⟨37, true, (174873/500000)⟩, ⟨13, true, (342137/1000000)⟩, ⟨24, true, (323657/1000000)⟩, ⟨367, true, (449/3125)⟩, ⟨246, true, (137657/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨235, true, (96403/250000)⟩, ⟨78, true, (82687/250000)⟩, ⟨48, true, (384233/1000000)⟩, ⟨37, true, (174873/500000)⟩, ⟨13, true, (342137/1000000)⟩, ⟨24, true, (323657/1000000)⟩, ⟨367, true, (449/3125)⟩, ⟨246, true, (137657/1000000)⟩, ⟨126, true, (47293/500000)⟩, ⟨16, true, (136071/1000000)⟩, ⟨679, true, (166389/1000000)⟩, ⟨579, true, (14463/100000)⟩, ⟨236, true, (62397/500000)⟩, ⟨36, true, (56533/500000)⟩, ⟨378, true, (57167/500000)⟩, ⟨169, true, (103809/1000000)⟩, ⟨678, true, (36187/250000)⟩, ⟨478, true, (3843/31250)⟩, ⟨379, true, (168407/1000000)⟩, ⟨234, true, (9063/50000)⟩, ⟨259, true, (83701/200000)⟩, ⟨48, false, (27351/40000)⟩, ⟨14, true, (102053/250000)⟩, ⟨149, true, (101871/1000000)⟩, ⟨129, true, (53273/500000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨279, false, (560871/1000000)⟩, ⟨37, false, (134209/250000)⟩, ⟨27, false, (458253/1000000)⟩, ⟨578, true, (50339/500000)⟩, ⟨57, true, (97217/500000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨259, false, (182707/250000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨245, false, (527227046949/1000000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨49, false, (19236919427/25000000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (484139458201/1000000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨29, true, (10717392387/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 17, 18, 20, 23, 24, 26, 27, 28, 37, 38, 44, 56, 58, 59, 61, 63, 64, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 53, [12, 8, 55], ⟨123, true, (15619/50000)⟩⟩, ⟨.polynomial 55, [62, 61, 11], ⟨279, true, (352389/1000000)⟩⟩, ⟨.polynomial 56, [58, 8, 49], ⟨356, true, (4121/12500)⟩⟩, ⟨.polynomial 57, [59, 21, 14], ⟨359, true, (406037/1000000)⟩⟩, ⟨.polynomial 58, [54, 53, 14], ⟨469, true, (352389/1000000)⟩⟩, ⟨.polynomial 59, [52, 34, 21], ⟨568, true, (169213/500000)⟩⟩, ⟨.polynomial 61, [72, 66, 13, 30, 39], ⟨126, true, (94611/1000000)⟩⟩, ⟨.polynomial 62, [6, 65, 74, 66, 46], ⟨138, true, (185113/1000000)⟩⟩]
def state17 : List Endpoint := [⟨138, true, (185113/1000000)⟩, ⟨126, true, (94611/1000000)⟩, ⟨568, true, (169213/500000)⟩, ⟨469, true, (352389/1000000)⟩, ⟨359, true, (406037/1000000)⟩, ⟨356, true, (4121/12500)⟩, ⟨279, true, (352389/1000000)⟩, ⟨123, true, (15619/50000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 8, [13, 59, 80, 74, 51], ⟨247, true, (136223/1000000)⟩⟩, ⟨.polynomial 63, [71, 5, 29, 65, 47], ⟨579, true, (74169/500000)⟩⟩, ⟨.polynomial 14, [14, 58, 80, 67, 51], ⟨139, true, (72113/500000)⟩⟩, ⟨.polynomial 18, [85, 64, 82, 69, 32], ⟨358, true, (58141/500000)⟩⟩, ⟨.polynomial 19, [87, 35, 82, 77, 54], ⟨129, true, (106579/1000000)⟩⟩, ⟨.polynomial 20, [78, 61, 0, 65, 45], ⟨149, true, (25469/250000)⟩⟩, ⟨.polynomial 64, [69, 79, 29, 33, 3, 21, 48], ⟨369, true, (1483/12500)⟩⟩, ⟨.polynomial 27, [37, 77, 66, 93, 87, 79, 50], ⟨17, true, (225629/1000000)⟩⟩]
def state18 : List Endpoint := [⟨17, true, (225629/1000000)⟩, ⟨369, true, (1483/12500)⟩, ⟨149, true, (25469/250000)⟩, ⟨129, true, (106579/1000000)⟩, ⟨358, true, (58141/500000)⟩, ⟨139, true, (72113/500000)⟩, ⟨579, true, (74169/500000)⟩, ⟨247, true, (136223/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 31, [79, 5, 76, 73, 36, 71, 53], ⟨569, true, (47503/200000)⟩⟩, ⟨.polynomial 66, [96, 46, 17, 18, 95, 31, 62], ⟨278, true, (209467/1000000)⟩⟩, ⟨.polynomial 67, [84, 64, 4, 0, 5, 35, 51], ⟨178, true, (118237/1000000)⟩⟩, ⟨.polynomial 37, [91, 3, 70], ⟨14, true, (411629/1000000)⟩⟩, ⟨.polynomial 70, [11, 82, 74], ⟨245, true, (322223/1000000)⟩⟩, ⟨.polynomial 41, [84, 81, 4], ⟨259, true, (84703/200000)⟩⟩, ⟨.polynomial 44, [78, 40, 12], ⟨359, true, (81949/200000)⟩⟩, ⟨.polynomial 47, [23, 58], ⟨234, true, (186877/1000000)⟩⟩]
def state19 : List Endpoint := [⟨234, true, (186877/1000000)⟩, ⟨359, true, (81949/200000)⟩, ⟨259, true, (84703/200000)⟩, ⟨245, true, (322223/1000000)⟩, ⟨14, true, (411629/1000000)⟩, ⟨178, true, (118237/1000000)⟩, ⟨278, true, (209467/1000000)⟩, ⟨569, true, (47503/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 71, [3, 62], ⟨345, true, (159397/1000000)⟩⟩, ⟨.polynomial 48, [23, 61], ⟨379, true, (174319/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [54, 87, 95, 102, 100, 93, 40], ⟨368, true, (111121/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 24, 52, 40, 29, 85, 80], ⟨468, true, (102019/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [73, 84, 58, 31, 30, 86, 81], ⟨478, true, (124323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [74, 85, 59, 32, 100, 17], ⟨578, true, (100789/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [75, 86, 60, 33, 100, 19, 78], ⟨179, true, (52259/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [75, 86, 40, 44, 32, 45, 12], ⟨678, true, (148571/1000000)⟩⟩]
def state20 : List Endpoint := [⟨678, true, (148571/1000000)⟩, ⟨179, true, (52259/500000)⟩, ⟨578, true, (100789/1000000)⟩, ⟨478, true, (124323/1000000)⟩, ⟨468, true, (102019/500000)⟩, ⟨368, true, (111121/1000000)⟩, ⟨379, true, (174319/1000000)⟩, ⟨345, true, (159397/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨678, true, (148571/1000000)⟩, ⟨179, true, (52259/500000)⟩, ⟨578, true, (100789/1000000)⟩, ⟨478, true, (124323/1000000)⟩, ⟨468, true, (102019/500000)⟩, ⟨368, true, (111121/1000000)⟩, ⟨379, true, (174319/1000000)⟩, ⟨345, true, (159397/1000000)⟩, ⟨234, true, (186877/1000000)⟩, ⟨359, true, (81949/200000)⟩, ⟨259, true, (84703/200000)⟩, ⟨14, true, (411629/1000000)⟩, ⟨17, true, (225629/1000000)⟩, ⟨369, true, (1483/12500)⟩, ⟨149, true, (25469/250000)⟩, ⟨129, true, (106579/1000000)⟩, ⟨139, true, (72113/500000)⟩, ⟨247, true, (136223/1000000)⟩, ⟨138, true, (185113/1000000)⟩, ⟨126, true, (94611/1000000)⟩, ⟨568, true, (169213/500000)⟩, ⟨469, true, (352389/1000000)⟩, ⟨356, true, (4121/12500)⟩, ⟨279, true, (352389/1000000)⟩, ⟨235, true, (96403/250000)⟩, ⟨78, true, (82687/250000)⟩, ⟨13, true, (342137/1000000)⟩, ⟨367, true, (449/3125)⟩, ⟨246, true, (137657/1000000)⟩, ⟨36, true, (56533/500000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨279, false, (560871/1000000)⟩, ⟨37, false, (134209/250000)⟩, ⟨27, false, (458253/1000000)⟩, ⟨57, true, (97217/500000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨245, false, (527227046949/1000000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨49, false, (19236919427/25000000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨29, true, (10717392387/62500000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 29, 30, 32, 33, 36, 38, 39, 45, 57, 58, 59, 60, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [32, 27, 68, 29, 69, 16, 1], ⟨169, true, (1043/10000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [47, 54, 13, 72, 74, 59, 19], ⟨378, true, (114427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [45, 22, 69, 32, 80, 26, 68], ⟨236, true, (63053/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [46, 5, 28, 37, 81, 27, 69], ⟨237, true, (210739/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [45, 60, 66, 0, 14, 13], ⟨579, true, (74953/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [46, 61, 67, 1, 20, 21, 56], ⟨179, true, (52329/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 61, 25, 3, 29, 12, 0], ⟨679, true, (170331/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [46, 20, 67, 4, 83, 33, 76], ⟨16, true, (6891/50000)⟩⟩]
def state21 : List Endpoint := [⟨16, true, (6891/50000)⟩, ⟨679, true, (170331/1000000)⟩, ⟨179, true, (52329/500000)⟩, ⟨579, true, (74953/500000)⟩, ⟨237, true, (210739/1000000)⟩, ⟨236, true, (63053/500000)⟩, ⟨378, true, (114427/1000000)⟩, ⟨169, true, (1043/10000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [44, 29, 68, 36, 73, 23], ⟨126, true, (94617/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [45, 61, 32, 26, 85, 20, 78], ⟨17, true, (45423/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [41, 3, 70, 71, 27, 74], ⟨246, true, (68831/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [46, 60, 6, 13, 33, 16, 24], ⟨367, true, (7227/50000)⟩⟩, ⟨.polynomial 49, [87, 84, 1], ⟨24, true, (161831/500000)⟩⟩, ⟨.polynomial 50, [42, 5, 68], ⟨13, true, (171943/500000)⟩⟩, ⟨.polynomial 69, [43, 82, 2], ⟨37, true, (175303/500000)⟩⟩, ⟨.polynomial 72, [86, 5, 68], ⟨14, true, (82623/200000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (82623/200000)⟩, ⟨37, true, (175303/500000)⟩, ⟨13, true, (171943/500000)⟩, ⟨24, true, (161831/500000)⟩, ⟨367, true, (7227/50000)⟩, ⟨246, true, (68831/500000)⟩, ⟨17, true, (45423/200000)⟩, ⟨126, true, (94617/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 51, [88, 83, 20], ⟨48, true, (195019/500000)⟩⟩, ⟨.polynomial 52, [85, 84, 17], ⟨78, true, (334571/1000000)⟩⟩, ⟨.polynomial 0, [14, 80, 74], ⟨235, true, (396739/1000000)⟩⟩, ⟨.polynomial 53, [16, 10, 74], ⟨123, true, (313723/1000000)⟩⟩, ⟨.polynomial 55, [81, 80, 13], ⟨279, true, (356331/1000000)⟩⟩, ⟨.polynomial 56, [77, 9, 71], ⟨356, true, (16527/50000)⟩⟩, ⟨.polynomial 57, [78, 28, 17], ⟨359, true, (16689/40000)⟩⟩, ⟨.polynomial 59, [73, 25, 23], ⟨568, true, (8559/25000)⟩⟩]
def state23 : List Endpoint := [⟨568, true, (8559/25000)⟩, ⟨359, true, (16689/40000)⟩, ⟨356, true, (16527/50000)⟩, ⟨279, true, (356331/1000000)⟩, ⟨123, true, (313723/1000000)⟩, ⟨235, true, (396739/1000000)⟩, ⟨78, true, (334571/1000000)⟩, ⟨48, true, (195019/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 62, [4, 82, 90, 83, 66], ⟨138, true, (11587/62500)⟩⟩, ⟨.polynomial 8, [12, 78, 96, 90, 71], ⟨247, true, (4257/31250)⟩⟩, ⟨.polynomial 63, [88, 3, 36, 82, 67], ⟨579, true, (37813/250000)⟩⟩, ⟨.polynomial 14, [13, 78, 96, 84, 71], ⟨139, true, (144497/1000000)⟩⟩, ⟨.polynomial 19, [102, 42, 97, 92, 73], ⟨129, true, (5329/50000)⟩⟩, ⟨.polynomial 64, [84, 93, 28, 37, 1, 18, 66], ⟨369, true, (5973/50000)⟩⟩, ⟨.polynomial 31, [93, 2, 90, 87, 40, 85, 70], ⟨569, true, (238603/1000000)⟩⟩, ⟨.polynomial 66, [109, 33, 12, 13, 108, 29, 79], ⟨278, true, (215531/1000000)⟩⟩]
def state24 : List Endpoint := [⟨278, true, (215531/1000000)⟩, ⟨569, true, (238603/1000000)⟩, ⟨369, true, (5973/50000)⟩, ⟨129, true, (5329/50000)⟩, ⟨139, true, (144497/1000000)⟩, ⟨579, true, (37813/250000)⟩, ⟨247, true, (4257/31250)⟩, ⟨138, true, (11587/62500)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨278, true, (215531/1000000)⟩, ⟨569, true, (238603/1000000)⟩, ⟨369, true, (5973/50000)⟩, ⟨129, true, (5329/50000)⟩, ⟨139, true, (144497/1000000)⟩, ⟨579, true, (37813/250000)⟩, ⟨247, true, (4257/31250)⟩, ⟨138, true, (11587/62500)⟩, ⟨568, true, (8559/25000)⟩, ⟨356, true, (16527/50000)⟩, ⟨279, true, (356331/1000000)⟩, ⟨235, true, (396739/1000000)⟩, ⟨78, true, (334571/1000000)⟩, ⟨48, true, (195019/500000)⟩, ⟨14, true, (82623/200000)⟩, ⟨37, true, (175303/500000)⟩, ⟨13, true, (171943/500000)⟩, ⟨367, true, (7227/50000)⟩, ⟨246, true, (68831/500000)⟩, ⟨17, true, (45423/200000)⟩, ⟨126, true, (94617/1000000)⟩, ⟨16, true, (6891/50000)⟩, ⟨179, true, (52329/500000)⟩, ⟨378, true, (114427/1000000)⟩, ⟨578, true, (100789/1000000)⟩, ⟨478, true, (124323/1000000)⟩, ⟨379, true, (174319/1000000)⟩, ⟨345, true, (159397/1000000)⟩, ⟨149, true, (25469/250000)⟩, ⟨36, true, (56533/500000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨37, false, (134209/250000)⟩, ⟨27, false, (458253/1000000)⟩, ⟨57, true, (97217/500000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨245, false, (527227046949/1000000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 26, 30, 34, 35, 38, 39, 46, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 67, [63, 47, 28, 0, 3, 25, 35], ⟨178, true, (119147/1000000)⟩⟩, ⟨.polynomial 41, [62, 59, 2], ⟨259, true, (424603/1000000)⟩⟩, ⟨.polynomial 44, [56, 28, 7], ⟨359, true, (418571/1000000)⟩⟩, ⟨.polynomial 47, [14, 40], ⟨234, true, (19227/100000)⟩⟩, ⟨.polynomial 48, [14, 42], ⟨379, true, (176269/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [37, 64, 71, 77, 76, 69, 28], ⟨368, true, (5557/50000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [52, 15, 36, 35, 19, 62, 58], ⟨468, true, (206547/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [53, 61, 40, 22, 20, 63, 59], ⟨478, true, (124947/1000000)⟩⟩]
def state25 : List Endpoint := [⟨478, true, (124947/1000000)⟩, ⟨468, true, (206547/1000000)⟩, ⟨368, true, (5557/50000)⟩, ⟨379, true, (176269/1000000)⟩, ⟨234, true, (19227/100000)⟩, ⟨359, true, (418571/1000000)⟩, ⟨259, true, (424603/1000000)⟩, ⟨178, true, (119147/1000000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [53, 61, 29, 37, 20, 31, 7], ⟨678, true, (29879/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [40, 26, 75, 38, 76, 13, 31], ⟨169, true, (13047/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [54, 61, 29, 79, 81, 66, 17], ⟨378, true, (3577/31250)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [53, 19, 76, 41, 86, 22, 75], ⟨236, true, (31841/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [54, 36, 24, 45, 87, 23, 76], ⟨237, true, (216629/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [53, 67, 73, 0, 11, 10], ⟨579, true, (15169/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [54, 68, 74, 1, 17, 18, 63], ⟨179, true, (104707/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [54, 68, 35, 3, 25, 10, 0], ⟨679, true, (85791/500000)⟩⟩]
def state26 : List Endpoint := [⟨679, true, (85791/500000)⟩, ⟨179, true, (104707/1000000)⟩, ⟨579, true, (15169/100000)⟩, ⟨237, true, (216629/1000000)⟩, ⟨236, true, (31841/250000)⟩, ⟨378, true, (3577/31250)⟩, ⟨169, true, (13047/125000)⟩, ⟨678, true, (29879/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [54, 18, 74, 4, 89, 32, 83], ⟨16, true, (27627/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [52, 67, 27, 23, 90, 31, 84], ⟨17, true, (3582/15625)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [52, 65, 4, 42, 27, 12, 20], ⟨367, true, (144811/1000000)⟩⟩, ⟨.polynomial 50, [48, 2, 72], ⟨13, true, (344201/1000000)⟩⟩, ⟨.polynomial 69, [49, 86, 1], ⟨37, true, (350877/1000000)⟩⟩, ⟨.polynomial 72, [90, 3, 72], ⟨14, true, (25953/62500)⟩⟩, ⟨.polynomial 51, [92, 87, 15], ⟨48, true, (392547/1000000)⟩⟩, ⟨.polynomial 52, [89, 88, 14], ⟨78, true, (67079/200000)⟩⟩]
def state27 : List Endpoint := [⟨78, true, (67079/200000)⟩, ⟨48, true, (392547/1000000)⟩, ⟨14, true, (25953/62500)⟩, ⟨37, true, (350877/1000000)⟩, ⟨13, true, (344201/1000000)⟩, ⟨367, true, (144811/1000000)⟩, ⟨17, true, (3582/15625)⟩, ⟨16, true, (27627/200000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 0, [11, 84, 78], ⟨235, true, (402629/1000000)⟩⟩, ⟨.polynomial 53, [13, 45, 78], ⟨123, true, (314981/1000000)⟩⟩, ⟨.polynomial 55, [85, 84, 10], ⟨279, true, (178791/500000)⟩⟩, ⟨.polynomial 56, [81, 8, 75], ⟨356, true, (330811/1000000)⟩⟩, ⟨.polynomial 57, [82, 23, 14], ⟨359, true, (420959/1000000)⟩⟩, ⟨.polynomial 73, [4, 85, 93, 56, 70], ⟨358, true, (116933/1000000)⟩⟩, ⟨.polynomial 62, [4, 86, 94, 87, 71], ⟨138, true, (92827/500000)⟩⟩, ⟨.polynomial 11, [64, 1, 99, 85, 77], ⟨578, true, (20187/200000)⟩⟩]
def state28 : List Endpoint := [⟨578, true, (20187/200000)⟩, ⟨138, true, (92827/500000)⟩, ⟨358, true, (116933/1000000)⟩, ⟨359, true, (420959/1000000)⟩, ⟨356, true, (330811/1000000)⟩, ⟨279, true, (178791/500000)⟩, ⟨123, true, (314981/1000000)⟩, ⟨235, true, (402629/1000000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def kept29 : List Endpoint := [⟨578, true, (20187/200000)⟩, ⟨138, true, (92827/500000)⟩, ⟨359, true, (420959/1000000)⟩, ⟨356, true, (330811/1000000)⟩, ⟨279, true, (178791/500000)⟩, ⟨235, true, (402629/1000000)⟩, ⟨78, true, (67079/200000)⟩, ⟨48, true, (392547/1000000)⟩, ⟨14, true, (25953/62500)⟩, ⟨37, true, (350877/1000000)⟩, ⟨13, true, (344201/1000000)⟩, ⟨367, true, (144811/1000000)⟩, ⟨17, true, (3582/15625)⟩, ⟨16, true, (27627/200000)⟩, ⟨179, true, (104707/1000000)⟩, ⟨378, true, (3577/31250)⟩, ⟨169, true, (13047/125000)⟩, ⟨678, true, (29879/200000)⟩, ⟨478, true, (124947/1000000)⟩, ⟨379, true, (176269/1000000)⟩, ⟨234, true, (19227/100000)⟩, ⟨259, true, (424603/1000000)⟩, ⟨129, true, (5329/50000)⟩, ⟨247, true, (4257/31250)⟩, ⟨246, true, (68831/500000)⟩, ⟨126, true, (94617/1000000)⟩, ⟨345, true, (159397/1000000)⟩, ⟨149, true, (25469/250000)⟩, ⟨36, true, (56533/500000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨37, false, (134209/250000)⟩, ⟨27, false, (458253/1000000)⟩, ⟨57, true, (97217/500000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨245, false, (527227046949/1000000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked29 : references state28 [0, 1, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 22, 23, 24, 27, 28, 30, 35, 38, 50, 52, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107] = some kept29 := by decide +kernel

def steps29 : List Step := [⟨.polynomial 63, [59, 2, 21, 53, 39], ⟨579, true, (3803/25000)⟩⟩, ⟨.polynomial 14, [11, 49, 67, 55, 43], ⟨139, true, (72273/500000)⟩⟩, ⟨.polynomial 64, [54, 63, 18, 22, 0, 26, 37], ⟨369, true, (120131/1000000)⟩⟩, ⟨.polynomial 31, [63, 1, 60, 57, 24, 55, 41], ⟨569, true, (119419/500000)⟩⟩, ⟨.polynomial 66, [78, 4, 9, 10, 77, 19, 49], ⟨278, true, (109113/500000)⟩⟩, ⟨.polynomial 67, [67, 51, 32, 0, 27, 23, 39], ⟨178, true, (59777/500000)⟩⟩, ⟨.polynomial 41, [66, 63, 2], ⟨259, true, (212419/500000)⟩⟩, ⟨.polynomial 44, [60, 26, 6], ⟨359, true, (421389/1000000)⟩⟩]
def state29 : List Endpoint := [⟨359, true, (421389/1000000)⟩, ⟨259, true, (212419/500000)⟩, ⟨178, true, (59777/500000)⟩, ⟨278, true, (109113/500000)⟩, ⟨569, true, (119419/500000)⟩, ⟨369, true, (120131/1000000)⟩, ⟨139, true, (72273/500000)⟩, ⟨579, true, (3803/25000)⟩] ++ kept29
theorem checked29 : replayWithCorners facts clauses kept29 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 46, [55, 8, 25], ⟨568, true, (34333/100000)⟩⟩, ⟨.polynomial 47, [14, 45], ⟨234, true, (48781/250000)⟩⟩, ⟨.polynomial 48, [14, 47], ⟨379, true, (22111/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [42, 69, 76, 82, 81, 74, 26], ⟨368, true, (27787/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [57, 15, 41, 40, 19, 67, 63], ⟨468, true, (519/2500)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [58, 66, 45, 22, 20, 68, 64], ⟨478, true, (125217/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [58, 66, 27, 42, 20, 29, 8], ⟨678, true, (149623/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [45, 26, 80, 43, 81, 13, 29], ⟨169, true, (20879/200000)⟩⟩]
def state30 : List Endpoint := [⟨169, true, (20879/200000)⟩, ⟨678, true, (149623/1000000)⟩, ⟨478, true, (125217/1000000)⟩, ⟨468, true, (519/2500)⟩, ⟨368, true, (27787/250000)⟩, ⟨379, true, (22111/125000)⟩, ⟨234, true, (48781/250000)⟩, ⟨568, true, (34333/100000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [59, 66, 28, 84, 86, 71, 17], ⟨378, true, (114499/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [58, 8, 81, 46, 91, 22, 80], ⟨236, true, (128031/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [59, 18, 24, 50, 92, 23, 81], ⟨237, true, (27417/125000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [58, 72, 78, 0, 12, 11], ⟨579, true, (152239/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [59, 73, 79, 1, 42, 18, 68], ⟨179, true, (26179/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [59, 73, 46, 3, 25, 10, 0], ⟨679, true, (6879/40000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [59, 19, 79, 4, 94, 32, 88], ⟨16, true, (8637/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [57, 72, 27, 46, 95, 31, 89], ⟨17, true, (230637/1000000)⟩⟩]
def state31 : List Endpoint := [⟨17, true, (230637/1000000)⟩, ⟨16, true, (8637/62500)⟩, ⟨679, true, (6879/40000)⟩, ⟨179, true, (26179/250000)⟩, ⟨579, true, (152239/1000000)⟩, ⟨237, true, (27417/125000)⟩, ⟨236, true, (128031/1000000)⟩, ⟨378, true, (114499/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [57, 70, 4, 24, 27, 12, 21], ⟨367, true, (28993/200000)⟩⟩, ⟨.polynomial 50, [53, 2, 77], ⟨13, true, (172129/500000)⟩⟩, ⟨.polynomial 69, [54, 91, 1], ⟨37, true, (351031/1000000)⟩⟩, ⟨.polynomial 72, [95, 3, 77], ⟨14, true, (416637/1000000)⟩⟩, ⟨.polynomial 51, [97, 92, 15], ⟨48, true, (246/625)⟩⟩, ⟨.polynomial 52, [94, 93, 14], ⟨78, true, (335623/1000000)⟩⟩, ⟨.polynomial 0, [11, 89, 83], ⟨235, true, (50667/125000)⟩⟩, ⟨.polynomial 53, [13, 56, 83], ⟨123, true, (4932/15625)⟩⟩]
def state32 : List Endpoint := [⟨123, true, (4932/15625)⟩, ⟨235, true, (50667/125000)⟩, ⟨78, true, (335623/1000000)⟩, ⟨48, true, (246/625)⟩, ⟨14, true, (416637/1000000)⟩, ⟨37, true, (351031/1000000)⟩, ⟨13, true, (172129/500000)⟩, ⟨367, true, (28993/200000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨123, true, (4932/15625)⟩, ⟨235, true, (50667/125000)⟩, ⟨78, true, (335623/1000000)⟩, ⟨48, true, (246/625)⟩, ⟨14, true, (416637/1000000)⟩, ⟨37, true, (351031/1000000)⟩, ⟨13, true, (172129/500000)⟩, ⟨367, true, (28993/200000)⟩, ⟨17, true, (230637/1000000)⟩, ⟨16, true, (8637/62500)⟩, ⟨679, true, (6879/40000)⟩, ⟨179, true, (26179/250000)⟩, ⟨579, true, (152239/1000000)⟩, ⟨378, true, (114499/1000000)⟩, ⟨169, true, (20879/200000)⟩, ⟨678, true, (149623/1000000)⟩, ⟨478, true, (125217/1000000)⟩, ⟨379, true, (22111/125000)⟩, ⟨234, true, (48781/250000)⟩, ⟨259, true, (212419/500000)⟩, ⟨129, true, (5329/50000)⟩, ⟨247, true, (4257/31250)⟩, ⟨246, true, (68831/500000)⟩, ⟨126, true, (94617/1000000)⟩, ⟨345, true, (159397/1000000)⟩, ⟨149, true, (25469/250000)⟩, ⟨36, true, (56533/500000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨37, false, (134209/250000)⟩, ⟨27, false, (458253/1000000)⟩, ⟨57, true, (97217/500000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨245, false, (527227046949/1000000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 21, 22, 25, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 55, [56, 55, 10], ⟨279, true, (14319/40000)⟩⟩, ⟨.polynomial 56, [52, 8, 46], ⟨356, true, (66193/200000)⟩⟩, ⟨.polynomial 57, [53, 19, 14], ⟨359, true, (422127/1000000)⟩⟩, ⟨.polynomial 73, [4, 56, 64, 27, 41], ⟨358, true, (14687/125000)⟩⟩, ⟨.polynomial 62, [4, 57, 65, 58, 42], ⟨138, true, (185793/1000000)⟩⟩, ⟨.polynomial 11, [35, 1, 70, 56, 48], ⟨578, true, (50531/500000)⟩⟩, ⟨.polynomial 63, [63, 3, 25, 57, 43], ⟨579, true, (38093/250000)⟩⟩, ⟨.polynomial 14, [13, 53, 71, 59, 47], ⟨139, true, (28911/200000)⟩⟩]
def state33 : List Endpoint := [⟨139, true, (28911/200000)⟩, ⟨579, true, (38093/250000)⟩, ⟨578, true, (50531/500000)⟩, ⟨138, true, (185793/1000000)⟩, ⟨358, true, (14687/125000)⟩, ⟨359, true, (422127/1000000)⟩, ⟨356, true, (66193/200000)⟩, ⟨279, true, (14319/40000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 64, [58, 67, 22, 26, 0, 30, 41], ⟨369, true, (120479/1000000)⟩⟩, ⟨.polynomial 31, [67, 1, 64, 61, 28, 59, 45], ⟨569, true, (29861/125000)⟩⟩, ⟨.polynomial 66, [82, 4, 11, 12, 81, 23, 53], ⟨278, true, (54853/250000)⟩⟩, ⟨.polynomial 67, [71, 55, 36, 0, 31, 27, 43], ⟨178, true, (119733/1000000)⟩⟩, ⟨.polynomial 41, [70, 67, 2], ⟨259, true, (53111/125000)⟩⟩, ⟨.polynomial 44, [64, 30, 6], ⟨359, true, (21113/50000)⟩⟩, ⟨.polynomial 46, [59, 8, 29], ⟨568, true, (68737/200000)⟩⟩, ⟨.polynomial 47, [16, 49], ⟨234, true, (49109/250000)⟩⟩]
def state34 : List Endpoint := [⟨234, true, (49109/250000)⟩, ⟨568, true, (68737/200000)⟩, ⟨359, true, (21113/50000)⟩, ⟨259, true, (53111/125000)⟩, ⟨178, true, (119733/1000000)⟩, ⟨278, true, (54853/250000)⟩, ⟨569, true, (29861/125000)⟩, ⟨369, true, (120479/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 48, [15, 51], ⟨379, true, (177083/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [46, 73, 80, 86, 85, 78, 30], ⟨368, true, (22231/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [61, 16, 45, 44, 21, 71, 67], ⟨468, true, (26007/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [62, 70, 49, 24, 22, 72, 68], ⟨478, true, (12533/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 70, 29, 46, 22, 33, 8], ⟨678, true, (29943/200000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [49, 28, 84, 47, 85, 13, 32], ⟨169, true, (52199/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [63, 70, 30, 88, 90, 75, 17], ⟨378, true, (57259/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [62, 8, 85, 50, 95, 24, 84], ⟨236, true, (128337/1000000)⟩⟩]
def state35 : List Endpoint := [⟨236, true, (128337/1000000)⟩, ⟨378, true, (57259/500000)⟩, ⟨169, true, (52199/500000)⟩, ⟨678, true, (29943/200000)⟩, ⟨478, true, (12533/100000)⟩, ⟨468, true, (26007/125000)⟩, ⟨368, true, (22231/200000)⟩, ⟨379, true, (177083/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [63, 18, 26, 54, 96, 25, 85], ⟨237, true, (13783/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [62, 76, 82, 0, 12, 11], ⟨579, true, (30481/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [63, 77, 83, 1, 46, 18, 72], ⟨179, true, (52359/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [63, 77, 50, 3, 26, 10, 0], ⟨679, true, (86049/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [63, 19, 83, 4, 98, 34, 92], ⟨16, true, (69101/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [61, 76, 28, 50, 99, 33, 93], ⟨17, true, (115691/500000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [61, 74, 4, 24, 28, 12, 21], ⟨367, true, (145051/1000000)⟩⟩, ⟨.polynomial 50, [57, 2, 81], ⟨13, true, (86067/250000)⟩⟩]
def state36 : List Endpoint := [⟨13, true, (86067/250000)⟩, ⟨367, true, (145051/1000000)⟩, ⟨17, true, (115691/500000)⟩, ⟨16, true, (69101/500000)⟩, ⟨679, true, (86049/500000)⟩, ⟨179, true, (52359/500000)⟩, ⟨579, true, (30481/200000)⟩, ⟨237, true, (13783/62500)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨13, true, (86067/250000)⟩, ⟨367, true, (145051/1000000)⟩, ⟨17, true, (115691/500000)⟩, ⟨16, true, (69101/500000)⟩, ⟨679, true, (86049/500000)⟩, ⟨179, true, (52359/500000)⟩, ⟨579, true, (30481/200000)⟩, ⟨237, true, (13783/62500)⟩, ⟨236, true, (128337/1000000)⟩, ⟨378, true, (57259/500000)⟩, ⟨169, true, (52199/500000)⟩, ⟨678, true, (29943/200000)⟩, ⟨478, true, (12533/100000)⟩, ⟨468, true, (26007/125000)⟩, ⟨379, true, (177083/1000000)⟩, ⟨234, true, (49109/250000)⟩, ⟨259, true, (53111/125000)⟩, ⟨129, true, (5329/50000)⟩, ⟨247, true, (4257/31250)⟩, ⟨246, true, (68831/500000)⟩, ⟨126, true, (94617/1000000)⟩, ⟨345, true, (159397/1000000)⟩, ⟨149, true, (25469/250000)⟩, ⟨36, true, (56533/500000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨37, false, (134209/250000)⟩, ⟨27, false, (458253/1000000)⟩, ⟨57, true, (97217/500000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨245, false, (527227046949/1000000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 19, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.polynomial 69, [23, 60, 1], ⟨37, true, (351117/1000000)⟩⟩, ⟨.polynomial 72, [64, 3, 46], ⟨14, true, (208691/500000)⟩⟩, ⟨.polynomial 51, [66, 61, 15], ⟨48, true, (49257/125000)⟩⟩, ⟨.polynomial 52, [63, 62, 14], ⟨78, true, (67143/200000)⟩⟩, ⟨.polynomial 0, [11, 58, 52], ⟨235, true, (6352/15625)⟩⟩, ⟨.polynomial 53, [13, 25, 52], ⟨123, true, (157977/500000)⟩⟩, ⟨.polynomial 55, [59, 58, 10], ⟨279, true, (179049/500000)⟩⟩, ⟨.polynomial 56, [55, 8, 49], ⟨356, true, (331051/1000000)⟩⟩]
def state37 : List Endpoint := [⟨356, true, (331051/1000000)⟩, ⟨279, true, (179049/500000)⟩, ⟨123, true, (157977/500000)⟩, ⟨235, true, (6352/15625)⟩, ⟨78, true, (67143/200000)⟩, ⟨48, true, (49257/125000)⟩, ⟨14, true, (208691/500000)⟩, ⟨37, true, (351117/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 57, [56, 22, 14], ⟨359, true, (52811/125000)⟩⟩, ⟨.polynomial 73, [4, 59, 67, 30, 44], ⟨358, true, (7359/62500)⟩⟩, ⟨.polynomial 62, [4, 60, 68, 61, 45], ⟨138, true, (2904/15625)⟩⟩, ⟨.polynomial 11, [38, 1, 73, 59, 51], ⟨578, true, (101117/1000000)⟩⟩, ⟨.polynomial 63, [66, 3, 28, 60, 46], ⟨579, true, (76223/500000)⟩⟩, ⟨.polynomial 14, [13, 56, 74, 62, 50], ⟨139, true, (36139/250000)⟩⟩, ⟨.polynomial 64, [61, 70, 24, 29, 0, 33, 44], ⟨369, true, (120637/1000000)⟩⟩, ⟨.polynomial 31, [70, 1, 67, 64, 31, 62, 48], ⟨569, true, (119449/500000)⟩⟩]
def state38 : List Endpoint := [⟨569, true, (119449/500000)⟩, ⟨369, true, (120637/1000000)⟩, ⟨139, true, (36139/250000)⟩, ⟨579, true, (76223/500000)⟩, ⟨578, true, (101117/1000000)⟩, ⟨138, true, (2904/15625)⟩, ⟨358, true, (7359/62500)⟩, ⟨359, true, (52811/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 66, [85, 4, 11, 12, 84, 25, 56], ⟨278, true, (54983/250000)⟩⟩, ⟨.polynomial 67, [74, 58, 39, 0, 34, 29, 46], ⟨178, true, (11981/100000)⟩⟩, ⟨.polynomial 41, [73, 70, 2], ⟨259, true, (212449/500000)⟩⟩, ⟨.polynomial 44, [67, 33, 6], ⟨359, true, (422529/1000000)⟩⟩, ⟨.polynomial 46, [62, 8, 31], ⟨568, true, (42979/125000)⟩⟩, ⟨.polynomial 47, [16, 52], ⟨234, true, (98507/500000)⟩⟩, ⟨.polynomial 48, [15, 54], ⟨379, true, (22143/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [49, 76, 83, 89, 88, 81, 32], ⟨368, true, (111159/1000000)⟩⟩]
def state39 : List Endpoint := [⟨368, true, (111159/1000000)⟩, ⟨379, true, (22143/125000)⟩, ⟨234, true, (98507/500000)⟩, ⟨568, true, (42979/125000)⟩, ⟨359, true, (422529/1000000)⟩, ⟨259, true, (212449/500000)⟩, ⟨178, true, (11981/100000)⟩, ⟨278, true, (54983/250000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [64, 16, 48, 47, 21, 74, 70], ⟨468, true, (208261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [65, 73, 52, 24, 22, 75, 71], ⟨478, true, (125379/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 73, 29, 49, 22, 35, 8], ⟨678, true, (37439/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [52, 28, 87, 50, 88, 13, 32], ⟨169, true, (104399/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [66, 73, 30, 91, 93, 78, 17], ⟨378, true, (57263/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [65, 8, 88, 53, 98, 24, 87], ⟨236, true, (16059/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 18, 26, 57, 99, 25, 88], ⟨237, true, (221049/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [65, 79, 85, 0, 12, 11], ⟨579, true, (30491/200000)⟩⟩]
def state40 : List Endpoint := [⟨579, true, (30491/200000)⟩, ⟨237, true, (221049/1000000)⟩, ⟨236, true, (16059/125000)⟩, ⟨378, true, (57263/500000)⟩, ⟨169, true, (104399/1000000)⟩, ⟨678, true, (37439/250000)⟩, ⟨478, true, (125379/1000000)⟩, ⟨468, true, (208261/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨579, true, (30491/200000)⟩, ⟨237, true, (221049/1000000)⟩, ⟨236, true, (16059/125000)⟩, ⟨378, true, (57263/500000)⟩, ⟨169, true, (104399/1000000)⟩, ⟨678, true, (37439/250000)⟩, ⟨478, true, (125379/1000000)⟩, ⟨468, true, (208261/1000000)⟩, ⟨368, true, (111159/1000000)⟩, ⟨379, true, (22143/125000)⟩, ⟨234, true, (98507/500000)⟩, ⟨259, true, (212449/500000)⟩, ⟨369, true, (120637/1000000)⟩, ⟨578, true, (101117/1000000)⟩, ⟨356, true, (331051/1000000)⟩, ⟨279, true, (179049/500000)⟩, ⟨14, true, (208691/500000)⟩, ⟨13, true, (86067/250000)⟩, ⟨179, true, (52359/500000)⟩, ⟨129, true, (5329/50000)⟩, ⟨247, true, (4257/31250)⟩, ⟨246, true, (68831/500000)⟩, ⟨126, true, (94617/1000000)⟩, ⟨345, true, (159397/1000000)⟩, ⟨149, true, (25469/250000)⟩, ⟨36, true, (56533/500000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨27, false, (458253/1000000)⟩, ⟨57, true, (97217/500000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨124, false, (434976823271/500000000000)⟩, ⟨239, false, (258471/500000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨15, false, (18773295211/31250000000)⟩, ⟨14, false, (347377/500000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (147378828373/250000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (721681159/1250000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (80479990819/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 17, 20, 24, 25, 30, 32, 37, 49, 50, 51, 52, 53, 54, 55, 56, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [33, 47, 22, 2, 15, 9, 18], ⟨679, true, (21517/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [33, 13, 53, 3, 68, 18, 62], ⟨16, true, (34551/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [32, 46, 17, 22, 69, 18, 63], ⟨17, true, (231749/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [32, 44, 3, 16, 17, 11, 15], ⟨367, true, (36273/250000)⟩⟩, ⟨.polynomial 50, [29, 2, 51], ⟨13, true, (34427/100000)⟩⟩, ⟨.polynomial 69, [30, 65, 1], ⟨37, true, (175579/500000)⟩⟩, ⟨.polynomial 72, [69, 3, 51], ⟨14, true, (417749/1000000)⟩⟩, ⟨.polynomial 51, [71, 66, 14], ⟨48, true, (394261/1000000)⟩⟩]
def state41 : List Endpoint := [⟨48, true, (394261/1000000)⟩, ⟨14, true, (417749/1000000)⟩, ⟨37, true, (175579/500000)⟩, ⟨13, true, (34427/100000)⟩, ⟨367, true, (36273/250000)⟩, ⟨17, true, (231749/1000000)⟩, ⟨16, true, (34551/250000)⟩, ⟨679, true, (21517/125000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 52, [68, 67, 13], ⟨78, true, (83939/250000)⟩⟩, ⟨.polynomial 0, [10, 63, 57], ⟨235, true, (407049/1000000)⟩⟩, ⟨.polynomial 53, [12, 32, 57], ⟨123, true, (316089/1000000)⟩⟩, ⟨.polynomial 55, [64, 63, 10], ⟨279, true, (44767/125000)⟩⟩, ⟨.polynomial 56, [60, 8, 54], ⟨356, true, (82773/250000)⟩⟩, ⟨.polynomial 57, [61, 22, 13], ⟨359, true, (422599/1000000)⟩⟩, ⟨.polynomial 73, [4, 64, 72, 37, 49], ⟨358, true, (29463/250000)⟩⟩, ⟨.polynomial 62, [4, 65, 73, 66, 50], ⟨138, true, (46471/250000)⟩⟩]
def state42 : List Endpoint := [⟨138, true, (46471/250000)⟩, ⟨358, true, (29463/250000)⟩, ⟨359, true, (422599/1000000)⟩, ⟨356, true, (82773/250000)⟩, ⟨279, true, (44767/125000)⟩, ⟨123, true, (316089/1000000)⟩, ⟨235, true, (407049/1000000)⟩, ⟨78, true, (83939/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 11, [44, 1, 78, 64, 56], ⟨578, true, (50571/500000)⟩⟩, ⟨.polynomial 63, [71, 3, 28, 65, 51], ⟨579, true, (38117/250000)⟩⟩, ⟨.polynomial 14, [13, 61, 79, 67, 55], ⟨139, true, (144557/1000000)⟩⟩, ⟨.polynomial 64, [66, 75, 23, 29, 0, 40, 50], ⟨369, true, (120707/1000000)⟩⟩, ⟨.polynomial 31, [75, 1, 72, 69, 31, 67, 53], ⟨569, true, (238901/1000000)⟩⟩, ⟨.polynomial 66, [90, 4, 11, 12, 89, 24, 61], ⟨278, true, (688/3125)⟩⟩, ⟨.polynomial 67, [79, 63, 46, 0, 41, 28, 52], ⟨178, true, (29961/250000)⟩⟩, ⟨.polynomial 41, [78, 75, 2], ⟨259, true, (424901/1000000)⟩⟩]
def state43 : List Endpoint := [⟨259, true, (424901/1000000)⟩, ⟨178, true, (29961/250000)⟩, ⟨278, true, (688/3125)⟩, ⟨569, true, (238901/1000000)⟩, ⟨369, true, (120707/1000000)⟩, ⟨139, true, (144557/1000000)⟩, ⟨579, true, (38117/250000)⟩, ⟨578, true, (50571/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 44, [72, 33, 6], ⟨359, true, (105653/250000)⟩⟩, ⟨.polynomial 46, [67, 8, 30], ⟨568, true, (171949/500000)⟩⟩, ⟨.polynomial 48, [14, 58], ⟨379, true, (88581/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,8, false⟩, [54, 80, 87, 93, 92, 85, 30], ⟨368, true, (2779/25000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [68, 15, 54, 53, 20, 78, 74], ⟨468, true, (208353/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [69, 77, 57, 23, 21, 79, 75], ⟨478, true, (125401/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [69, 77, 28, 55, 21, 33, 7], ⟨678, true, (74887/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [69, 76, 28, 94, 96, 81, 15], ⟨378, true, (11453/100000)⟩⟩]
def state44 : List Endpoint := [⟨378, true, (11453/100000)⟩, ⟨678, true, (74887/500000)⟩, ⟨478, true, (125401/1000000)⟩, ⟨468, true, (208353/1000000)⟩, ⟨368, true, (2779/25000)⟩, ⟨379, true, (88581/500000)⟩, ⟨568, true, (171949/500000)⟩, ⟨359, true, (105653/250000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨378, true, (11453/100000)⟩, ⟨678, true, (74887/500000)⟩, ⟨478, true, (125401/1000000)⟩, ⟨468, true, (208353/1000000)⟩, ⟨368, true, (2779/25000)⟩, ⟨379, true, (88581/500000)⟩, ⟨568, true, (171949/500000)⟩, ⟨359, true, (105653/250000)⟩, ⟨259, true, (424901/1000000)⟩, ⟨369, true, (120707/1000000)⟩, ⟨578, true, (50571/500000)⟩, ⟨356, true, (82773/250000)⟩, ⟨279, true, (44767/125000)⟩, ⟨235, true, (407049/1000000)⟩, ⟨78, true, (83939/250000)⟩, ⟨14, true, (417749/1000000)⟩, ⟨16, true, (34551/250000)⟩, ⟨179, true, (52359/500000)⟩, ⟨129, true, (5329/50000)⟩, ⟨247, true, (4257/31250)⟩, ⟨126, true, (94617/1000000)⟩, ⟨345, true, (159397/1000000)⟩, ⟨149, true, (25469/250000)⟩, ⟨36, true, (56533/500000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨57, true, (97217/500000)⟩, ⟨589, false, (157722005087/250000000000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨123, false, (225583408431/500000000000)⟩, ⟨235, false, (258471/500000)⟩, ⟨234, false, (13968548253/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (386768516533/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 15, 19, 20, 22, 23, 25, 30, 50, 51, 52, 54, 55, 56, 57, 58, 60, 61, 62, 65, 66, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 82, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 99, 100, 101] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [31, 6, 49, 24, 57, 13, 48], ⟨236, true, (128531/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [32, 11, 15, 26, 58, 14, 49], ⟨237, true, (110639/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [31, 43, 47, 0, 10, 9], ⟨579, true, (152471/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [31, 43, 23, 2, 15, 8, 20], ⟨679, true, (43037/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [31, 41, 16, 23, 59, 19, 55], ⟨17, true, (2899/12500)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [31, 39, 2, 15, 16, 9, 14], ⟨367, true, (14511/100000)⟩⟩, ⟨.polynomial 72, [59, 1, 44], ⟨14, true, (1306/3125)⟩⟩, ⟨.polynomial 51, [61, 56, 10], ⟨48, true, (394353/1000000)⟩⟩]
def state45 : List Endpoint := [⟨48, true, (394353/1000000)⟩, ⟨14, true, (1306/3125)⟩, ⟨367, true, (14511/100000)⟩, ⟨17, true, (2899/12500)⟩, ⟨679, true, (43037/250000)⟩, ⟨579, true, (152471/1000000)⟩, ⟨237, true, (110639/500000)⟩, ⟨236, true, (128531/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 52, [58, 57, 9], ⟨78, true, (167887/500000)⟩⟩, ⟨.polynomial 0, [7, 54, 50], ⟨235, true, (203639/500000)⟩⟩, ⟨.polynomial 55, [54, 53, 6], ⟨279, true, (89537/250000)⟩⟩, ⟨.polynomial 56, [52, 5, 46], ⟨356, true, (33111/100000)⟩⟩, ⟨.polynomial 73, [2, 54, 60, 33, 42], ⟨358, true, (1179/10000)⟩⟩, ⟨.polynomial 11, [38, 0, 65, 54, 46], ⟨578, true, (3161/31250)⟩⟩, ⟨.polynomial 66, [71, 0, 4, 5, 70, 14, 47], ⟨278, true, (220261/1000000)⟩⟩, ⟨.polynomial 67, [62, 49, 37, 0, 33, 17, 42], ⟨178, true, (119859/1000000)⟩⟩]
def state46 : List Endpoint := [⟨178, true, (119859/1000000)⟩, ⟨278, true, (220261/1000000)⟩, ⟨578, true, (3161/31250)⟩, ⟨358, true, (1179/10000)⟩, ⟨356, true, (33111/100000)⟩, ⟨279, true, (89537/250000)⟩, ⟨235, true, (203639/500000)⟩, ⟨78, true, (167887/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨178, true, (119859/1000000)⟩, ⟨578, true, (3161/31250)⟩, ⟨356, true, (33111/100000)⟩, ⟨279, true, (89537/250000)⟩, ⟨235, true, (203639/500000)⟩, ⟨78, true, (167887/500000)⟩, ⟨48, true, (394353/1000000)⟩, ⟨14, true, (1306/3125)⟩, ⟨378, true, (11453/100000)⟩, ⟨16, true, (34551/250000)⟩, ⟨247, true, (4257/31250)⟩, ⟨36, true, (56533/500000)⟩, ⟨56, true, (176427/1000000)⟩, ⟨57, true, (97217/500000)⟩, ⟨249, false, (26162458049/31250000000)⟩, ⟨58, false, (821993/1000000)⟩, ⟨13, false, (18773295211/31250000000)⟩, ⟨35, false, (54043/62500)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 2, 4, 5, 6, 7, 8, 9, 16, 32, 35, 39, 40, 41, 43, 47, 48, 49, 52, 53, 54, 55, 56, 57, 58, 59, 61, 62, 64, 65, 66, 67, 68, 69, 70, 71, 73] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [17, 2, 12, 11, 6, 24, 21], ⟨468, true, (41679/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [17, 23, 10, 12, 6, 9, 1], ⟨678, true, (149783/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [17, 3, 7, 15, 38, 6, 30], ⟨237, true, (110689/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [17, 22, 6, 13, 38, 10, 34], ⟨17, true, (115999/500000)⟩⟩, ⟨.polynomial 72, [37, 0, 24], ⟨14, true, (208999/500000)⟩⟩, ⟨.polynomial 51, [39, 34, 4], ⟨48, true, (78879/200000)⟩⟩, ⟨.polynomial 52, [36, 35, 4], ⟨78, true, (335783/1000000)⟩⟩, ⟨.polynomial 0, [4, 33, 30], ⟨235, true, (203689/500000)⟩⟩]
def state47 : List Endpoint := [⟨235, true, (203689/500000)⟩, ⟨78, true, (335783/1000000)⟩, ⟨48, true, (78879/200000)⟩, ⟨14, true, (208999/500000)⟩, ⟨17, true, (115999/500000)⟩, ⟨237, true, (110689/500000)⟩, ⟨678, true, (149783/1000000)⟩, ⟨468, true, (41679/200000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def factor0 : Polynomial := [(-1,[0, 1]), (1,[0, 2]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-78879/200000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-208999/500000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-203689/500000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10]), ((-335783/1000000),[])]
def factor16 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[0, 2]), (-1,[0, 1]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor25 : Polynomial := [(-1,[6]), (1,[1])]
def factor26 : Polynomial := [(1,[4]),(-1,[3])]
def factor27 : Polynomial := [(1,[3]),(-1,[3,1]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨23, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,3) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,3)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (78879/200000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((78879/200000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
    rw [← hsg] at he
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨58, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,5,8) false hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (0,5,8)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨14, true, (208999/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((208999/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
    rw [← hsg] at he
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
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
  · have he := hb (⟨235, true, (203689/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((203689/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨78, true, (335783/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,7,8) false hs (by decide) (by decide +kernel)
    change (((335783/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,7,8)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t2
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((45859/250000),(52747/125000)), ((4497/12500),(114079/250000)), ((381853/500000),(107911/125000)), ((72629/125000),(107911/125000)), ((288967/500000),(107911/125000)), ((65123/100000),(872313/1000000)), ((4497/12500),(114079/250000)), ((276299/1000000),(404589/1000000)), ((8794/15625),(770609/1000000)), ((259541/500000),(774523/1000000)), ((92153/100000),1), ((45859/250000),(396889/1000000)), ((67501/500000),(149029/500000)), ((80631/100000),1)]

def box0 : Box := [((2811/15625),(454763/1000000)), ((173873/500000),(45731/100000)), ((188781/250000),(54043/62500)), ((286201/500000),(54043/62500)), ((113393/200000),(54043/62500)), ((622179/1000000),(872761/1000000)), ((173873/500000),(115847/250000)), ((27081/100000),(209911/500000)), ((275401/500000),(48261/62500)), ((50847/100000),(12121/15625)), ((452117/500000),1), ((2811/15625),(40231/100000)), ((67113/500000),(150177/500000)), ((777163/1000000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(2811/15625)⟩, ⟨1,3,true,(286201/500000)⟩, ⟨2,11,false,(40231/100000)⟩, ⟨3,0,false,(454763/1000000)⟩, ⟨4,12,true,(67113/500000)⟩, ⟨5,11,true,(2811/15625)⟩, ⟨6,1,false,(45731/100000)⟩, ⟨6,2,true,(188781/250000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((2811/15625),(454763/1000000)), ((173873/500000),(45731/100000)), ((188781/250000),(864191/1000000)), ((286201/500000),(54043/62500)), ((113393/200000),(54043/62500)), ((126647/200000),(218171/250000)), ((173873/500000),(115847/250000)), ((27081/100000),(206953/500000)), ((275401/500000),(48261/62500)), ((50847/100000),(9691/12500)), ((7309/8000),1), ((2811/15625),(40231/100000)), ((67113/500000),(74867/250000)), ((788381/1000000),1)]
def cutGroup1 : List Cut := [⟨7,12,false,(74867/250000)⟩, ⟨8,2,false,(864191/1000000)⟩, ⟨8,10,true,(7309/8000)⟩, ⟨9,5,false,(218171/250000)⟩, ⟨9,13,true,(788381/1000000)⟩, ⟨10,5,true,(126647/200000)⟩, ⟨10,7,false,(206953/500000)⟩, ⟨11,9,false,(9691/12500)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((180077/1000000),(224093/500000)), ((173873/500000),(45731/100000)), ((188781/250000),(864191/1000000)), ((286201/500000),(54043/62500)), ((113393/200000),(864191/1000000)), ((126647/200000),(218171/250000)), ((22023/62500),(115847/250000)), ((34113/125000),(206953/500000)), ((276897/500000),(771577/1000000)), ((515687/1000000),(9691/12500)), ((7309/8000),1), ((2811/15625),(40231/100000)), ((67113/500000),(74867/250000)), ((788381/1000000),1)]
def cutGroup2 : List Cut := [⟨12,0,false,(224093/500000)⟩, ⟨12,7,true,(34113/125000)⟩, ⟨13,6,true,(22023/62500)⟩, ⟨14,8,false,(771577/1000000)⟩, ⟨15,9,true,(515687/1000000)⟩, ⟨16,8,true,(276897/500000)⟩, ⟨17,4,false,(864191/1000000)⟩, ⟨18,0,true,(180077/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((180077/1000000),(224093/500000)), ((22023/62500),(45731/100000)), ((188781/250000),(864157/1000000)), ((286201/500000),(54043/62500)), ((113393/200000),(864157/1000000)), ((126647/200000),(872591/1000000)), ((22023/62500),(45731/100000)), ((34113/125000),(206953/500000)), ((17357/31250),(771577/1000000)), ((515687/1000000),(9691/12500)), ((7309/8000),1), ((180077/1000000),(40231/100000)), ((134293/1000000),(74867/250000)), ((788381/1000000),1)]
def cutGroup3 : List Cut := [⟨19,11,true,(180077/1000000)⟩, ⟨20,2,false,(864157/1000000)⟩, ⟨21,4,false,(864157/1000000)⟩, ⟨22,5,false,(872591/1000000)⟩, ⟨23,12,true,(134293/1000000)⟩, ⟨24,8,true,(17357/31250)⟩, ⟨25,1,true,(22023/62500)⟩, ⟨25,6,false,(45731/100000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((36343/200000),(224093/500000)), ((22023/62500),(45731/100000)), ((188781/250000),(864157/1000000)), ((71809/125000),(864157/1000000)), ((286201/500000),(864157/1000000)), ((126647/200000),(872591/1000000)), ((22023/62500),(45731/100000)), ((34113/125000),(206953/500000)), ((17357/31250),(771577/1000000)), ((515687/1000000),(9691/12500)), ((7309/8000),1), ((36343/200000),(99711/250000)), ((134611/1000000),(74867/250000)), ((788381/1000000),1)]
def cutGroup4 : List Cut := [⟨26,3,false,(864157/1000000)⟩, ⟨26,4,true,(286201/500000)⟩, ⟨27,3,true,(359/625)⟩, ⟨0,0,true,(36343/200000)⟩, ⟨1,3,true,(71809/125000)⟩, ⟨2,11,false,(99711/250000)⟩, ⟨4,12,true,(134611/1000000)⟩, ⟨5,11,true,(36343/200000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((36343/200000),(224093/500000)), ((22023/62500),(456779/1000000)), ((379873/500000),(34549/40000)), ((71809/125000),(864157/1000000)), ((286201/500000),(864157/1000000)), ((321413/500000),(218131/250000)), ((22023/62500),(45731/100000)), ((34113/125000),(206953/500000)), ((17357/31250),(771577/1000000)), ((515687/1000000),(9691/12500)), ((183577/200000),1), ((36343/200000),(99711/250000)), ((134611/1000000),(37339/125000)), ((159597/200000),1)]
def cutGroup5 : List Cut := [⟨6,1,false,(456779/1000000)⟩, ⟨6,2,true,(379873/500000)⟩, ⟨7,12,false,(37339/125000)⟩, ⟨8,2,false,(34549/40000)⟩, ⟨8,10,true,(183577/200000)⟩, ⟨9,5,false,(218131/250000)⟩, ⟨9,13,true,(159597/200000)⟩, ⟨10,5,true,(321413/500000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((36343/200000),(216271/500000)), ((22023/62500),(456779/1000000)), ((379873/500000),(34549/40000)), ((71809/125000),(864157/1000000)), ((286201/500000),(864157/1000000)), ((321413/500000),(218131/250000)), ((44541/125000),(45731/100000)), ((54943/200000),(204447/500000)), ((111847/200000),(38553/50000)), ((258749/500000),(774877/1000000)), ((183577/200000),1), ((36343/200000),(99711/250000)), ((134611/1000000),(37339/125000)), ((159597/200000),1)]
def cutGroup6 : List Cut := [⟨10,7,false,(204447/500000)⟩, ⟨11,9,false,(774877/1000000)⟩, ⟨12,0,false,(216271/500000)⟩, ⟨12,7,true,(54943/200000)⟩, ⟨13,6,true,(44541/125000)⟩, ⟨14,8,false,(38553/50000)⟩, ⟨15,9,true,(258749/500000)⟩, ⟨16,8,true,(111847/200000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((181869/1000000),(216271/500000)), ((22023/62500),(456779/1000000)), ((379873/500000),(431847/500000)), ((71809/125000),(864157/1000000)), ((286201/500000),(431847/500000)), ((321413/500000),(872443/1000000)), ((44541/125000),(45731/100000)), ((54943/200000),(204447/500000)), ((69923/125000),(38553/50000)), ((258749/500000),(774877/1000000)), ((183577/200000),1), ((181869/1000000),(99711/250000)), ((13467/100000),(37339/125000)), ((159597/200000),1)]
def cutGroup7 : List Cut := [⟨17,4,false,(34549/40000)⟩, ⟨18,0,true,(181869/1000000)⟩, ⟨19,11,true,(181869/1000000)⟩, ⟨20,2,false,(431847/500000)⟩, ⟨21,4,false,(431847/500000)⟩, ⟨22,5,false,(872443/1000000)⟩, ⟨23,12,true,(13467/100000)⟩, ⟨24,8,true,(69923/125000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((183299/1000000),(216271/500000)), ((44541/125000),(456779/1000000)), ((379873/500000),(431847/500000)), ((288967/500000),(431847/500000)), ((71809/125000),(431847/500000)), ((321413/500000),(872443/1000000)), ((44541/125000),(456779/1000000)), ((54943/200000),(204447/500000)), ((69923/125000),(38553/50000)), ((258749/500000),(774877/1000000)), ((183577/200000),1), ((181869/1000000),(396889/1000000)), ((2699/20000),(37339/125000)), ((159597/200000),1)]
def cutGroup8 : List Cut := [⟨25,1,true,(44541/125000)⟩, ⟨25,6,false,(456779/1000000)⟩, ⟨26,3,false,(431847/500000)⟩, ⟨26,4,true,(71809/125000)⟩, ⟨27,3,true,(288967/500000)⟩, ⟨0,0,true,(183299/1000000)⟩, ⟨2,11,false,(396889/1000000)⟩, ⟨4,12,true,(2699/20000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((183299/1000000),(216271/500000)), ((44541/125000),(114079/250000)), ((381853/500000),(172663/200000)), ((288967/500000),(431847/500000)), ((71809/125000),(431847/500000)), ((321413/500000),(13631/15625)), ((44541/125000),(456779/1000000)), ((54943/200000),(204447/500000)), ((69923/125000),(38553/50000)), ((258749/500000),(774877/1000000)), ((92153/100000),1), ((183299/1000000),(396889/1000000)), ((2699/20000),(149029/500000)), ((80631/100000),1)]
def cutGroup9 : List Cut := [⟨5,11,true,(183299/1000000)⟩, ⟨6,1,false,(114079/250000)⟩, ⟨6,2,true,(381853/500000)⟩, ⟨7,12,false,(149029/500000)⟩, ⟨8,2,false,(172663/200000)⟩, ⟨8,10,true,(92153/100000)⟩, ⟨9,5,false,(13631/15625)⟩, ⟨9,13,true,(80631/100000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((183299/1000000),(52747/125000)), ((44541/125000),(114079/250000)), ((381853/500000),(172663/200000)), ((288967/500000),(431847/500000)), ((71809/125000),(431847/500000)), ((65123/100000),(13631/15625)), ((4497/12500),(456779/1000000)), ((276299/1000000),(404589/1000000)), ((69923/125000),(770609/1000000)), ((259541/500000),(774523/1000000)), ((92153/100000),1), ((183299/1000000),(396889/1000000)), ((2699/20000),(149029/500000)), ((80631/100000),1)]
def cutGroup10 : List Cut := [⟨10,5,true,(65123/100000)⟩, ⟨10,7,false,(404589/1000000)⟩, ⟨11,9,false,(774523/1000000)⟩, ⟨12,0,false,(52747/125000)⟩, ⟨12,7,true,(276299/1000000)⟩, ⟨13,6,true,(4497/12500)⟩, ⟨14,8,false,(770609/1000000)⟩, ⟨15,9,true,(259541/500000)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((45859/250000),(52747/125000)), ((44541/125000),(114079/250000)), ((381853/500000),(107911/125000)), ((288967/500000),(431847/500000)), ((71809/125000),(107911/125000)), ((65123/100000),(872313/1000000)), ((4497/12500),(456779/1000000)), ((276299/1000000),(404589/1000000)), ((281281/500000),(770609/1000000)), ((259541/500000),(774523/1000000)), ((92153/100000),1), ((45859/250000),(396889/1000000)), ((67501/500000),(149029/500000)), ((80631/100000),1)]
def cutGroup11 : List Cut := [⟨16,8,true,(281281/500000)⟩, ⟨17,4,false,(172663/200000)⟩, ⟨18,0,true,(45859/250000)⟩, ⟨19,11,true,(45859/250000)⟩, ⟨20,2,false,(107911/125000)⟩, ⟨21,4,false,(107911/125000)⟩, ⟨22,5,false,(872313/1000000)⟩, ⟨23,12,true,(67501/500000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨24,8,true,(8794/15625)⟩, ⟨25,1,true,(4497/12500)⟩, ⟨25,6,false,(114079/250000)⟩, ⟨26,3,false,(107911/125000)⟩, ⟨26,4,true,(288967/500000)⟩, ⟨27,3,true,(72629/125000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hHQR hQRS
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
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hstate26 := replayWithCorners_sound hs hx hr hstate25 checked26
  have hstate27 := replayWithCorners_sound hs hx hr hstate26 checked27
  have hstate28 := replayWithCorners_sound hs hx hr hstate27 checked28
  have hkept29 := retain_endpoints hstate28 retainChecked29
  have hstate29 := replayWithCorners_sound hs hx hr hkept29 checked29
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hkept45 := retain_endpoints hstate44 retainChecked45
  have hstate45 := replayWithCorners_sound hs hx hr hkept45 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  exact coordinate_bounds p hbox hs hstate47


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,8,9) true, Bracket.fact (1,6,8) true, Bracket.fact (5,7,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (1,7,8) false, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (1,7,8) false :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,7,8) false hHQR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-77913819813/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    apply Bracket.fact_intro (0,4,6) false
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((122052911/1562500000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,6) false) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-70307639807/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb3 := (Bracket.fact (0,6,9) true) :: tb2
  have ht3 : AllHold (SFact.Holds W) tb3 :=
    List.forall_mem_cons.mpr ⟨hf2,ht2⟩
  have hf3 : SFact.Holds W (Bracket.fact (0,7,8) false) := by
    apply Bracket.fact_intro (0,7,8) false
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-25901364293/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb4 := (Bracket.fact (0,7,8) false) :: tb3
  have ht4 : AllHold (SFact.Holds W) tb4 :=
    List.forall_mem_cons.mpr ⟨hf3,ht3⟩
  have hf4 : SFact.Holds W (Bracket.fact (0,7,9) true) := by
    apply Bracket.fact_intro (0,7,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-55614935409/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    apply Bracket.fact_intro (2,5,6) true
    have hl := p.domain.abs_clearance (a := 2) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 5 6 false
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((18137370987/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb6 := (Bracket.fact (2,5,6) true) :: tb5
  have ht6 : AllHold (SFact.Holds W) tb6 :=
    List.forall_mem_cons.mpr ⟨hf5,ht5⟩
  have hf6 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-19138838557/62500000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb7 := (Bracket.fact (2,1,7) false) :: tb6
  have ht7 : AllHold (SFact.Holds W) tb7 :=
    List.forall_mem_cons.mpr ⟨hf6,ht6⟩
  have hf7 : SFact.Holds W (Bracket.fact (2,6,8) false) := by
    apply Bracket.fact_intro (2,6,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-58447237473/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb8 := (Bracket.fact (2,6,8) false) :: tb7
  have ht8 : AllHold (SFact.Holds W) tb8 :=
    List.forall_mem_cons.mpr ⟨hf7,ht7⟩
  have hf8 : SFact.Holds W (Bracket.fact (2,7,8) false) := by
    apply Bracket.fact_intro (2,7,8) false
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-116744779071/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb9 := (Bracket.fact (2,7,8) false) :: tb8
  have ht9 : AllHold (SFact.Holds W) tb9 :=
    List.forall_mem_cons.mpr ⟨hf8,ht8⟩
  have hf9 : SFact.Holds W (Bracket.fact (2,7,9) true) := by
    apply Bracket.fact_intro (2,7,9) true
    have hl := p.domain.abs_clearance (a := 2) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-42005223539/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (2,7,9) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (3,5,6) true) := by
    apply Bracket.fact_intro (3,5,6) true
    have hl := p.domain.abs_clearance (a := 3) (b := 5) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-58057173073/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,5,6) true) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (3,6,9) false) := by
    apply Bracket.fact_intro (3,6,9) false
    have hl := p.domain.abs_clearance (a := 3) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((1628772939/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (3,7,9) true) := by
    apply Bracket.fact_intro (3,7,9) true
    have hl := p.domain.abs_clearance (a := 3) (b := 7) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 3 7 9 false
            [(-1,[8, 13]), (1,[2, 13]), (1,[9, 12]), (-1,[2, 9])] ((353564057/50000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (3,7,9) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-26826066179/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (4,1,6) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-123166398229/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (4,6,9) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-138964995777/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (5,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (5,7,8) true) := by
    apply Bracket.fact_intro (5,7,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 7 8 false
            [(-1,[8, 11]), (1,[8]), (1,[4, 11]), (1,[9, 10]), (-1,[4, 9]), (-1,[10])] ((1247788647/15625000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb17 := (Bracket.fact (5,7,8) true) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((-6912596913/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (1,6,8) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  have hf18 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-28956669563/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb19 := (Bracket.fact (6,8,9) true) :: tb18
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    List.forall_mem_cons.mpr ⟨hf18,ht18⟩
  let tb20 := (Bracket.fact (7,9,4) false) :: tb19
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht19 (by rfl)
  have hf20 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    have hout : ¬ InTriangle (W 7) (V 4) (V 0) (V 1) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 4) (j := 0) (k := 1) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.1
      rw [← sarea_cycle (V 4) (V 0) (V 1)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 4 0 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (0,2,7)) (sg := true) ht20 (by decide)) (Bracket.read_sound (b := (2,4,7)) (sg := true) ht20 (by decide))
    apply Bracket.fact_intro (0,4,7) true
    change 0 < sarea (W 0) (W 4) (W 7)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb21 := (Bracket.fact (0,4,7) true) :: tb20
  have ht21 : AllHold (SFact.Holds W) tb21 :=
    List.forall_mem_cons.mpr ⟨hf20,ht20⟩
  have hf21 : SFact.Holds W (Bracket.fact (2,5,7) false) := by
    have hout : ¬ InTriangle (W 7) (V 1) (V 5) (V 0) := by
      intro hfar
      have hnear := hc.triangle_at_entry hP (by simp) (by change V 1 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 1) (j := 5) (k := 0) (by decide) (by decide) (by decide) hnear hfar
      have hcap := p.long_triangle_caps.2.2.2.1
      rw [sarea_cycle (V 0) (V 1) (V 5)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 2 5 7 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (5,0,7)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (0,2,7)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (2,5,7) false
    exact h
  let tb22 := (Bracket.fact (2,5,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨467, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor4 : Polynomial := [(-1,[6]), (1,[1])]
def factor5 : Polynomial := [(-1,[7]), (1,[0]), (1,[3, 6]), (-1,[0, 6]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor7 : Polynomial := [(-1,[4, 9]), (1,[1, 9]), (1,[8]), (-1,[1]), ((-93/1000),[])]
def factor8 : Polynomial := [(-1,[6, 9]), (1,[1, 9]), (1,[7, 8]), (-1,[1, 7]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 9]), (1,[3, 6]), (1,[9]), (1,[7, 8]), (-1,[7]), (-1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[1]), ((-4497/12500),[])]
def factor13 : Polynomial := [(-1,[7]), ((404589/1000000),[])]
def factor14 : Polynomial := [(1,[0]), ((-45859/250000),[])]
def factor15 : Polynomial := [(1,[6]), ((-4497/12500),[])]
def factor16 : Polynomial := [(-1,[9]), ((774523/1000000),[])]
def factor17 : Polynomial := [(1,[11]), ((-45859/250000),[])]
def factor18 : Polynomial := [(1,[12]), ((-67501/500000),[])]
def factor19 : Polynomial := [(1,[2]), ((-381853/500000),[])]
def factor20 : Polynomial := [(1,[3]), ((-72629/125000),[])]
def factor21 : Polynomial := [(-1,[2]), ((107911/125000),[])]
def factor22 : Polynomial := [(-1,[3]), ((107911/125000),[])]
def factor23 : Polynomial := [(-1,[6]), ((114079/250000),[])]
def factor24 : Polynomial := [(-1,[4]), ((107911/125000),[])]
def factor25 : Polynomial := [(-1,[5]), ((872313/1000000),[])]
def factor26 : Polynomial := [(1,[4]), ((-288967/500000),[])]
def factor27 : Polynomial := [(1,[9]), ((-259541/500000),[])]
def factor28 : Polynomial := [(1,[7]), ((-276299/1000000),[])]
def factor29 : Polynomial := [(-1,[8]), ((770609/1000000),[])]
def factor30 : Polynomial := [(1,[8]), ((-8794/15625),[])]
def factor31 : Polynomial := [(1,[13]), ((-80631/100000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31], [(69,[12, 13]), (9,[14, 15]), (17,[12, 16]), (11,[12, 17]), (42,[14, 18]), (28,[19, 20]), (12,[21, 22]), (76,[21, 16]), (51,[21, 17]), (9,[20, 23]), (8,[24, 25]), (2,[26, 27]), (49,[25, 18]), (31,[28, 29]), (61,[13, 30]), (100,[28, 18]), (40,[0]), (8,[1]), (42,[2]), (60,[3, 20]), (48,[4]), (92,[4, 16]), (100,[4, 31]), (9,[5]), (11,[6]), (78,[7]), (31,[8]), (100,[9]), (76,[10]), (60,[11])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t4
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t8
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := hb (⟨46, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,6) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,6)) at he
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
  · have he := hb (⟨257, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,7)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨267, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨269, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,6,9) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,6,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨467, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,6,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,6,7)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).1
    have h' : (4497/12500) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (404589/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (45859/250000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (4497/12500) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (774523/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (45859/250000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (67501/500000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).1
    have h' : (381853/500000) ≤ coords a h b c e f X 2 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (72629/125000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (107911/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (107911/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (114079/250000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (107911/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (872313/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (288967/500000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (259541/500000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (276299/1000000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (770609/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (8794/15625) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).1
    have h' : (80631/100000) ≤ coords a h b c e f X 13 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hHQR hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hHQR : OrientHolds false (Bracket.eval W (1,7,8)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hHQR hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hHQR hQRS
  exact Stage2.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hHQR hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmppmm
