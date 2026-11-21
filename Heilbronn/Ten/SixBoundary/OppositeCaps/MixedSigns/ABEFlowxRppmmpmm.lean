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

/-! The scalar contradiction of the AB/EF route Rppmmpmm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmpmm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (6,9,3) false, Bracket.fact (7,9,8) true, Bracket.fact (1,7,8) false, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,7,9) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false, Bracket.fact (5,7,8) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: Bracket.fact (5,7,8) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (5,7,8) false hFQR, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,9,8) true) :: (Bracket.fact (1,7,8) false) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: tb14
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨3, .hull 4, .central true, .hull 2, false, false⟩, ⟨3, .hull 3, .central true, .hull 2, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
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
  have hf21 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht21 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht21 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb22 := (Bracket.fact (0,4,6) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  have hf22 : SFact.Holds W (Bracket.fact (2,5,6) true) := by
    have hout : ¬ InTriangle (W 6) (V 5) (V 1) (V 4) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 5) (j := 1) (k := 4) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.2.1
      rw [← sarea_cycle (V 5) (V 1) (V 4)] at hc
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 5 2 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (2,4,6)) (sg := true) ht22 (by decide)) (Bracket.read_sound (b := (4,5,6)) (sg := true) ht22 (by decide))
    apply Bracket.fact_intro (2,5,6) true
    change 0 < sarea (W 2) (W 5) (W 6)
    rw [sarea_swap₁₂]
    exact neg_pos.mpr h
  let tb23 := (Bracket.fact (2,5,6) true) :: tb22
  have ht23 : AllHold (SFact.Holds W) tb23 :=
    List.forall_mem_cons.mpr ⟨hf22,ht22⟩
  exact ht23

def seeds : List Endpoint := [⟨489, false, (313420023263/500000000000)⟩, ⟨469, false, (307287352083/500000000000)⟩, ⟨148, false, (349357284819/500000000000)⟩, ⟨458, false, (169370546527/500000000000)⟩, ⟨456, false, (432935935791/1000000000000)⟩, ⟨138, false, (645330360783/1000000000000)⟩, ⟨349, false, (199146324707/250000000000)⟩, ⟨134, false, (434539724387/500000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨128, false, (11900099949/15625000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨125, false, (102832067061/125000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨246, false, (189964934829/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨123, false, (29440431669/62500000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨78, false, (304227/500000)⟩, ⟨18, false, (352113/500000)⟩, ⟨58, false, (415381/500000)⟩, ⟨15, false, (152623731963/250000000000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨37, false, (67421119727/100000000000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨34, false, (101961601337/125000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨148, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (279/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (65056167967/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (93/1000)⟩, ⟨346, true, (177237533991/1000000000000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (66847060261/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨28, true, (71071582719/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (4610126773/15625000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X) (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,8,9) false (313420023263/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((313420023263/500000000000))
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
    cap_seed hs (3,1,8) false (645330360783/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((645330360783/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (199146324707/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((199146324707/250000000000))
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
    cap_seed hs (2,1,8) false (11900099949/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((11900099949/15625000000))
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
    cap_seed hs (2,4,6) true (189964934829/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 4 6 true
              [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3])] ((189964934829/500000000000))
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
    cap_seed hs (2,3,4) true (116877027993/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((116877027993/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,7,8) false (304227/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 7 8 false
              [(-1,[8, 11]), (1,[0, 8]), (1,[9, 10]), (-1,[0, 10])] ((304227/500000))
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
    cap_seed hs (0,3,4) true (101961601337/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((101961601337/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (65056167967/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-65056167967/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (35036995811/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-35036995811/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,8) 7
def clause : Clause := [[(1,[458]), (-1,[457]), (-1,[578]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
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
def rel : Relation := Relation.plucker ⟨4,0,3,5,8⟩
def clause : Clause := [[(-1,[34, 458]), (-1,[45, 348]), (1,[48, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,0,5,7,8⟩
def clause : Clause := [[(1,[45, 478]), (-1,[47, 458]), (-1,[48, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(1,[14, 478]), (-1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨4,2,3,5,8⟩
def clause : Clause := [[(-1,[234, 458]), (-1,[245, 348]), (1,[248, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨4,2,5,1,8⟩
def clause : Clause := [[(1,[245, 148]), (-1,[124, 458]), (-1,[248, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨4,2,5,7,8⟩
def clause : Clause := [[(1,[245, 478]), (-1,[247, 458]), (-1,[248, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨4,2,5,8,9⟩
def clause : Clause := [[(1,[245, 489]), (-1,[248, 459]), (-1,[249, 458])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨4,3,5,6,8⟩
def clause : Clause := [[(1,[345, 468]), (-1,[346, 458]), (-1,[348, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨4,3,5,7,8⟩
def clause : Clause := [[(1,[345, 478]), (-1,[347, 458]), (-1,[348, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨4,1,6,7,8⟩
def clause : Clause := [[(1,[146, 478]), (-1,[147, 468]), (-1,[148, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨4,6,7,8,9⟩
def clause : Clause := [[(-1,[467, 489]), (-1,[468, 479]), (1,[469, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨5,0,3,4,8⟩
def clause : Clause := [[(-1,[35, 458]), (-1,[45, 358]), (1,[58, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(-1,[35, 578]), (-1,[57, 358]), (1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨5,0,4,7,8⟩
def clause : Clause := [[(-1,[45, 578]), (1,[57, 458]), (-1,[58, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨7,3,4,5,8⟩
def clause : Clause := [[(-1,[347, 578]), (1,[357, 478]), (-1,[378, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 2 6 4 5 8 9
def clause : Clause := [[(-1,[458, 269]), (1,[589, 246]), (-1,[489, 256]), (-1,[459, 268])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 4 5 6 8
def clause : Clause := [[(-1,[456, 138]), (1,[568, 134]), (-1,[468, 135]), (-1,[458, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 4 5 7 8
def clause : Clause := [[(-1,[457, 138]), (-1,[578, 134]), (-1,[478, 135]), (1,[458, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 7 0 2 1 6
def clause : Clause := [[(-1,[12, 467]), (-1,[126, 47]), (1,[16, 247]), (-1,[26, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 7 3 1 6 8
def clause : Clause := [[(-1,[136, 478]), (1,[168, 347]), (-1,[368, 147]), (-1,[138, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 5 7 2 3 4 8
def clause : Clause := [[(-1,[234, 578]), (-1,[348, 257]), (1,[248, 357]), (-1,[238, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 8 4 6 7 9
def clause : Clause := [[(-1,[467, 589]), (1,[679, 458]), (-1,[479, 568]), (-1,[469, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 6 8 2 4 1 9
def clause : Clause := [[(1,[124, 689]), (-1,[149, 268]), (-1,[129, 468]), (-1,[249, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 7 8 3 4 5 1
def clause : Clause := [[(1,[345, 178]), (-1,[145, 378]), (-1,[135, 478]), (-1,[134, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (1,[78]), (-1,[48]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,1,6,8)
def clause : Clause := [[(-1,[126]), (-1,[268]), (1,[128]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,6,8,9)
def clause : Clause := [[(-1,[268]), (1,[289]), (-1,[269]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.supportPent (4,5,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C63

namespace C64
def rel : Relation := Relation.supportPent (4,3,2,6,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C64

namespace C65
def rel : Relation := Relation.supportPent (6,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C66

namespace C67
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C67

namespace C68
def terms : SignedPoly := earSupportTerms (3,2,0,7,4) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C68

namespace C69
def terms : SignedPoly := earSupportTerms (4,8,3,2,1) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := earSupportTerms (9,2,3,8,4) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.plucker ⟨3,5,1,7,8⟩
def clause : Clause := [[(-1,[135, 378]), (-1,[357, 138]), (1,[358, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.plucker ⟨5,3,4,7,8⟩
def clause : Clause := [[(-1,[345, 578]), (1,[357, 458]), (-1,[358, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨5,3,1,7,8⟩
def clause : Clause := [[(-1,[135, 578]), (1,[357, 158]), (-1,[358, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨7,0,3,4,1⟩
def clause : Clause := [[(-1,[37, 147]), (-1,[47, 137]), (1,[17, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(-1,[37, 578]), (-1,[57, 378]), (1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨7,0,4,5,8⟩
def clause : Clause := [[(-1,[47, 578]), (1,[57, 478]), (-1,[78, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(-1,[237, 457]), (-1,[247, 357]), (1,[257, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨7,2,3,5,8⟩
def clause : Clause := [[(-1,[237, 578]), (-1,[257, 378]), (1,[278, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨7,2,4,5,8⟩
def clause : Clause := [[(-1,[247, 578]), (1,[257, 478]), (-1,[278, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨7,3,4,5,6⟩
def clause : Clause := [[(1,[347, 567]), (-1,[357, 467]), (-1,[367, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨7,3,5,1,8⟩
def clause : Clause := [[(1,[357, 178]), (-1,[137, 578]), (-1,[378, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(1,[357, 678]), (-1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,3,5,8,9⟩
def clause : Clause := [[(1,[357, 789]), (-1,[378, 579]), (-1,[379, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,4,5,6,8⟩
def clause : Clause := [[(-1,[457, 678]), (-1,[467, 578]), (1,[478, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨8,0,3,4,7⟩
def clause : Clause := [[(-1,[38, 478]), (1,[48, 378]), (-1,[78, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨8,2,3,4,7⟩
def clause : Clause := [[(-1,[238, 478]), (1,[248, 378]), (-1,[278, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨8,2,3,1,7⟩
def clause : Clause := [[(-1,[238, 178]), (-1,[128, 378]), (1,[278, 138])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨8,2,3,7,9⟩
def clause : Clause := [[(-1,[238, 789]), (1,[278, 389]), (-1,[289, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 7 4 5 1 9
def clause : Clause := [[(1,[145, 79]), (-1,[159, 47]), (-1,[149, 57]), (-1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 6 0 1 7 9
def clause : Clause := [[(-1,[17, 269]), (-1,[179, 26]), (1,[79, 126]), (-1,[19, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 2 6 4 5 7 8
def clause : Clause := [[(-1,[457, 268]), (-1,[578, 246]), (-1,[478, 256]), (1,[458, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 4 1 3 5 7 8
def clause : Clause := [[(1,[357, 148]), (-1,[578, 134]), (-1,[378, 145]), (-1,[358, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 7 0 3 5 8
def clause : Clause := [[(-1,[35, 478]), (-1,[358, 47]), (1,[58, 347]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 4 7 2 3 1 8
def clause : Clause := [[(-1,[123, 478]), (-1,[138, 247]), (1,[128, 347]), (-1,[238, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 4 7 2 3 8 9
def clause : Clause := [[(-1,[238, 479]), (-1,[389, 247]), (1,[289, 347]), (-1,[239, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 4 7 2 5 6 9
def clause : Clause := [[(-1,[256, 479]), (1,[569, 247]), (-1,[269, 457]), (-1,[259, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 4 7 3 6 8 9
def clause : Clause := [[(-1,[368, 479]), (1,[689, 347]), (-1,[389, 467]), (-1,[369, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 5 6 2 4 1 8
def clause : Clause := [[(1,[124, 568]), (-1,[148, 256]), (-1,[128, 456]), (-1,[248, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 5 7 0 3 4 8
def clause : Clause := [[(-1,[34, 578]), (-1,[348, 57]), (1,[48, 357]), (-1,[38, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 5 7 2 4 8 9
def clause : Clause := [[(-1,[248, 579]), (1,[489, 257]), (-1,[289, 457]), (-1,[249, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 5 8 0 4 1 7
def clause : Clause := [[(-1,[14, 578]), (-1,[147, 58]), (1,[17, 458]), (-1,[47, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 5 8 4 1 6 7
def clause : Clause := [[(-1,[146, 578]), (1,[167, 458]), (-1,[467, 158]), (-1,[147, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 1 6 2 5 7 9
def clause : Clause := [[(-1,[257, 169]), (-1,[579, 126]), (1,[279, 156]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 6 7 4 5 1 9
def clause : Clause := [[(1,[145, 679]), (-1,[159, 467]), (-1,[149, 567]), (-1,[459, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 6 9 4 5 7 8
def clause : Clause := [[(-1,[457, 689]), (-1,[578, 469]), (-1,[478, 569]), (1,[458, 679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,3,7,8)
def clause : Clause := [[(1,[37]), (-1,[78]), (-1,[38]), (1,[378])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C131

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause]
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
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel false (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,3,2,6,5) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C66.terms (by
      have h := p.upper_area.1
      norm_num [C66.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C67.terms (by
      have h := p.upper_area.2
      norm_num [C67.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 3 2 0 7 4 false (38/125) (66/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (3,2,0) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,0) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,0,7) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,0,7) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,7,4) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,7,4) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 4 8 3 2 1 false (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,8,3) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (4,8,3) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (8,3,2) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,3,2) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,2,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,2,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 9 2 3 8 4 true (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (9,2,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,2,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (2,3,8) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (3,8,4) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (3,8,4) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C71.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C71.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C72.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C72.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel false (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel false (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel false (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel false (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel true (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [24, 68, 35], ⟨17, false, (259113/500000)⟩⟩, ⟨.polynomial 1, [9, 48, 39], ⟨357, false, (1263/5000)⟩⟩, ⟨.polynomial 2, [5, 40, 31], ⟨478, false, (76371/500000)⟩⟩, ⟨.polynomial 3, [63, 54, 61, 59, 13], ⟨246, true, (6157/50000)⟩⟩, ⟨.polynomial 4, [78, 50, 75, 54, 31], ⟨358, true, (57569/500000)⟩⟩, ⟨.polynomial 5, [79, 48, 77, 50, 31], ⟨356, true, (178137/1000000)⟩⟩, ⟨.polynomial 6, [70, 52, 68, 55, 11], ⟨234, true, (120487/1000000)⟩⟩, ⟨.polynomial 6, [71, 53, 69, 56, 25], ⟨138, true, (41579/250000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (41579/250000)⟩, ⟨234, true, (120487/1000000)⟩, ⟨356, true, (178137/1000000)⟩, ⟨358, true, (57569/500000)⟩, ⟨246, true, (6157/50000)⟩, ⟨478, false, (76371/500000)⟩, ⟨357, false, (1263/5000)⟩, ⟨17, false, (259113/500000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [88, 43, 76, 67, 32], ⟨247, true, (130613/1000000)⟩⟩, ⟨.polynomial 8, [84, 46, 79, 55, 17], ⟨48, true, (165017/500000)⟩⟩, ⟨.polynomial 9, [85, 45, 78, 59, 34], ⟨347, true, (649/5000)⟩⟩, ⟨.polynomial 10, [79, 48, 1, 49, 8], ⟨45, true, (185411/500000)⟩⟩, ⟨.polynomial 11, [80, 46, 2, 47, 9], ⟨14, true, (185411/500000)⟩⟩, ⟨.polynomial 12, [6, 50, 73, 59, 21], ⟨248, true, (67901/500000)⟩⟩, ⟨.polynomial 13, [73, 51, 0, 54, 29], ⟨148, true, (23919/62500)⟩⟩, ⟨.polynomial 14, [30, 12, 1, 53, 52], ⟨247, false, (256993/1000000)⟩⟩]
def state1 : List Endpoint := [⟨247, false, (256993/1000000)⟩, ⟨148, true, (23919/62500)⟩, ⟨248, true, (67901/500000)⟩, ⟨14, true, (185411/500000)⟩, ⟨45, true, (185411/500000)⟩, ⟨347, true, (649/5000)⟩, ⟨48, true, (165017/500000)⟩, ⟨247, true, (130613/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [2, 52, 74, 53, 31], ⟨489, true, (46697/125000)⟩⟩, ⟨.polynomial 16, [65, 54, 63, 56, 25], ⟨468, true, (85951/500000)⟩⟩, ⟨.polynomial 17, [7, 55, 64, 56, 26], ⟨478, true, (102287/1000000)⟩⟩, ⟨.polynomial 17, [27, 16, 65, 57, 56], ⟨347, false, (209117/1000000)⟩⟩, ⟨.polynomial 18, [55, 2, 5, 52, 17], ⟨146, true, (168841/500000)⟩⟩, ⟨.polynomial 19, [53, 4, 3, 52, 18], ⟨469, true, (2657/8000)⟩⟩, ⟨.polynomial 20, [96, 60, 10, 66, 30], ⟨57, true, (103857/500000)⟩⟩, ⟨.polynomial 21, [97, 60, 11, 18, 31], ⟨58, true, (121151/250000)⟩⟩]
def state2 : List Endpoint := [⟨58, true, (121151/250000)⟩, ⟨57, true, (103857/500000)⟩, ⟨469, true, (2657/8000)⟩, ⟨146, true, (168841/500000)⟩, ⟨347, false, (209117/1000000)⟩, ⟨478, true, (102287/1000000)⟩, ⟨468, true, (85951/500000)⟩, ⟨489, true, (46697/125000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [98, 53, 1, 19, 45], ⟨357, true, (48469/500000)⟩⟩, ⟨.polynomial 23, [13, 54, 1, 63, 28], ⟨57, true, (234853/1000000)⟩⟩, ⟨.polynomial 24, [71, 64, 1, 66, 34], ⟨157, true, (18453/125000)⟩⟩, ⟨.polynomial 25, [106, 60, 94, 86, 51], ⟨129, true, (103931/1000000)⟩⟩, ⟨.polynomial 26, [101, 58, 95, 73, 50], ⟨139, true, (127899/1000000)⟩⟩, ⟨.polynomial 27, [18, 58, 70, 67, 26], ⟨357, true, (16957/125000)⟩⟩, ⟨.polynomial 28, [88, 60, 2, 66, 40], ⟨149, true, (12623/125000)⟩⟩, ⟨.polynomial 29, [80, 96, 10, 102, 74, 21, 51], ⟨346, true, (181257/1000000)⟩⟩]
def state3 : List Endpoint := [⟨346, true, (181257/1000000)⟩, ⟨149, true, (12623/125000)⟩, ⟨357, true, (16957/125000)⟩, ⟨139, true, (127899/1000000)⟩, ⟨129, true, (103931/1000000)⟩, ⟨157, true, (18453/125000)⟩, ⟨57, true, (234853/1000000)⟩, ⟨357, true, (48469/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [69, 83, 15, 88, 68, 84, 45], ⟨589, true, (182503/1000000)⟩⟩, ⟨.polynomial 31, [20, 3, 68, 107, 101, 78, 41], ⟨17, true, (181323/500000)⟩⟩, ⟨.polynomial 32, [13, 4, 66, 79, 69, 28, 42], ⟨167, true, (261081/1000000)⟩⟩, ⟨.polynomial 33, [91, 6, 86, 80, 90, 78, 51], ⟨569, true, (95507/500000)⟩⟩, ⟨.polynomial 34, [75, 28, 18, 81, 73, 79, 43], ⟨568, true, (194131/1000000)⟩⟩, ⟨.polynomial 35, [75, 29, 66, 86, 18, 82, 40], ⟨137, true, (367879/1000000)⟩⟩, ⟨.polynomial 36, [7, 101, 10, 6, 96, 81, 52], ⟨369, true, (106473/1000000)⟩⟩, ⟨.polynomial 37, [118, 71, 93, 107, 117, 74, 23], ⟨16, true, (100963/1000000)⟩⟩]
def state4 : List Endpoint := [⟨16, true, (100963/1000000)⟩, ⟨369, true, (106473/1000000)⟩, ⟨137, true, (367879/1000000)⟩, ⟨568, true, (194131/1000000)⟩, ⟨569, true, (95507/500000)⟩, ⟨167, true, (261081/1000000)⟩, ⟨17, true, (181323/500000)⟩, ⟨589, true, (182503/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨16, true, (100963/1000000)⟩, ⟨369, true, (106473/1000000)⟩, ⟨137, true, (367879/1000000)⟩, ⟨568, true, (194131/1000000)⟩, ⟨569, true, (95507/500000)⟩, ⟨167, true, (261081/1000000)⟩, ⟨17, true, (181323/500000)⟩, ⟨589, true, (182503/1000000)⟩, ⟨149, true, (12623/125000)⟩, ⟨357, true, (16957/125000)⟩, ⟨139, true, (127899/1000000)⟩, ⟨129, true, (103931/1000000)⟩, ⟨157, true, (18453/125000)⟩, ⟨57, true, (234853/1000000)⟩, ⟨469, true, (2657/8000)⟩, ⟨347, false, (209117/1000000)⟩, ⟨478, true, (102287/1000000)⟩, ⟨468, true, (85951/500000)⟩, ⟨347, true, (649/5000)⟩, ⟨247, true, (130613/1000000)⟩, ⟨138, true, (41579/250000)⟩, ⟨234, true, (120487/1000000)⟩, ⟨246, true, (6157/50000)⟩, ⟨478, false, (76371/500000)⟩, ⟨357, false, (1263/5000)⟩, ⟨17, false, (259113/500000)⟩, ⟨489, false, (313420023263/500000000000)⟩, ⟨469, false, (307287352083/500000000000)⟩, ⟨148, false, (349357284819/500000000000)⟩, ⟨458, false, (169370546527/500000000000)⟩, ⟨456, false, (432935935791/1000000000000)⟩, ⟨349, false, (199146324707/250000000000)⟩, ⟨134, false, (434539724387/500000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨128, false, (11900099949/15625000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨125, false, (102832067061/125000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨78, false, (304227/500000)⟩, ⟨18, false, (352113/500000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨37, false, (67421119727/100000000000)⟩, ⟨13, false, (152623731963/250000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (65056167967/500000000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (278533396811/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨268, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (66847060261/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨28, true, (71071582719/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 18, 20, 21, 22, 29, 31, 32, 33, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 57, 58, 59, 60, 63, 64, 65, 66, 68, 69, 70, 71, 72, 75, 76, 78, 80, 81, 82, 83, 85, 86, 89, 91, 92, 93, 94, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 114, 115, 116, 117, 118, 119, 121] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [59, 16, 58, 53, 20, 52, 15], ⟨168, true, (80407/500000)⟩⟩, ⟨.polynomial 39, [22, 13, 71, 10, 75, 56, 33], ⟨257, true, (158649/1000000)⟩⟩, ⟨.polynomial 40, [23, 51, 63, 0, 74, 57, 26], ⟨248, true, (137009/1000000)⟩⟩, ⟨.polynomial 41, [24, 51, 72, 12, 74, 58, 34], ⟨257, true, (6593/40000)⟩⟩, ⟨.polynomial 42, [56, 11, 55, 7, 18, 53, 33], ⟨679, true, (97293/500000)⟩⟩, ⟨.polynomial 43, [13, 69, 16, 22, 74, 4, 43], ⟨689, true, (159371/1000000)⟩⟩, ⟨.polynomial 44, [62, 63, 66, 22, 68, 55, 39], ⟨178, true, (55289/200000)⟩⟩, ⟨.polynomial 45, [93, 86, 29], ⟨24, true, (15457/50000)⟩⟩]
def state5 : List Endpoint := [⟨24, true, (15457/50000)⟩, ⟨178, true, (55289/200000)⟩, ⟨689, true, (159371/1000000)⟩, ⟨679, true, (97293/500000)⟩, ⟨257, true, (6593/40000)⟩, ⟨248, true, (137009/1000000)⟩, ⟨257, true, (158649/1000000)⟩, ⟨168, true, (80407/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [54, 86, 23], ⟨34, false, (790329/1000000)⟩⟩, ⟨.polynomial 47, [87, 22, 64], ⟨45, true, (420853/1000000)⟩⟩, ⟨.polynomial 48, [88, 16, 63], ⟨14, true, (274323/500000)⟩⟩, ⟨.polynomial 49, [90, 86, 28], ⟨48, true, (178951/500000)⟩⟩, ⟨.polynomial 50, [90, 54, 35], ⟨48, false, (167049/250000)⟩⟩, ⟨.polynomial 51, [13, 88, 12], ⟨18, true, (354777/1000000)⟩⟩, ⟨.polynomial 52, [87, 77, 15], ⟨239, true, (292473/1000000)⟩⟩, ⟨.polynomial 53, [34, 11, 70], ⟨245, true, (194219/500000)⟩⟩]
def state6 : List Endpoint := [⟨245, true, (194219/500000)⟩, ⟨239, true, (292473/1000000)⟩, ⟨18, true, (354777/1000000)⟩, ⟨48, false, (167049/250000)⟩, ⟨48, true, (178951/500000)⟩, ⟨14, true, (274323/500000)⟩, ⟨45, true, (420853/1000000)⟩, ⟨34, false, (790329/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 54, [83, 79, 20], ⟨259, true, (188507/500000)⟩⟩, ⟨.polynomial 55, [83, 82, 22], ⟨127, true, (447081/1000000)⟩⟩, ⟨.polynomial 56, [84, 82, 17], ⟨128, true, (173407/500000)⟩⟩, ⟨.polynomial 57, [83, 82, 13], ⟨289, true, (345371/1000000)⟩⟩, ⟨.polynomial 58, [38, 29, 75], ⟨345, true, (44807/125000)⟩⟩, ⟨.polynomial 59, [39, 23, 74], ⟨134, true, (590679/1000000)⟩⟩, ⟨.polynomial 60, [75, 74, 27], ⟨146, true, (447081/1000000)⟩⟩, ⟨.polynomial 61, [76, 39, 16], ⟨148, true, (117933/250000)⟩⟩]
def state7 : List Endpoint := [⟨148, true, (117933/250000)⟩, ⟨146, true, (447081/1000000)⟩, ⟨134, true, (590679/1000000)⟩, ⟨345, true, (44807/125000)⟩, ⟨289, true, (345371/1000000)⟩, ⟨128, true, (173407/500000)⟩, ⟨127, true, (447081/1000000)⟩, ⟨259, true, (188507/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 62, [76, 75, 19], ⟨469, true, (190293/500000)⟩⟩, ⟨.polynomial 63, [15, 70], ⟨145, true, (6557/50000)⟩⟩, ⟨.polynomial 64, [5, 56], ⟨346, true, (51689/250000)⟩⟩, ⟨.polynomial 65, [4, 57], ⟨156, true, (2063/8000)⟩⟩, ⟨.polynomial 66, [2], ⟨134, false, (43443/50000)⟩⟩, ⟨.polynomial 67, [8], ⟨135, false, (80193/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [21, 3, 109, 111, 107, 40, 38], ⟨169, true, (49023/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [78, 90, 31, 112, 19, 92, 7], ⟨468, true, (23881/125000)⟩⟩]
def state8 : List Endpoint := [⟨468, true, (23881/125000)⟩, ⟨169, true, (49023/500000)⟩, ⟨135, false, (80193/125000)⟩, ⟨134, false, (43443/50000)⟩, ⟨156, true, (2063/8000)⟩, ⟨346, true, (51689/250000)⟩, ⟨145, true, (6557/50000)⟩, ⟨469, true, (190293/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [79, 91, 32, 113, 45, 41, 44], ⟨567, true, (15259/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [78, 86, 39, 111, 77, 110], ⟨79, false, (280871/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,3, false⟩, [79, 87, 40, 112, 122, 55, 108], ⟨237, true, (131717/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [80, 88, 41, 113, 27, 105], ⟨247, true, (66237/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [81, 89, 42, 114, 123, 74], ⟨127, false, (314451/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [82, 90, 43, 115, 121, 74, 48], ⟨279, false, (58587/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [83, 91, 44, 116, 121, 16], ⟨347, true, (134239/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,5, false⟩, [84, 92, 45, 117, 121, 72, 99], ⟨357, false, (168329/1000000)⟩⟩]
def state9 : List Endpoint := [⟨357, false, (168329/1000000)⟩, ⟨347, true, (134239/1000000)⟩, ⟨279, false, (58587/100000)⟩, ⟨127, false, (314451/500000)⟩, ⟨247, true, (66237/500000)⟩, ⟨237, true, (131717/1000000)⟩, ⟨79, false, (280871/500000)⟩, ⟨567, true, (15259/100000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨357, false, (168329/1000000)⟩, ⟨347, true, (134239/1000000)⟩, ⟨279, false, (58587/100000)⟩, ⟨127, false, (314451/500000)⟩, ⟨247, true, (66237/500000)⟩, ⟨237, true, (131717/1000000)⟩, ⟨79, false, (280871/500000)⟩, ⟨567, true, (15259/100000)⟩, ⟨468, true, (23881/125000)⟩, ⟨169, true, (49023/500000)⟩, ⟨135, false, (80193/125000)⟩, ⟨134, false, (43443/50000)⟩, ⟨156, true, (2063/8000)⟩, ⟨145, true, (6557/50000)⟩, ⟨469, true, (190293/500000)⟩, ⟨148, true, (117933/250000)⟩, ⟨146, true, (447081/1000000)⟩, ⟨134, true, (590679/1000000)⟩, ⟨289, true, (345371/1000000)⟩, ⟨128, true, (173407/500000)⟩, ⟨127, true, (447081/1000000)⟩, ⟨259, true, (188507/500000)⟩, ⟨245, true, (194219/500000)⟩, ⟨239, true, (292473/1000000)⟩, ⟨18, true, (354777/1000000)⟩, ⟨48, false, (167049/250000)⟩, ⟨48, true, (178951/500000)⟩, ⟨14, true, (274323/500000)⟩, ⟨45, true, (420853/1000000)⟩, ⟨689, true, (159371/1000000)⟩, ⟨248, true, (137009/1000000)⟩, ⟨168, true, (80407/500000)⟩, ⟨369, true, (106473/1000000)⟩, ⟨137, true, (367879/1000000)⟩, ⟨167, true, (261081/1000000)⟩, ⟨17, true, (181323/500000)⟩, ⟨149, true, (12623/125000)⟩, ⟨357, true, (16957/125000)⟩, ⟨139, true, (127899/1000000)⟩, ⟨138, true, (41579/250000)⟩, ⟨234, true, (120487/1000000)⟩, ⟨246, true, (6157/50000)⟩, ⟨478, false, (76371/500000)⟩, ⟨17, false, (259113/500000)⟩, ⟨489, false, (313420023263/500000000000)⟩, ⟨469, false, (307287352083/500000000000)⟩, ⟨148, false, (349357284819/500000000000)⟩, ⟨458, false, (169370546527/500000000000)⟩, ⟨456, false, (432935935791/1000000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨128, false, (11900099949/15625000000)⟩, ⟨259, false, (734843/1000000)⟩, ⟨125, false, (102832067061/125000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨235, false, (269643/500000)⟩, ⟨234, false, (116877027993/250000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (227057259277/500000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (66847060261/500000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨28, true, (71071582719/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 34, 37, 39, 41, 42, 45, 46, 48, 49, 50, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 89, 90, 91, 92, 93, 94, 95, 99, 100, 101, 103, 105, 106, 107, 108, 109, 110, 112, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [60, 65, 35, 83, 85, 70, 39], ⟨378, true, (13507/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [61, 66, 36, 84, 27, 16], ⟨478, true, (109561/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [27, 10, 82, 86, 29, 26], ⟨16, true, (125739/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,1, true⟩, [28, 11, 83, 87, 63, 49], ⟨146, false, (121089/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [62, 35, 84, 1, 97, 83, 82], ⟨236, true, (117563/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [59, 21, 78, 46, 26, 71, 67], ⟨569, true, (23873/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [60, 71, 26, 10, 27, 72, 68], ⟨579, true, (61657/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [60, 21, 78, 48, 99, 34, 89], ⟨16, true, (143331/1000000)⟩⟩]
def state10 : List Endpoint := [⟨16, true, (143331/1000000)⟩, ⟨579, true, (61657/500000)⟩, ⟨569, true, (23873/100000)⟩, ⟨236, true, (117563/1000000)⟩, ⟨146, false, (121089/200000)⟩, ⟨16, true, (125739/1000000)⟩, ⟨478, true, (109561/1000000)⟩, ⟨378, true, (13507/125000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,7, false⟩, [60, 20, 81, 82, 13, 45, 41], ⟨367, true, (7943/50000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [60, 3, 80, 83, 31, 85], ⟨246, true, (13699/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [13, 44, 82, 83, 88, 49, 9], ⟨368, true, (26517/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [60, 78, 48, 12, 98, 39], ⟨57, true, (259253/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,3, true⟩, [61, 79, 49, 13, 69, 68], ⟨237, false, (402737/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [62, 80, 50, 14, 8, 3, 87], ⟨267, true, (55907/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [63, 81, 51, 15, 83, 27], ⟨157, true, (159427/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [64, 82, 52, 16, 53, 51, 77], ⟨179, true, (102869/1000000)⟩⟩]
def state11 : List Endpoint := [⟨179, true, (102869/1000000)⟩, ⟨157, true, (159427/1000000)⟩, ⟨267, true, (55907/500000)⟩, ⟨237, false, (402737/1000000)⟩, ⟨57, true, (259253/1000000)⟩, ⟨368, true, (26517/250000)⟩, ⟨246, true, (13699/100000)⟩, ⟨367, true, (7943/50000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 2,5, false⟩, [64, 23, 80, 83, 71, 90], ⟨257, false, (147467/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 0,3, false⟩, [64, 78, 15, 84, 105, 104, 102], ⟨37, true, (9189/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,4, true⟩, [65, 79, 16, 85, 73, 48], ⟨247, false, (211337/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,1, true⟩, [66, 80, 17, 86, 96, 94, 38], ⟨127, true, (476837/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,9, true⟩, [67, 81, 18, 87, 96, 41, 38], ⟨279, true, (11283/25000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,4, true⟩, [68, 82, 19, 88, 70, 91], ⟨347, false, (43059/250000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 3,1, true⟩, [69, 83, 20, 89, 39, 91, 61], ⟨137, true, (205173/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [70, 84, 21, 90, 39, 35, 54], ⟨167, true, (677/2500)⟩⟩]
def state12 : List Endpoint := [⟨167, true, (677/2500)⟩, ⟨137, true, (205173/500000)⟩, ⟨347, false, (43059/250000)⟩, ⟨279, true, (11283/25000)⟩, ⟨127, true, (476837/1000000)⟩, ⟨247, false, (211337/1000000)⟩, ⟨37, true, (9189/25000)⟩, ⟨257, false, (147467/500000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨167, true, (677/2500)⟩, ⟨137, true, (205173/500000)⟩, ⟨347, false, (43059/250000)⟩, ⟨279, true, (11283/25000)⟩, ⟨127, true, (476837/1000000)⟩, ⟨247, false, (211337/1000000)⟩, ⟨37, true, (9189/25000)⟩, ⟨257, false, (147467/500000)⟩, ⟨179, true, (102869/1000000)⟩, ⟨157, true, (159427/1000000)⟩, ⟨267, true, (55907/500000)⟩, ⟨237, false, (402737/1000000)⟩, ⟨57, true, (259253/1000000)⟩, ⟨368, true, (26517/250000)⟩, ⟨367, true, (7943/50000)⟩, ⟨16, true, (143331/1000000)⟩, ⟨579, true, (61657/500000)⟩, ⟨569, true, (23873/100000)⟩, ⟨236, true, (117563/1000000)⟩, ⟨146, false, (121089/200000)⟩, ⟨478, true, (109561/1000000)⟩, ⟨378, true, (13507/125000)⟩, ⟨357, false, (168329/1000000)⟩, ⟨347, true, (134239/1000000)⟩, ⟨279, false, (58587/100000)⟩, ⟨79, false, (280871/500000)⟩, ⟨567, true, (15259/100000)⟩, ⟨169, true, (49023/500000)⟩, ⟨135, false, (80193/125000)⟩, ⟨134, false, (43443/50000)⟩, ⟨145, true, (6557/50000)⟩, ⟨469, true, (190293/500000)⟩, ⟨148, true, (117933/250000)⟩, ⟨128, true, (173407/500000)⟩, ⟨239, true, (292473/1000000)⟩, ⟨689, true, (159371/1000000)⟩, ⟨369, true, (106473/1000000)⟩, ⟨357, true, (16957/125000)⟩, ⟨234, true, (120487/1000000)⟩, ⟨478, false, (76371/500000)⟩, ⟨17, false, (259113/500000)⟩, ⟨489, false, (313420023263/500000000000)⟩, ⟨469, false, (307287352083/500000000000)⟩, ⟨458, false, (169370546527/500000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨128, false, (11900099949/15625000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨28, true, (71071582719/500000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 30, 31, 33, 34, 35, 37, 38, 39, 43, 47, 53, 56, 61, 64, 66, 67, 68, 69, 71, 73, 74, 77, 78, 79, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 100, 102, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,8), 7, 6,9, true⟩, [43, 52, 20, 58, 31, 17, 35], ⟨679, true, (61443/250000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 3,1, false⟩, [20, 1, 56, 57, 30, 60], ⟨137, false, (587651/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,3, false⟩, [44, 1, 56, 57, 40, 20, 36], ⟨237, true, (363/2500)⟩⟩, ⟨.polynomial 68, [14, 5], ⟨234, false, (7262/15625)⟩⟩, ⟨.polynomial 69, [36, 51], ⟨248, true, (153229/1000000)⟩⟩, ⟨.polynomial 70, [70, 46], ⟨289, true, (356899/1000000)⟩⟩, ⟨.polynomial 71, [16, 61], ⟨124, true, (44479/62500)⟩⟩, ⟨.polynomial 72, [17, 62], ⟨249, true, (44479/62500)⟩⟩]
def state13 : List Endpoint := [⟨249, true, (44479/62500)⟩, ⟨124, true, (44479/62500)⟩, ⟨289, true, (356899/1000000)⟩, ⟨248, true, (153229/1000000)⟩, ⟨234, false, (7262/15625)⟩, ⟨237, true, (363/2500)⟩, ⟨137, false, (587651/1000000)⟩, ⟨679, true, (61443/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [85, 76, 18], ⟨27, true, (148907/500000)⟩⟩, ⟨.polynomial 74, [81, 24, 68], ⟨13, true, (329331/1000000)⟩⟩, ⟨.polynomial 75, [80, 22, 68], ⟨45, true, (445253/1000000)⟩⟩, ⟨.polynomial 76, [29, 74, 70], ⟨123, true, (303563/1000000)⟩⟩, ⟨.polynomial 77, [30, 74, 48], ⟨239, true, (79259/250000)⟩⟩, ⟨.polynomial 78, [77, 75, 30], ⟨259, true, (42473/100000)⟩⟩, ⟨.polynomial 79, [38, 24, 76], ⟨679, false, (5954/15625)⟩⟩, ⟨.polynomial 1, [38, 52, 73], ⟨345, true, (72579/200000)⟩⟩]
def state14 : List Endpoint := [⟨345, true, (72579/200000)⟩, ⟨679, false, (5954/15625)⟩, ⟨259, true, (42473/100000)⟩, ⟨239, true, (79259/250000)⟩, ⟨123, true, (303563/1000000)⟩, ⟨45, true, (445253/1000000)⟩, ⟨13, true, (329331/1000000)⟩, ⟨27, true, (148907/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 80, [39, 17, 72], ⟨134, true, (127517/200000)⟩⟩, ⟨.polynomial 81, [75, 72, 43], ⟨456, true, (33859/100000)⟩⟩, ⟨.polynomial 82, [74, 73, 18], ⟨146, true, (571/1250)⟩⟩, ⟨.polynomial 83, [74, 73, 18], ⟨469, true, (107943/250000)⟩⟩, ⟨.polynomial 84, [8, 15, 86, 13, 65], ⟨234, true, (5919/40000)⟩⟩, ⟨.polynomial 6, [9, 82, 87, 4, 17], ⟨138, true, (188323/1000000)⟩⟩, ⟨.polynomial 85, [82, 43, 59, 0, 20], ⟨358, true, (146553/1000000)⟩⟩, ⟨.polynomial 9, [97, 79, 93, 6, 25], ⟨14, true, (143549/250000)⟩⟩]
def state15 : List Endpoint := [⟨14, true, (143549/250000)⟩, ⟨358, true, (146553/1000000)⟩, ⟨138, true, (188323/1000000)⟩, ⟨234, true, (5919/40000)⟩, ⟨469, true, (107943/250000)⟩, ⟨146, true, (571/1250)⟩, ⟨456, true, (33859/100000)⟩, ⟨134, true, (127517/200000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 9, [98, 80, 94, 7, 75], ⟨347, true, (70217/500000)⟩⟩, ⟨.polynomial 20, [98, 83, 14, 62, 69], ⟨57, true, (667/2500)⟩⟩, ⟨.polynomial 22, [99, 78, 0, 3, 48], ⟨58, true, (284317/500000)⟩⟩, ⟨.polynomial 23, [16, 79, 0, 85, 70], ⟨57, true, (139179/500000)⟩⟩, ⟨.polynomial 86, [12, 80, 5, 86, 71], ⟨357, true, (69933/500000)⟩⟩, ⟨.polynomial 87, [89, 81, 6, 38, 51], ⟨158, true, (448523/1000000)⟩⟩, ⟨.polynomial 88, [20, 38, 99, 31, 70], ⟨139, true, (34753/250000)⟩⟩, ⟨.polynomial 89, [14, 84, 0, 61, 59], ⟨149, true, (120841/1000000)⟩⟩]
def state16 : List Endpoint := [⟨149, true, (120841/1000000)⟩, ⟨139, true, (34753/250000)⟩, ⟨158, true, (448523/1000000)⟩, ⟨357, true, (69933/500000)⟩, ⟨57, true, (139179/500000)⟩, ⟨58, true, (284317/500000)⟩, ⟨57, true, (667/2500)⟩, ⟨347, true, (70217/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨149, true, (120841/1000000)⟩, ⟨158, true, (448523/1000000)⟩, ⟨357, true, (69933/500000)⟩, ⟨57, true, (139179/500000)⟩, ⟨347, true, (70217/500000)⟩, ⟨14, true, (143549/250000)⟩, ⟨358, true, (146553/1000000)⟩, ⟨234, true, (5919/40000)⟩, ⟨469, true, (107943/250000)⟩, ⟨146, true, (571/1250)⟩, ⟨456, true, (33859/100000)⟩, ⟨134, true, (127517/200000)⟩, ⟨345, true, (72579/200000)⟩, ⟨679, false, (5954/15625)⟩, ⟨259, true, (42473/100000)⟩, ⟨239, true, (79259/250000)⟩, ⟨123, true, (303563/1000000)⟩, ⟨27, true, (148907/500000)⟩, ⟨249, true, (44479/62500)⟩, ⟨289, true, (356899/1000000)⟩, ⟨237, true, (363/2500)⟩, ⟨137, true, (205173/500000)⟩, ⟨347, false, (43059/250000)⟩, ⟨279, true, (11283/25000)⟩, ⟨127, true, (476837/1000000)⟩, ⟨247, false, (211337/1000000)⟩, ⟨37, true, (9189/25000)⟩, ⟨257, false, (147467/500000)⟩, ⟨179, true, (102869/1000000)⟩, ⟨157, true, (159427/1000000)⟩, ⟨267, true, (55907/500000)⟩, ⟨368, true, (26517/250000)⟩, ⟨367, true, (7943/50000)⟩, ⟨579, true, (61657/500000)⟩, ⟨236, true, (117563/1000000)⟩, ⟨378, true, (13507/125000)⟩, ⟨357, false, (168329/1000000)⟩, ⟨279, false, (58587/100000)⟩, ⟨79, false, (280871/500000)⟩, ⟨169, true, (49023/500000)⟩, ⟨135, false, (80193/125000)⟩, ⟨128, true, (173407/500000)⟩, ⟨478, false, (76371/500000)⟩, ⟨17, false, (259113/500000)⟩, ⟨489, false, (313420023263/500000000000)⟩, ⟨458, false, (169370546527/500000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨18, false, (352113/500000)⟩, ⟨49, false, (780049098997/1000000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨28, true, (71071582719/500000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 26, 29, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 45, 46, 48, 50, 53, 54, 56, 57, 59, 60, 65, 71, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 101, 102, 103, 105, 106, 107, 108, 109] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 90, [17, 57, 68, 24, 43], ⟨247, true, (139017/1000000)⟩⟩, ⟨.polynomial 91, [27, 58, 69, 22, 23], ⟨17, true, (84007/200000)⟩⟩, ⟨.polynomial 91, [45, 24, 70, 23, 59], ⟨37, false, (549409/1000000)⟩⟩, ⟨.polynomial 92, [29, 56, 6, 38, 39], ⟨78, true, (1193/3125)⟩⟩, ⟨.polynomial 93, [72, 57, 0, 63, 46], ⟨57, true, (289067/1000000)⟩⟩, ⟨.polynomial 94, [25, 64, 4, 7, 27], ⟨257, true, (191291/1000000)⟩⟩, ⟨.polynomial 95, [26, 59, 0, 41, 42], ⟨278, true, (203017/1000000)⟩⟩, ⟨.polynomial 96, [27, 40, 30, 9, 34], ⟨379, true, (274737/1000000)⟩⟩]
def state17 : List Endpoint := [⟨379, true, (274737/1000000)⟩, ⟨278, true, (203017/1000000)⟩, ⟨257, true, (191291/1000000)⟩, ⟨57, true, (289067/1000000)⟩, ⟨78, true, (1193/3125)⟩, ⟨37, false, (549409/1000000)⟩, ⟨17, true, (84007/200000)⟩, ⟨247, true, (139017/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 97, [7, 61, 1, 67, 50], ⟨257, true, (104127/500000)⟩⟩, ⟨.polynomial 97, [36, 51, 8, 62, 68], ⟨278, false, (345379/1000000)⟩⟩, ⟨.polynomial 98, [12, 66, 42, 69, 32], ⟨567, true, (161299/1000000)⟩⟩, ⟨.polynomial 27, [15, 64, 46, 70, 47], ⟨478, true, (17161/125000)⟩⟩, ⟨.polynomial 27, [48, 54, 47, 71, 65], ⟨347, false, (84203/500000)⟩⟩, ⟨.polynomial 27, [49, 55, 17, 66, 72], ⟨378, false, (34007/250000)⟩⟩, ⟨.polynomial 99, [35, 67, 49, 43, 50], ⟨178, true, (329053/1000000)⟩⟩, ⟨.polynomial 100, [47, 68, 50, 4, 51], ⟨678, true, (191311/1000000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (191311/1000000)⟩, ⟨178, true, (329053/1000000)⟩, ⟨378, false, (34007/250000)⟩, ⟨347, false, (84203/500000)⟩, ⟨478, true, (17161/125000)⟩, ⟨567, true, (161299/1000000)⟩, ⟨278, false, (345379/1000000)⟩, ⟨257, true, (104127/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 101, [51, 49, 8, 69, 52], ⟨789, true, (57737/250000)⟩⟩, ⟨.polynomial 102, [76, 1, 73, 70, 59], ⟨567, true, (43277/250000)⟩⟩, ⟨.polynomial 103, [91, 53, 14, 83, 8], ⟨38, true, (147267/1000000)⟩⟩, ⟨.polynomial 104, [0, 7, 15, 81, 5], ⟨48, true, (409633/1000000)⟩⟩, ⟨.polynomial 105, [85, 8, 13, 82, 6], ⟨248, true, (11633/50000)⟩⟩, ⟨.polynomial 106, [86, 6, 62, 56, 11], ⟨138, true, (49277/250000)⟩⟩, ⟨.polynomial 107, [87, 5, 41, 57, 12], ⟨389, true, (173847/1000000)⟩⟩, ⟨.polynomial 108, [95, 23, 90, 41, 74], ⟨129, true, (27063/250000)⟩⟩]
def state19 : List Endpoint := [⟨129, true, (27063/250000)⟩, ⟨389, true, (173847/1000000)⟩, ⟨138, true, (49277/250000)⟩, ⟨248, true, (11633/50000)⟩, ⟨48, true, (409633/1000000)⟩, ⟨38, true, (147267/1000000)⟩, ⟨567, true, (43277/250000)⟩, ⟨789, true, (57737/250000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 109, [78, 92, 24, 19, 82, 22, 62], ⟨145, true, (147119/1000000)⟩⟩, ⟨.polynomial 29, [36, 91, 34, 6, 85, 5, 75], ⟨346, true, (233821/1000000)⟩⟩, ⟨.polynomial 110, [24, 89, 54, 100, 93, 56, 64], ⟨126, true, (105081/1000000)⟩⟩, ⟨.polynomial 111, [39, 0, 2, 61, 38, 91, 67], ⟨246, true, (7153/40000)⟩⟩, ⟨.polynomial 112, [29, 62, 6, 92, 34, 1, 68], ⟨268, true, (134769/1000000)⟩⟩, ⟨.polynomial 113, [88, 0, 82, 1, 17, 93, 74], ⟨267, true, (123787/1000000)⟩⟩, ⟨.polynomial 114, [5, 93, 39, 44, 40, 6, 77], ⟨156, true, (145117/500000)⟩⟩, ⟨.polynomial 36, [31, 65, 7, 5, 49, 91, 79], ⟨369, true, (60657/500000)⟩⟩]
def state20 : List Endpoint := [⟨369, true, (60657/500000)⟩, ⟨156, true, (145117/500000)⟩, ⟨267, true, (123787/1000000)⟩, ⟨268, true, (134769/1000000)⟩, ⟨246, true, (7153/40000)⟩, ⟨126, true, (105081/1000000)⟩, ⟨346, true, (233821/1000000)⟩, ⟨145, true, (147119/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨369, true, (60657/500000)⟩, ⟨156, true, (145117/500000)⟩, ⟨267, true, (123787/1000000)⟩, ⟨268, true, (134769/1000000)⟩, ⟨246, true, (7153/40000)⟩, ⟨126, true, (105081/1000000)⟩, ⟨145, true, (147119/1000000)⟩, ⟨129, true, (27063/250000)⟩, ⟨389, true, (173847/1000000)⟩, ⟨138, true, (49277/250000)⟩, ⟨248, true, (11633/50000)⟩, ⟨38, true, (147267/1000000)⟩, ⟨567, true, (43277/250000)⟩, ⟨378, false, (34007/250000)⟩, ⟨347, false, (84203/500000)⟩, ⟨478, true, (17161/125000)⟩, ⟨257, true, (104127/500000)⟩, ⟨57, true, (289067/1000000)⟩, ⟨37, false, (549409/1000000)⟩, ⟨247, true, (139017/1000000)⟩, ⟨149, true, (120841/1000000)⟩, ⟨158, true, (448523/1000000)⟩, ⟨14, true, (143549/250000)⟩, ⟨358, true, (146553/1000000)⟩, ⟨234, true, (5919/40000)⟩, ⟨469, true, (107943/250000)⟩, ⟨146, true, (571/1250)⟩, ⟨456, true, (33859/100000)⟩, ⟨134, true, (127517/200000)⟩, ⟨679, false, (5954/15625)⟩, ⟨259, true, (42473/100000)⟩, ⟨239, true, (79259/250000)⟩, ⟨123, true, (303563/1000000)⟩, ⟨249, true, (44479/62500)⟩, ⟨247, false, (211337/1000000)⟩, ⟨368, true, (26517/250000)⟩, ⟨579, true, (61657/500000)⟩, ⟨378, true, (13507/125000)⟩, ⟨357, false, (168329/1000000)⟩, ⟨279, false, (58587/100000)⟩, ⟨169, true, (49023/500000)⟩, ⟨478, false, (76371/500000)⟩, ⟨17, false, (259113/500000)⟩, ⟨489, false, (313420023263/500000000000)⟩, ⟨458, false, (169370546527/500000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (152197005109/250000000000)⟩, ⟨34, true, (425827790941/1000000000000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20, 23, 27, 29, 31, 32, 33, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 50, 57, 63, 65, 67, 68, 69, 71, 74, 75, 76, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 100, 101, 102, 103, 104, 106] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 115, [50, 28, 37, 6, 23, 54, 38], ⟨148, true, (131917/250000)⟩⟩, ⟨.polynomial 116, [66, 16, 24, 64, 12, 57, 15], ⟨58, true, (329277/500000)⟩⟩, ⟨.polynomial 117, [34, 17, 11, 21, 64, 56, 16], ⟨128, true, (230769/500000)⟩⟩, ⟨.polynomial 118, [65, 55, 11, 22, 34, 18, 17], ⟨289, true, (11333/25000)⟩⟩, ⟨.polynomial 119, [65, 56, 64, 60, 34, 57, 38], ⟨569, true, (53751/200000)⟩⟩, ⟨.polynomial 38, [62, 20, 40, 59, 14, 58, 19], ⟨168, true, (6081/25000)⟩⟩, ⟨.polynomial 120, [41, 58, 14, 59, 6, 21, 20], ⟨689, true, (253477/1000000)⟩⟩, ⟨.polynomial 121, [6, 68, 4, 34, 17, 8, 54], ⟨568, true, (313171/1000000)⟩⟩]
def state21 : List Endpoint := [⟨568, true, (313171/1000000)⟩, ⟨689, true, (253477/1000000)⟩, ⟨168, true, (6081/25000)⟩, ⟨569, true, (53751/200000)⟩, ⟨289, true, (11333/25000)⟩, ⟨128, true, (230769/500000)⟩, ⟨58, true, (329277/500000)⟩, ⟨148, true, (131917/250000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 122, [74, 58, 67, 25, 19, 64, 46], ⟨48, true, (95267/200000)⟩⟩, ⟨.polynomial 40, [33, 59, 68, 25, 71, 65, 47], ⟨248, true, (124097/500000)⟩⟩, ⟨.polynomial 123, [0, 46, 6, 66, 43, 60, 53], ⟨257, true, (110833/500000)⟩⟩, ⟨.polynomial 124, [53, 55, 33, 61, 74, 32, 9], ⟨147, false, (61067/500000)⟩⟩, ⟨.polynomial 124, [34, 62, 66, 10, 75, 33, 56], ⟨17, true, (230793/500000)⟩⟩, ⟨.polynomial 125, [39, 63, 66, 34, 67, 5, 57], ⟨167, true, (83633/250000)⟩⟩, ⟨.polynomial 126, [3, 54, 50, 19, 44, 0, 53], ⟨156, true, (150867/500000)⟩⟩, ⟨.polynomial 127, [66, 68, 35, 27, 70, 1, 44], ⟨145, true, (159239/1000000)⟩⟩]
def state22 : List Endpoint := [⟨145, true, (159239/1000000)⟩, ⟨156, true, (150867/500000)⟩, ⟨167, true, (83633/250000)⟩, ⟨17, true, (230793/500000)⟩, ⟨147, false, (61067/500000)⟩, ⟨257, true, (110833/500000)⟩, ⟨248, true, (124097/500000)⟩, ⟨48, true, (95267/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨145, true, (159239/1000000)⟩, ⟨156, true, (150867/500000)⟩, ⟨167, true, (83633/250000)⟩, ⟨17, true, (230793/500000)⟩, ⟨147, false, (61067/500000)⟩, ⟨248, true, (124097/500000)⟩, ⟨48, true, (95267/200000)⟩, ⟨689, true, (253477/1000000)⟩, ⟨168, true, (6081/25000)⟩, ⟨569, true, (53751/200000)⟩, ⟨267, true, (123787/1000000)⟩, ⟨268, true, (134769/1000000)⟩, ⟨246, true, (7153/40000)⟩, ⟨126, true, (105081/1000000)⟩, ⟨129, true, (27063/250000)⟩, ⟨38, true, (147267/1000000)⟩, ⟨378, false, (34007/250000)⟩, ⟨478, true, (17161/125000)⟩, ⟨37, false, (549409/1000000)⟩, ⟨149, true, (120841/1000000)⟩, ⟨469, true, (107943/250000)⟩, ⟨134, true, (127517/200000)⟩, ⟨378, true, (13507/125000)⟩, ⟨478, false, (76371/500000)⟩, ⟨458, false, (169370546527/500000000000)⟩, ⟨345, false, (109649962933/250000000000)⟩, ⟨249, false, (420956377207/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨14, false, (352113/500000)⟩, ⟨578, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨135, true, (35036995811/62500000000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨29, true, (75543638103/500000000000)⟩, ⟨26, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 18, 19, 20, 21, 23, 27, 29, 31, 34, 36, 41, 44, 53, 57, 60, 61, 62, 63, 64, 65, 66, 69, 70, 72, 74, 76, 77, 79, 80, 83, 84] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 128, [33, 7, 30, 20, 17, 9, 24], ⟨679, true, (59411/200000)⟩⟩, ⟨.polynomial 44, [1, 23, 35, 18, 22, 31, 26], ⟨178, true, (43737/125000)⟩⟩, ⟨.polynomial 45, [42, 40, 14], ⟨24, true, (14593/40000)⟩⟩, ⟨.polynomial 129, [21, 18, 19], ⟨78, false, (53817/100000)⟩⟩, ⟨.polynomial 50, [41, 0, 27], ⟨48, false, (74739/125000)⟩⟩, ⟨.polynomial 130, [41, 18, 6], ⟨125, true, (99963/200000)⟩⟩, ⟨.polynomial 55, [19, 16, 8], ⟨127, true, (2817/5000)⟩⟩, ⟨.polynomial 56, [20, 18, 15], ⟨128, true, (48309/100000)⟩⟩]
def state23 : List Endpoint := [⟨128, true, (48309/100000)⟩, ⟨127, true, (2817/5000)⟩, ⟨125, true, (99963/200000)⟩, ⟨48, false, (74739/125000)⟩, ⟨78, false, (53817/100000)⟩, ⟨24, true, (14593/40000)⟩, ⟨178, true, (43737/125000)⟩, ⟨679, true, (59411/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 57, [19, 43, 15], ⟨289, true, (240623/500000)⟩⟩, ⟨.polynomial 60, [41, 40, 11], ⟨146, true, (130133/250000)⟩⟩, ⟨.polynomial 61, [42, 27, 8], ⟨148, true, (72523/125000)⟩⟩, ⟨.polynomial 131, [8, 6], ⟨28, true, (37899/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,8, false⟩, [41, 44, 15, 49, 0, 17, 4], ⟨278, true, (4042/15625)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [42, 45, 16, 50, 52, 39, 27], ⟨279, false, (585299/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [43, 46, 17, 51, 20, 3], ⟨478, true, (139523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [42, 5, 28, 27, 9, 15], ⟨156, true, (158899/500000)⟩⟩]
def state24 : List Endpoint := [⟨156, true, (158899/500000)⟩, ⟨478, true, (139523/1000000)⟩, ⟨279, false, (585299/1000000)⟩, ⟨278, true, (4042/15625)⟩, ⟨28, true, (37899/250000)⟩, ⟨148, true, (72523/125000)⟩, ⟨146, true, (130133/250000)⟩, ⟨289, true, (240623/500000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨156, true, (158899/500000)⟩, ⟨478, true, (139523/1000000)⟩, ⟨279, false, (585299/1000000)⟩, ⟨278, true, (4042/15625)⟩, ⟨146, true, (130133/250000)⟩, ⟨289, true, (240623/500000)⟩, ⟨127, true, (2817/5000)⟩, ⟨679, true, (59411/200000)⟩, ⟨147, false, (61067/500000)⟩, ⟨248, true, (124097/500000)⟩, ⟨168, true, (6081/25000)⟩, ⟨267, true, (123787/1000000)⟩, ⟨246, true, (7153/40000)⟩, ⟨149, true, (120841/1000000)⟩, ⟨458, false, (169370546527/500000000000)⟩, ⟨124, false, (6807142061/7812500000)⟩, ⟨245, false, (110422268459/200000000000)⟩, ⟨578, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩]
theorem retainChecked25 : references state24 [0, 1, 2, 3, 6, 7, 9, 15, 20, 21, 24, 26, 28, 35, 40, 43, 44, 46, 47, 48, 49, 51, 52] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,8, false⟩, [2, 7, 21, 11, 3, 5], ⟨268, true, (35721/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [3, 8, 22, 12, 16, 9, 14], ⟨146, false, (542441/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,4, true⟩, [16, 19, 3, 22, 18, 11], ⟨247, false, (180811/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 2,6, true⟩, [17, 20, 4, 23, 15, 25, 2], ⟨267, true, (65129/500000)⟩⟩, ⟨.barycentric ⟨(4,5,8), 7, 1,6, false⟩, [18, 21, 5, 24, 8, 4, 14], ⟨167, true, (175039/500000)⟩⟩]
def state25 : List Endpoint := [⟨167, true, (175039/500000)⟩, ⟨267, true, (65129/500000)⟩, ⟨247, false, (180811/1000000)⟩, ⟨146, false, (542441/1000000)⟩, ⟨268, true, (35721/250000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def zeroSources : List Endpoint := [⟨146, false, (542441/1000000)⟩, ⟨167, true, (175039/500000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨247, false, (180811/1000000)⟩, ⟨127, true, (2817/5000)⟩, ⟨267, true, (65129/500000)⟩]
def zeroTest : BaryTest := ⟨(4,1,6),7,2,7,false⟩
theorem zeroChecked : zeroTest.upperAt facts (scalarBox zeroSources) = some (-61740349/542441000000) := by decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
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
  have hkept17 := retain_endpoints hstate16 retainChecked17
  have hstate17 := replayWithCorners_sound hs hx hr hkept17 checked17
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hstate19 := replayWithCorners_sound hs hx hr hstate18 checked19
  have hstate20 := replayWithCorners_sound hs hx hr hstate19 checked20
  have hkept21 := retain_endpoints hstate20 retainChecked21
  have hstate21 := replayWithCorners_sound hs hx hr hkept21 checked21
  have hstate22 := replayWithCorners_sound hs hx hr hstate21 checked22
  have hkept23 := retain_endpoints hstate22 retainChecked23
  have hstate23 := replayWithCorners_sound hs hx hr hkept23 checked23
  have hstate24 := replayWithCorners_sound hs hx hr hstate23 checked24
  have hkept25 := retain_endpoints hstate24 retainChecked25
  have hstate25 := replayWithCorners_sound hs hx hr hkept25 checked25
  have hzero : ∀ e ∈ zeroSources, e.Holds (areaVars W) := by
    simp only [zeroSources,List.forall_mem_cons]
    exact ⟨hstate25 (⟨146, false, (542441/1000000)⟩) (by decide +kernel), hstate25 (⟨167, true, (175039/500000)⟩) (by decide +kernel), hstate25 (⟨467, true, (93/1000)⟩) (by decide +kernel), hstate25 (⟨147, true, (93/1000)⟩) (by decide +kernel), hstate25 (⟨247, false, (180811/1000000)⟩) (by decide +kernel), hstate25 (⟨127, true, (2817/5000)⟩) (by decide +kernel), hstate25 (⟨267, true, (65129/500000)⟩) (by decide +kernel), List.forall_mem_nil _⟩
  have hh := zeroTest.upperAt_sound hs (scalarBox_sound hx hzero) zeroChecked
  norm_num [zeroTest,BaryTest.target,sgArea,Bracket.eval,sarea_self₂₃] at hh


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowx a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7)))
    (hFQR : OrientHolds false (Bracket.eval W (5,7,8))) : False := by
  have hbox := BoundsRppmmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hFQR

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowx.Rppmmpmm
