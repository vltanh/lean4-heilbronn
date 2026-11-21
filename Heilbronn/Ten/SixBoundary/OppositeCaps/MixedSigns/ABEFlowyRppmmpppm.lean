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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyBoundsRppmmp

/-! The scalar contradiction of the AB/EF route Rppmmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rppmmpppm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (1,7,8) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-125317804689/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-32190328921/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-4905250337/1960937500000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-10828755957/250000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-12460278603/50000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-10185689793/200000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((3396345622103/62750000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-15398323521/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-59854271843/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((89057292541/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-13731872647/125000000000))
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
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-49903625067/250000000000))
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
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-129597255933/1000000000000))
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
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-2127295633/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (6,8,9) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (1,7,8) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨3, .hull 4, .central true, .hull 3, false, false⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (629863659321/1000000000000)⟩, ⟨158, false, (31894733823/40000000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨138, false, (163244246229/250000000000)⟩, ⟨259, false, (352433/500000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨245, false, (320516308343/500000000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨48, false, (184061/250000)⟩, ⟨14, false, (54081/100000)⟩, ⟨45, false, (289997713429/500000000000)⟩, ⟨39, false, (366893866627/500000000000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨35, false, (873693/1000000)⟩, ⟨34, false, (25652003727/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨589, true, (279/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (95031719363/500000000000)⟩, ⟨469, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨389, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (50811585657/250000000000)⟩, ⟨134, true, (259924743893/500000000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (21736217369/50000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨235, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (279/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (106169363531/250000000000)⟩, ⟨29, true, (144841241629/1000000000000)⟩, ⟨28, true, (9837697147/62500000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (294564474933/1000000000000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (629863659321/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((629863659321/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (31894733823/40000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((31894733823/40000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (161293820079/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((161293820079/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (163244246229/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((163244246229/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (352433/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((352433/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (831173/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((831173/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (868109/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((868109/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (320516308343/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((320516308343/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (305950259197/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((305950259197/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (352433/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((352433/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (305950259197/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((305950259197/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (54081/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((54081/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (421725158881/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((421725158881/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (47250191133/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((47250191133/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (184061/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((184061/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (54081/100000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((54081/100000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (289997713429/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((289997713429/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (366893866627/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((366893866627/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (47250191133/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((47250191133/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (873693/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((873693/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25652003727/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25652003727/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,6) true (95031719363/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-95031719363/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,6,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,8,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (278335164867/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-278335164867/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (50811585657/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-50811585657/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (259924743893/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-259924743893/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (142004933527/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-142004933527/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (21736217369/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-21736217369/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (106169363531/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-106169363531/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (144841241629/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-144841241629/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (9837697147/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-9837697147/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (294564474933/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-294564474933/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (355601664761/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-355601664761/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨2,4,5,6,9⟩
def clause : Clause := [[(-1,[245, 269]), (1,[246, 259]), (-1,[249, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 0 5 3 7 8 9
def clause : Clause := [[(-1,[378, 59]), (-1,[789, 35]), (-1,[389, 57]), (1,[379, 58])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [[(-1,[123, 68]), (-1,[136, 28]), (-1,[126, 38]), (1,[236, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 2 4 3 1 7 9
def clause : Clause := [[(1,[137, 249]), (-1,[179, 234]), (-1,[379, 124]), (-1,[139, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 5 4 6 7 9
def clause : Clause := [[(-1,[467, 259]), (1,[679, 245]), (-1,[479, 256]), (-1,[469, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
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
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.supportPent (4,5,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C44

namespace C45
def rel : Relation := Relation.supportPent (8,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C45

namespace C46
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,4,1) 7
def clause : Clause := [[(1,[14]), (-1,[47]), (-1,[147]), (-1,[17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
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
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(1,[14, 478]), (-1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.six 5 7 2 4 1 9
def clause : Clause := [[(-1,[124, 579]), (-1,[149, 257]), (-1,[129, 457]), (1,[249, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel false (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel false (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel false (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel false (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (8,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [76, 65, 75, 67, 17], ⟨15, true, (123317/1000000)⟩⟩, ⟨.polynomial 1, [74, 64, 72, 69, 15], ⟨56, true, (61453/500000)⟩⟩, ⟨.polynomial 2, [60, 51, 58, 56, 6], ⟨246, true, (128377/1000000)⟩⟩, ⟨.polynomial 3, [60, 52, 0, 54, 8], ⟨126, true, (1556/15625)⟩⟩, ⟨.polynomial 4, [89, 45, 80, 63, 13], ⟨38, true, (25959/250000)⟩⟩, ⟨.polynomial 5, [65, 50, 64, 52, 8], ⟨234, true, (4551/40000)⟩⟩, ⟨.polynomial 5, [66, 51, 65, 53, 16], ⟨138, true, (121413/1000000)⟩⟩, ⟨.polynomial 6, [91, 39, 77, 64, 22], ⟨247, true, (180493/1000000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (180493/1000000)⟩, ⟨138, true, (121413/1000000)⟩, ⟨234, true, (4551/40000)⟩, ⟨38, true, (25959/250000)⟩, ⟨126, true, (1556/15625)⟩, ⟨246, true, (128377/1000000)⟩, ⟨56, true, (61453/500000)⟩, ⟨15, true, (123317/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [0, 39, 64, 40, 14], ⟨479, true, (93683/1000000)⟩⟩, ⟨.polynomial 8, [92, 51, 85, 62, 18], ⟨57, true, (130431/1000000)⟩⟩, ⟨.polynomial 9, [9, 33, 78, 37, 11], ⟨59, true, (31023/250000)⟩⟩, ⟨.polynomial 10, [66, 53, 64, 55, 20], ⟨157, true, (32701/250000)⟩⟩, ⟨.polynomial 11, [87, 39, 77, 56, 25], ⟨139, true, (514/3125)⟩⟩, ⟨.polynomial 12, [8, 48, 81, 58, 27], ⟨358, true, (5039/50000)⟩⟩, ⟨.polynomial 13, [70, 41, 65, 48, 18], ⟨149, true, (55151/500000)⟩⟩, ⟨.polynomial 14, [76, 85, 57, 99, 68, 92, 31], ⟨237, true, (169851/1000000)⟩⟩]
def state1 : List Endpoint := [⟨237, true, (169851/1000000)⟩, ⟨149, true, (55151/500000)⟩, ⟨358, true, (5039/50000)⟩, ⟨139, true, (514/3125)⟩, ⟨157, true, (32701/250000)⟩, ⟨59, true, (31023/250000)⟩, ⟨57, true, (130431/1000000)⟩, ⟨479, true, (93683/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [59, 86, 42, 93, 58, 87, 32], ⟨367, true, (1996/15625)⟩⟩, ⟨.polynomial 16, [56, 6, 38, 93, 55, 7, 29], ⟨379, true, (20917/200000)⟩⟩, ⟨.polynomial 17, [78, 81, 58, 97, 14, 13, 29], ⟨236, true, (18833/200000)⟩⟩, ⟨.polynomial 18, [41, 13, 1, 76, 6, 11, 24], ⟨137, true, (33943/250000)⟩⟩, ⟨.polynomial 19, [92, 73, 52, 103, 90, 75, 27], ⟨17, true, (3657/25000)⟩⟩, ⟨.polynomial 20, [54, 74, 51, 76, 53, 75, 28], ⟨167, true, (58519/500000)⟩⟩, ⟨.polynomial 21, [52, 74, 13, 76, 51, 75, 29], ⟨679, true, (18909/200000)⟩⟩, ⟨.polynomial 22, [94, 16, 86, 70, 92, 63, 41], ⟨468, true, (18113/100000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (18113/100000)⟩, ⟨679, true, (18909/200000)⟩, ⟨167, true, (58519/500000)⟩, ⟨17, true, (3657/25000)⟩, ⟨137, true, (33943/250000)⟩, ⟨236, true, (18833/200000)⟩, ⟨379, true, (20917/200000)⟩, ⟨367, true, (1996/15625)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [88, 17, 86, 64, 87, 4, 42], ⟨678, true, (52767/500000)⟩⟩, ⟨.polynomial 24, [79, 12, 74, 69, 77, 65, 33], ⟨569, true, (19001/125000)⟩⟩, ⟨.polynomial 25, [11, 7, 77, 72, 82, 66, 32], ⟨369, true, (119559/1000000)⟩⟩, ⟨.polynomial 26, [107, 12, 75, 99, 105, 59, 33], ⟨79, true, (140633/1000000)⟩⟩, ⟨.polynomial 27, [14, 94, 96, 68, 23, 56, 47], ⟨168, true, (26797/250000)⟩⟩, ⟨.polynomial 28, [105, 50, 15, 1, 24, 53, 41], ⟨379, true, (52387/500000)⟩⟩, ⟨.polynomial 29, [111, 28, 84], ⟨25, true, (154453/500000)⟩⟩, ⟨.polynomial 30, [50, 21, 73], ⟨37, false, (325131/500000)⟩⟩]
def state3 : List Endpoint := [⟨37, false, (325131/500000)⟩, ⟨25, true, (154453/500000)⟩, ⟨379, true, (52387/500000)⟩, ⟨168, true, (26797/250000)⟩, ⟨79, true, (140633/1000000)⟩, ⟨369, true, (119559/1000000)⟩, ⟨569, true, (19001/125000)⟩, ⟨678, true, (52767/500000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨37, false, (325131/500000)⟩, ⟨25, true, (154453/500000)⟩, ⟨379, true, (52387/500000)⟩, ⟨168, true, (26797/250000)⟩, ⟨369, true, (119559/1000000)⟩, ⟨569, true, (19001/125000)⟩, ⟨678, true, (52767/500000)⟩, ⟨468, true, (18113/100000)⟩, ⟨679, true, (18909/200000)⟩, ⟨167, true, (58519/500000)⟩, ⟨17, true, (3657/25000)⟩, ⟨236, true, (18833/200000)⟩, ⟨367, true, (1996/15625)⟩, ⟨237, true, (169851/1000000)⟩, ⟨149, true, (55151/500000)⟩, ⟨358, true, (5039/50000)⟩, ⟨139, true, (514/3125)⟩, ⟨157, true, (32701/250000)⟩, ⟨57, true, (130431/1000000)⟩, ⟨479, true, (93683/1000000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨138, true, (121413/1000000)⟩, ⟨38, true, (25959/250000)⟩, ⟨126, true, (1556/15625)⟩, ⟨246, true, (128377/1000000)⟩, ⟨56, true, (61453/500000)⟩, ⟨589, false, (629863659321/1000000000000)⟩, ⟨158, false, (31894733823/40000000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨48, false, (184061/250000)⟩, ⟨14, false, (54081/100000)⟩, ⟨45, false, (289997713429/500000000000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨35, false, (873693/1000000)⟩, ⟨34, false, (25652003727/31250000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259924743893/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (106169363531/250000000000)⟩, ⟨29, true, (144841241629/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 27, 28, 29, 30, 32, 33, 34, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 57, 58, 59, 62, 64, 66, 67, 68, 69, 71, 72, 74, 76, 77, 79, 81, 82, 83, 85, 86, 88, 89, 91, 95, 96, 97, 98, 100, 102, 103, 106, 108, 109, 110, 113, 114, 116, 117] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [74, 68, 12], ⟨37, true, (19609/62500)⟩⟩, ⟨.polynomial 32, [73, 19, 52], ⟨45, true, (316431/1000000)⟩⟩, ⟨.polynomial 33, [74, 12, 50], ⟨14, true, (8307/25000)⟩⟩, ⟨.polynomial 34, [76, 70, 10], ⟨48, true, (36713/100000)⟩⟩, ⟨.polynomial 35, [72, 71, 10], ⟨78, true, (145767/500000)⟩⟩, ⟨.polynomial 36, [18, 67, 60], ⟨235, true, (355851/1000000)⟩⟩, ⟨.polynomial 37, [17, 29, 60], ⟨123, true, (286749/1000000)⟩⟩, ⟨.polynomial 38, [70, 66, 12], ⟨259, true, (42251/125000)⟩⟩]
def state4 : List Endpoint := [⟨259, true, (42251/125000)⟩, ⟨123, true, (286749/1000000)⟩, ⟨235, true, (355851/1000000)⟩, ⟨78, true, (145767/500000)⟩, ⟨48, true, (36713/100000)⟩, ⟨14, true, (8307/25000)⟩, ⟨45, true, (316431/1000000)⟩, ⟨37, true, (19609/62500)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [31, 68, 17], ⟨127, true, (154811/500000)⟩⟩, ⟨.polynomial 40, [69, 68, 17], ⟨279, true, (56109/200000)⟩⟩, ⟨.polynomial 41, [65, 22, 55], ⟨356, true, (19609/62500)⟩⟩, ⟨.polynomial 42, [59, 58, 20], ⟨146, true, (151519/500000)⟩⟩, ⟨.polynomial 43, [59, 31, 20], ⟨469, true, (70307/250000)⟩⟩, ⟨.polynomial 44, [11, 51], ⟨145, true, (149149/1000000)⟩⟩, ⟨.polynomial 45, [9, 48], ⟨178, true, (68707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 4, 40, 89, 11, 72, 65], ⟨468, true, (2393/12500)⟩⟩]
def state5 : List Endpoint := [⟨468, true, (2393/12500)⟩, ⟨178, true, (68707/500000)⟩, ⟨145, true, (149149/1000000)⟩, ⟨469, true, (70307/250000)⟩, ⟨146, true, (151519/500000)⟩, ⟨356, true, (19609/62500)⟩, ⟨279, true, (56109/200000)⟩, ⟨127, true, (154811/500000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [57, 71, 34, 15, 12, 73, 66], ⟨478, true, (122179/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [58, 72, 35, 16, 86, 33, 63], ⟨179, true, (103671/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [58, 72, 88, 92, 13, 71, 3], ⟨678, true, (70409/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [19, 31, 87, 93, 88, 35, 1], ⟨169, true, (104749/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,3, true⟩, [58, 68, 30, 92, 62, 60], ⟨37, false, (619799/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [59, 69, 31, 93, 58, 55], ⟨78, false, (576029/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [60, 70, 32, 94, 101, 52], ⟨127, false, (553549/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [61, 71, 33, 95, 100, 52, 84], ⟨279, false, (247991/500000)⟩⟩]
def state6 : List Endpoint := [⟨279, false, (247991/500000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨78, false, (576029/1000000)⟩, ⟨37, false, (619799/1000000)⟩, ⟨169, true, (104749/1000000)⟩, ⟨678, true, (70409/500000)⟩, ⟨179, true, (103671/1000000)⟩, ⟨478, true, (122179/1000000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [62, 72, 34, 96, 46, 81, 45], ⟨378, true, (99749/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [60, 69, 20, 43, 106, 19, 91], ⟨237, true, (183853/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 29, 93, 96, 107, 19, 92], ⟨236, true, (126317/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [5, 8, 94, 95, 45, 98], ⟨56, true, (8319/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [60, 83, 90, 2, 29, 103], ⟨57, true, (132323/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [61, 84, 91, 3, 90, 45, 75], ⟨179, true, (3403/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 84, 53, 3, 20, 32, 0], ⟨679, true, (132339/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [61, 19, 54, 55, 23, 80, 77], ⟨569, true, (89263/500000)⟩⟩]
def state7 : List Endpoint := [⟨569, true, (89263/500000)⟩, ⟨679, true, (132339/1000000)⟩, ⟨179, true, (3403/31250)⟩, ⟨57, true, (132323/1000000)⟩, ⟨56, true, (8319/62500)⟩, ⟨236, true, (126317/1000000)⟩, ⟨237, true, (183853/1000000)⟩, ⟨378, true, (99749/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [62, 80, 23, 52, 96, 46], ⟨479, true, (97281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 81, 24, 53, 25, 82, 79], ⟨579, true, (119247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 21, 93, 58, 113, 31, 103], ⟨16, true, (119773/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 2, 25, 55, 114, 32, 104], ⟨17, true, (173763/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [13, 45, 96, 59, 102, 57, 11], ⟨368, true, (98987/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [13, 6, 96, 97, 57, 101], ⟨246, true, (163973/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [66, 81, 5, 21, 26, 41, 18], ⟨167, true, (133699/1000000)⟩⟩, ⟨.barycentric ⟨(5,9,8), 7, 3,6, true⟩, [65, 82, 5, 83, 28, 2, 43], ⟨367, true, (133733/1000000)⟩⟩]
def state8 : List Endpoint := [⟨367, true, (133733/1000000)⟩, ⟨167, true, (133699/1000000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨368, true, (98987/1000000)⟩, ⟨17, true, (173763/1000000)⟩, ⟨16, true, (119773/1000000)⟩, ⟨579, true, (119247/1000000)⟩, ⟨479, true, (97281/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨367, true, (133733/1000000)⟩, ⟨167, true, (133699/1000000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨17, true, (173763/1000000)⟩, ⟨16, true, (119773/1000000)⟩, ⟨579, true, (119247/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨569, true, (89263/500000)⟩, ⟨679, true, (132339/1000000)⟩, ⟨179, true, (3403/31250)⟩, ⟨57, true, (132323/1000000)⟩, ⟨56, true, (8319/62500)⟩, ⟨236, true, (126317/1000000)⟩, ⟨237, true, (183853/1000000)⟩, ⟨378, true, (99749/1000000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨78, false, (576029/1000000)⟩, ⟨37, false, (619799/1000000)⟩, ⟨678, true, (70409/500000)⟩, ⟨478, true, (122179/1000000)⟩, ⟨468, true, (2393/12500)⟩, ⟨178, true, (68707/500000)⟩, ⟨145, true, (149149/1000000)⟩, ⟨149, true, (55151/500000)⟩, ⟨358, true, (5039/50000)⟩, ⟨157, true, (32701/250000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨126, true, (1556/15625)⟩, ⟨158, false, (31894733823/40000000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨48, false, (184061/250000)⟩, ⟨14, false, (54081/100000)⟩, ⟨45, false, (289997713429/500000000000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨35, false, (873693/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259924743893/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (106169363531/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 24, 25, 26, 54, 55, 57, 60, 63, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [75, 11, 62], ⟨25, true, (4986/15625)⟩⟩, ⟨.polynomial 47, [73, 5, 54], ⟨13, true, (305773/1000000)⟩⟩, ⟨.polynomial 48, [72, 5, 50], ⟨14, true, (359763/1000000)⟩⟩, ⟨.polynomial 49, [74, 69, 23], ⟨48, true, (2359/6250)⟩⟩, ⟨.polynomial 50, [71, 70, 22], ⟨78, true, (163409/500000)⟩⟩, ⟨.polynomial 51, [18, 66, 59], ⟨235, true, (369853/1000000)⟩⟩, ⟨.polynomial 52, [18, 33, 59], ⟨123, true, (318901/1000000)⟩⟩, ⟨.polynomial 53, [69, 65, 14], ⟨259, true, (182263/500000)⟩⟩]
def state9 : List Endpoint := [⟨259, true, (182263/500000)⟩, ⟨123, true, (318901/1000000)⟩, ⟨235, true, (369853/1000000)⟩, ⟨78, true, (163409/500000)⟩, ⟨48, true, (2359/6250)⟩, ⟨14, true, (359763/1000000)⟩, ⟨13, true, (305773/1000000)⟩, ⟨25, true, (4986/15625)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [67, 66, 16], ⟨279, true, (318339/1000000)⟩⟩, ⟨.polynomial 55, [63, 9, 54], ⟨356, true, (319733/1000000)⟩⟩, ⟨.polynomial 56, [58, 57, 11], ⟨146, true, (319699/1000000)⟩⟩, ⟨.polynomial 57, [59, 30, 32], ⟨148, true, (352593/1000000)⟩⟩, ⟨.polynomial 58, [59, 18, 20], ⟨469, true, (16131/50000)⟩⟩, ⟨.polynomial 59, [58, 57, 31], ⟨568, true, (163409/500000)⟩⟩, ⟨.polynomial 60, [24, 80, 83, 81, 30], ⟨56, true, (13341/100000)⟩⟩, ⟨.polynomial 3, [79, 73, 17, 75, 45], ⟨126, true, (52833/500000)⟩⟩]
def state10 : List Endpoint := [⟨126, true, (52833/500000)⟩, ⟨56, true, (13341/100000)⟩, ⟨568, true, (163409/500000)⟩, ⟨469, true, (16131/50000)⟩, ⟨148, true, (352593/1000000)⟩, ⟨146, true, (319699/1000000)⟩, ⟨356, true, (319733/1000000)⟩, ⟨279, true, (318339/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 4, [94, 40, 89, 81, 49], ⟨38, true, (104863/1000000)⟩⟩, ⟨.polynomial 5, [10, 73, 82, 74, 51], ⟨138, true, (127477/1000000)⟩⟩, ⟨.polynomial 61, [88, 6, 14, 66, 57], ⟨478, true, (125539/1000000)⟩⟩, ⟨.polynomial 8, [18, 73, 92, 80, 52], ⟨57, true, (33417/250000)⟩⟩, ⟨.polynomial 11, [18, 66, 88, 75, 57], ⟨139, true, (679/4000)⟩⟩, ⟨.polynomial 12, [4, 71, 90, 77, 59], ⟨358, true, (100909/1000000)⟩⟩, ⟨.polynomial 14, [16, 92, 76, 99, 83, 96, 62], ⟨237, true, (184419/1000000)⟩⟩, ⟨.polynomial 15, [13, 93, 68, 97, 77, 94, 63], ⟨367, true, (5371/40000)⟩⟩]
def state11 : List Endpoint := [⟨367, true, (5371/40000)⟩, ⟨237, true, (184419/1000000)⟩, ⟨358, true, (100909/1000000)⟩, ⟨139, true, (679/4000)⟩, ⟨57, true, (33417/250000)⟩, ⟨478, true, (125539/1000000)⟩, ⟨138, true, (127477/1000000)⟩, ⟨38, true, (104863/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 62, [46, 82, 13, 16, 76, 84, 54], ⟨156, true, (51141/250000)⟩⟩, ⟨.polynomial 22, [96, 7, 91, 82, 21, 78, 66], ⟨468, true, (201699/1000000)⟩⟩, ⟨.polynomial 27, [4, 30, 95, 79, 9, 1, 68], ⟨168, true, (56129/500000)⟩⟩, ⟨.polynomial 63, [104, 36, 24, 18, 103, 33, 58], ⟨79, true, (37391/200000)⟩⟩, ⟨.polynomial 28, [101, 71, 6, 0, 11, 33, 64], ⟨379, true, (113713/1000000)⟩⟩, ⟨.polynomial 29, [104, 14, 91], ⟨25, true, (31941/100000)⟩⟩, ⟨.polynomial 32, [100, 10, 81], ⟨45, true, (79917/250000)⟩⟩, ⟨.polynomial 34, [102, 97, 5], ⟨48, true, (387699/1000000)⟩⟩]
def state12 : List Endpoint := [⟨48, true, (387699/1000000)⟩, ⟨45, true, (79917/250000)⟩, ⟨25, true, (31941/100000)⟩, ⟨379, true, (113713/1000000)⟩, ⟨79, true, (37391/200000)⟩, ⟨168, true, (56129/500000)⟩, ⟨468, true, (201699/1000000)⟩, ⟨156, true, (51141/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 36, [9, 93, 86], ⟨235, true, (370419/1000000)⟩⟩, ⟨.polynomial 37, [45, 17, 86], ⟨123, true, (324983/1000000)⟩⟩, ⟨.polynomial 39, [18, 93, 35], ⟨127, true, (66473/200000)⟩⟩, ⟨.polynomial 41, [89, 11, 80], ⟨356, true, (12811/40000)⟩⟩, ⟨.polynomial 64, [84, 17, 57], ⟨148, true, (355953/1000000)⟩⟩, ⟨.polynomial 44, [6, 76], ⟨145, true, (6027/40000)⟩⟩, ⟨.polynomial 45, [33, 73], ⟨178, true, (30809/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [80, 92, 43, 111, 7, 95, 2], ⟨468, true, (202759/1000000)⟩⟩]
def state13 : List Endpoint := [⟨468, true, (202759/1000000)⟩, ⟨178, true, (30809/200000)⟩, ⟨145, true, (6027/40000)⟩, ⟨148, true, (355953/1000000)⟩, ⟨356, true, (12811/40000)⟩, ⟨127, true, (66473/200000)⟩, ⟨123, true, (324983/1000000)⟩, ⟨235, true, (370419/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [81, 93, 44, 112, 35, 54, 1], ⟨678, true, (19391/125000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [58, 17, 108, 113, 109, 20, 50], ⟨169, true, (106901/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [81, 90, 45, 112, 25, 98, 24], ⟨378, true, (12621/125000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [82, 91, 46, 113, 11, 6], ⟨478, true, (127881/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [80, 30, 110, 29, 117, 27], ⟨36, true, (93107/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [81, 89, 40, 25, 123, 12, 110], ⟨237, true, (200493/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [81, 19, 112, 50, 124, 12, 111], ⟨236, true, (33223/250000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [63, 6, 113, 114, 27, 116], ⟨56, true, (133627/1000000)⟩⟩]
def state14 : List Endpoint := [⟨56, true, (133627/1000000)⟩, ⟨236, true, (33223/250000)⟩, ⟨237, true, (200493/1000000)⟩, ⟨36, true, (93107/1000000)⟩, ⟨478, true, (127881/1000000)⟩, ⟨378, true, (12621/125000)⟩, ⟨169, true, (106901/1000000)⟩, ⟨678, true, (19391/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨56, true, (133627/1000000)⟩, ⟨236, true, (33223/250000)⟩, ⟨237, true, (200493/1000000)⟩, ⟨36, true, (93107/1000000)⟩, ⟨478, true, (127881/1000000)⟩, ⟨378, true, (12621/125000)⟩, ⟨169, true, (106901/1000000)⟩, ⟨678, true, (19391/125000)⟩, ⟨468, true, (202759/1000000)⟩, ⟨178, true, (30809/200000)⟩, ⟨145, true, (6027/40000)⟩, ⟨356, true, (12811/40000)⟩, ⟨127, true, (66473/200000)⟩, ⟨25, true, (31941/100000)⟩, ⟨379, true, (113713/1000000)⟩, ⟨168, true, (56129/500000)⟩, ⟨358, true, (100909/1000000)⟩, ⟨139, true, (679/4000)⟩, ⟨138, true, (127477/1000000)⟩, ⟨38, true, (104863/1000000)⟩, ⟨126, true, (52833/500000)⟩, ⟨469, true, (16131/50000)⟩, ⟨146, true, (319699/1000000)⟩, ⟨279, true, (318339/1000000)⟩, ⟨259, true, (182263/500000)⟩, ⟨14, true, (359763/1000000)⟩, ⟨167, true, (133699/1000000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨78, false, (576029/1000000)⟩, ⟨37, false, (619799/1000000)⟩, ⟨149, true, (55151/500000)⟩, ⟨157, true, (32701/250000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨158, false, (31894733823/40000000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨48, false, (184061/250000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨35, false, (873693/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259924743893/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 18, 19, 21, 26, 27, 30, 31, 32, 35, 37, 39, 40, 45, 49, 50, 54, 63, 64, 65, 71, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 123, 124, 125, 126] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,5, true⟩, [40, 60, 67, 2, 13, 78], ⟨57, true, (133709/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [41, 61, 68, 3, 67, 18, 53], ⟨179, true, (13699/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [41, 61, 22, 3, 25, 16, 0], ⟨679, true, (14203/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 25, 23, 30, 27, 58, 55], ⟨569, true, (38599/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [42, 58, 16, 38, 28, 59, 56], ⟨579, true, (15261/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [42, 26, 69, 32, 85, 30, 79], ⟨16, true, (3839/31250)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 34, 29, 40, 86, 31, 80], ⟨17, true, (19517/100000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [36, 33, 72, 27, 78, 25, 12], ⟨368, true, (100313/1000000)⟩⟩]
def state15 : List Endpoint := [⟨368, true, (100313/1000000)⟩, ⟨17, true, (19517/100000)⟩, ⟨16, true, (3839/31250)⟩, ⟨579, true, (15261/125000)⟩, ⟨569, true, (38599/200000)⟩, ⟨679, true, (14203/100000)⟩, ⟨179, true, (13699/125000)⟩, ⟨57, true, (133709/1000000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [44, 57, 36, 12, 30, 23, 14], ⟨167, true, (69191/500000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [44, 18, 59, 42, 20, 68, 1], ⟨367, true, (138107/1000000)⟩⟩, ⟨.polynomial 46, [89, 10, 78], ⟨25, true, (319627/1000000)⟩⟩, ⟨.polynomial 47, [14, 5, 70], ⟨13, true, (61791/200000)⟩⟩, ⟨.polynomial 48, [88, 5, 66], ⟨14, true, (38117/100000)⟩⟩, ⟨.polynomial 49, [90, 85, 21], ⟨48, true, (388759/1000000)⟩⟩, ⟨.polynomial 50, [87, 86, 21], ⟨78, true, (42641/125000)⟩⟩, ⟨.polynomial 51, [17, 82, 75], ⟨235, true, (386493/1000000)⟩⟩]
def state16 : List Endpoint := [⟨235, true, (386493/1000000)⟩, ⟨78, true, (42641/125000)⟩, ⟨48, true, (388759/1000000)⟩, ⟨14, true, (38117/100000)⟩, ⟨13, true, (61791/200000)⟩, ⟨25, true, (319627/1000000)⟩, ⟨367, true, (138107/1000000)⟩, ⟨167, true, (69191/500000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 52, [17, 36, 75], ⟨123, true, (165779/500000)⟩⟩, ⟨.polynomial 53, [85, 81, 13], ⟨259, true, (75799/200000)⟩⟩, ⟨.polynomial 65, [38, 83, 9], ⟨127, true, (42131/125000)⟩⟩, ⟨.polynomial 54, [84, 83, 16], ⟨279, true, (32803/100000)⟩⟩, ⟨.polynomial 55, [80, 10, 71], ⟨356, true, (324107/1000000)⟩⟩, ⟨.polynomial 56, [75, 74, 12], ⟨146, true, (162191/500000)⟩⟩, ⟨.polynomial 57, [76, 26, 31], ⟨148, true, (187463/500000)⟩⟩, ⟨.polynomial 58, [76, 51, 20], ⟨469, true, (332311/1000000)⟩⟩]
def state17 : List Endpoint := [⟨469, true, (332311/1000000)⟩, ⟨148, true, (187463/500000)⟩, ⟨146, true, (162191/500000)⟩, ⟨356, true, (324107/1000000)⟩, ⟨279, true, (32803/100000)⟩, ⟨127, true, (42131/125000)⟩, ⟨259, true, (75799/200000)⟩, ⟨123, true, (165779/500000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 59, [75, 74, 31], ⟨568, true, (42641/125000)⟩⟩, ⟨.polynomial 66, [103, 97, 44, 25, 68], ⟨36, true, (46567/500000)⟩⟩, ⟨.polynomial 60, [25, 98, 101, 99, 56], ⟨56, true, (133633/1000000)⟩⟩, ⟨.polynomial 4, [109, 43, 105, 98, 67], ⟨38, true, (1311/12500)⟩⟩, ⟨.polynomial 5, [11, 90, 99, 91, 69], ⟨138, true, (129401/1000000)⟩⟩, ⟨.polynomial 61, [105, 6, 15, 83, 75], ⟨478, true, (65663/500000)⟩⟩, ⟨.polynomial 8, [19, 90, 108, 97, 70], ⟨57, true, (133737/1000000)⟩⟩, ⟨.polynomial 11, [19, 83, 105, 92, 75], ⟨139, true, (21297/125000)⟩⟩]
def state18 : List Endpoint := [⟨139, true, (21297/125000)⟩, ⟨57, true, (133737/1000000)⟩, ⟨478, true, (65663/500000)⟩, ⟨138, true, (129401/1000000)⟩, ⟨38, true, (1311/12500)⟩, ⟨56, true, (133633/1000000)⟩, ⟨36, true, (46567/500000)⟩, ⟨568, true, (42641/125000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 12, [4, 88, 107, 94, 77], ⟨358, true, (100911/1000000)⟩⟩, ⟨.polynomial 62, [43, 97, 11, 15, 91, 99, 70], ⟨156, true, (53109/250000)⟩⟩, ⟨.polynomial 22, [111, 5, 106, 97, 20, 93, 81], ⟨468, true, (40861/200000)⟩⟩, ⟨.polynomial 27, [2, 29, 110, 94, 7, 1, 83], ⟨168, true, (56781/500000)⟩⟩, ⟨.polynomial 63, [117, 34, 23, 16, 116, 64, 74], ⟨79, true, (39869/200000)⟩⟩, ⟨.polynomial 28, [115, 86, 4, 0, 9, 32, 80], ⟨379, true, (3611/31250)⟩⟩, ⟨.polynomial 32, [114, 7, 95], ⟨45, true, (319737/1000000)⟩⟩, ⟨.polynomial 34, [116, 111, 4], ⟨48, true, (78061/200000)⟩⟩]
def state19 : List Endpoint := [⟨48, true, (78061/200000)⟩, ⟨45, true, (319737/1000000)⟩, ⟨379, true, (3611/31250)⟩, ⟨79, true, (39869/200000)⟩, ⟨168, true, (56781/500000)⟩, ⟨468, true, (40861/200000)⟩, ⟨156, true, (53109/250000)⟩, ⟨358, true, (100911/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨48, true, (78061/200000)⟩, ⟨45, true, (319737/1000000)⟩, ⟨379, true, (3611/31250)⟩, ⟨168, true, (56781/500000)⟩, ⟨358, true, (100911/1000000)⟩, ⟨139, true, (21297/125000)⟩, ⟨57, true, (133737/1000000)⟩, ⟨478, true, (65663/500000)⟩, ⟨138, true, (129401/1000000)⟩, ⟨38, true, (1311/12500)⟩, ⟨56, true, (133633/1000000)⟩, ⟨36, true, (46567/500000)⟩, ⟨568, true, (42641/125000)⟩, ⟨469, true, (332311/1000000)⟩, ⟨146, true, (162191/500000)⟩, ⟨356, true, (324107/1000000)⟩, ⟨279, true, (32803/100000)⟩, ⟨127, true, (42131/125000)⟩, ⟨259, true, (75799/200000)⟩, ⟨123, true, (165779/500000)⟩, ⟨235, true, (386493/1000000)⟩, ⟨78, true, (42641/125000)⟩, ⟨14, true, (38117/100000)⟩, ⟨367, true, (138107/1000000)⟩, ⟨167, true, (69191/500000)⟩, ⟨17, true, (19517/100000)⟩, ⟨16, true, (3839/31250)⟩, ⟨179, true, (13699/125000)⟩, ⟨378, true, (12621/125000)⟩, ⟨178, true, (30809/200000)⟩, ⟨126, true, (52833/500000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨78, false, (576029/1000000)⟩, ⟨37, false, (619799/1000000)⟩, ⟨149, true, (55151/500000)⟩, ⟨157, true, (32701/250000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨158, false, (31894733823/40000000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨35, false, (873693/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259924743893/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 4, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 31, 33, 34, 38, 45, 49, 60, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.polynomial 64, [57, 7, 29], ⟨148, true, (378371/1000000)⟩⟩, ⟨.polynomial 44, [2, 50], ⟨145, true, (150707/1000000)⟩⟩, ⟨.polynomial 45, [23, 48], ⟨178, true, (16079/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [53, 64, 29, 14, 3, 67, 2], ⟨468, true, (41553/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [54, 65, 30, 15, 25, 32, 1], ⟨678, true, (40007/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [40, 28, 80, 16, 81, 10, 32], ⟨169, true, (107103/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [55, 63, 31, 84, 15, 70, 14], ⟨378, true, (50651/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [56, 64, 32, 85, 7, 6], ⟨478, true, (16523/125000)⟩⟩]
def state20 : List Endpoint := [⟨478, true, (16523/125000)⟩, ⟨378, true, (50651/500000)⟩, ⟨169, true, (107103/1000000)⟩, ⟨678, true, (40007/250000)⟩, ⟨468, true, (41553/200000)⟩, ⟨178, true, (16079/100000)⟩, ⟨145, true, (150707/1000000)⟩, ⟨148, true, (378371/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [55, 20, 82, 18, 88, 17], ⟨36, true, (46569/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [56, 62, 30, 15, 93, 29, 82], ⟨237, true, (211701/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [56, 13, 84, 36, 94, 29, 83], ⟨236, true, (134023/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [45, 6, 85, 86, 17, 88], ⟨56, true, (66819/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [56, 74, 81, 2, 80, 17, 67], ⟨179, true, (54837/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [56, 74, 43, 2, 29, 15, 0], ⟨679, true, (1151/8000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [56, 28, 44, 45, 32, 72, 69], ⟨569, true, (99933/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [57, 72, 32, 53, 33, 73, 70], ⟨579, true, (61819/500000)⟩⟩]
def state21 : List Endpoint := [⟨579, true, (61819/500000)⟩, ⟨569, true, (99933/500000)⟩, ⟨679, true, (1151/8000)⟩, ⟨179, true, (54837/500000)⟩, ⟨56, true, (66819/500000)⟩, ⟨236, true, (134023/1000000)⟩, ⟨237, true, (211701/1000000)⟩, ⟨36, true, (46569/500000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [57, 29, 82, 47, 98, 38, 92], ⟨16, true, (125243/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [58, 49, 33, 55, 99, 39, 93], ⟨17, true, (25841/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [51, 42, 85, 48, 91, 26, 11], ⟨368, true, (1007/10000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [59, 71, 51, 11, 33, 22, 13], ⟨167, true, (34849/250000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [59, 17, 73, 57, 35, 81, 1], ⟨367, true, (70433/500000)⟩⟩, ⟨.polynomial 46, [102, 9, 91], ⟨25, true, (159819/500000)⟩⟩, ⟨.polynomial 47, [13, 5, 83], ⟨13, true, (311381/1000000)⟩⟩, ⟨.polynomial 48, [101, 5, 80], ⟨14, true, (49091/125000)⟩⟩]
def state22 : List Endpoint := [⟨14, true, (49091/125000)⟩, ⟨13, true, (311381/1000000)⟩, ⟨25, true, (159819/500000)⟩, ⟨367, true, (70433/500000)⟩, ⟨167, true, (34849/250000)⟩, ⟨368, true, (1007/10000)⟩, ⟨17, true, (25841/125000)⟩, ⟨16, true, (125243/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨14, true, (49091/125000)⟩, ⟨13, true, (311381/1000000)⟩, ⟨25, true, (159819/500000)⟩, ⟨367, true, (70433/500000)⟩, ⟨167, true, (34849/250000)⟩, ⟨17, true, (25841/125000)⟩, ⟨16, true, (125243/1000000)⟩, ⟨579, true, (61819/500000)⟩, ⟨569, true, (99933/500000)⟩, ⟨679, true, (1151/8000)⟩, ⟨179, true, (54837/500000)⟩, ⟨236, true, (134023/1000000)⟩, ⟨237, true, (211701/1000000)⟩, ⟨36, true, (46569/500000)⟩, ⟨478, true, (16523/125000)⟩, ⟨378, true, (50651/500000)⟩, ⟨678, true, (40007/250000)⟩, ⟨468, true, (41553/200000)⟩, ⟨178, true, (16079/100000)⟩, ⟨145, true, (150707/1000000)⟩, ⟨358, true, (100911/1000000)⟩, ⟨38, true, (1311/12500)⟩, ⟨126, true, (52833/500000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨37, false, (619799/1000000)⟩, ⟨149, true, (55151/500000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨158, false, (31894733823/40000000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨35, false, (873693/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259924743893/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21, 22, 28, 33, 54, 55, 56, 57, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 49, [69, 64, 17], ⟨48, true, (78753/200000)⟩⟩, ⟨.polynomial 50, [66, 65, 17], ⟨78, true, (86507/250000)⟩⟩, ⟨.polynomial 51, [14, 61, 54], ⟨235, true, (397701/1000000)⟩⟩, ⟨.polynomial 52, [14, 25, 54], ⟨123, true, (332689/1000000)⟩⟩, ⟨.polynomial 53, [64, 60, 12], ⟨259, true, (192933/500000)⟩⟩, ⟨.polynomial 65, [27, 62, 9], ⟨127, true, (169031/500000)⟩⟩, ⟨.polynomial 54, [63, 62, 15], ⟨279, true, (2639/8000)⟩⟩, ⟨.polynomial 55, [59, 10, 51], ⟨356, true, (163433/500000)⟩⟩]
def state23 : List Endpoint := [⟨356, true, (163433/500000)⟩, ⟨279, true, (2639/8000)⟩, ⟨127, true, (169031/500000)⟩, ⟨259, true, (192933/500000)⟩, ⟨123, true, (332689/1000000)⟩, ⟨235, true, (397701/1000000)⟩, ⟨78, true, (86507/250000)⟩, ⟨48, true, (78753/200000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 56, [55, 54, 12], ⟨146, true, (81349/250000)⟩⟩, ⟨.polynomial 57, [56, 23, 27], ⟨148, true, (192987/500000)⟩⟩, ⟨.polynomial 58, [56, 34, 19], ⟨469, true, (83539/250000)⟩⟩, ⟨.polynomial 5, [7, 65, 74, 66, 46], ⟨138, true, (129573/1000000)⟩⟩, ⟨.polynomial 61, [80, 2, 11, 59, 51], ⟨478, true, (134087/1000000)⟩⟩, ⟨.polynomial 8, [15, 65, 83, 72, 47], ⟨57, true, (133739/1000000)⟩⟩, ⟨.polynomial 11, [15, 59, 80, 67, 52], ⟨139, true, (170853/1000000)⟩⟩, ⟨.polynomial 62, [34, 71, 6, 10, 65, 73, 46], ⟨156, true, (26949/125000)⟩⟩]
def state24 : List Endpoint := [⟨156, true, (26949/125000)⟩, ⟨139, true, (170853/1000000)⟩, ⟨57, true, (133739/1000000)⟩, ⟨478, true, (134087/1000000)⟩, ⟨138, true, (129573/1000000)⟩, ⟨469, true, (83539/250000)⟩, ⟨148, true, (192987/500000)⟩, ⟨146, true, (81349/250000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 67, [78, 23, 43, 75, 74, 65, 47], ⟨157, true, (131463/1000000)⟩⟩, ⟨.polynomial 27, [37, 23, 84, 68, 38, 1, 58], ⟨168, true, (57109/500000)⟩⟩, ⟨.polynomial 63, [90, 28, 18, 11, 89, 42, 50], ⟨79, true, (10229/50000)⟩⟩, ⟨.polynomial 28, [89, 61, 39, 0, 40, 26, 56], ⟨379, true, (116371/1000000)⟩⟩, ⟨.polynomial 32, [88, 6, 69], ⟨45, true, (319739/1000000)⟩⟩, ⟨.polynomial 64, [68, 8, 39], ⟨148, true, (387877/1000000)⟩⟩, ⟨.polynomial 44, [1, 61], ⟨145, true, (37677/250000)⟩⟩, ⟨.polynomial 45, [21, 59], ⟨178, true, (163099/1000000)⟩⟩]
def state25 : List Endpoint := [⟨178, true, (163099/1000000)⟩, ⟨145, true, (37677/250000)⟩, ⟨148, true, (387877/1000000)⟩, ⟨45, true, (319739/1000000)⟩, ⟨379, true, (116371/1000000)⟩, ⟨79, true, (10229/50000)⟩, ⟨168, true, (57109/500000)⟩, ⟨157, true, (131463/1000000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [64, 75, 30, 37, 23, 78, 2], ⟨468, true, (210323/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [65, 76, 31, 38, 23, 40, 1], ⟨678, true, (161651/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [52, 29, 91, 39, 92, 11, 36], ⟨169, true, (107187/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [66, 74, 32, 95, 48, 81, 15], ⟨378, true, (25333/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [67, 75, 33, 96, 27, 6], ⟨478, true, (67207/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [66, 72, 27, 15, 102, 26, 92], ⟨237, true, (54501/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [66, 12, 94, 36, 103, 26, 93], ⟨236, true, (134217/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [65, 83, 90, 1, 89, 16, 76], ⟨179, true, (109737/1000000)⟩⟩]
def state26 : List Endpoint := [⟨179, true, (109737/1000000)⟩, ⟨236, true, (134217/1000000)⟩, ⟨237, true, (54501/250000)⟩, ⟨478, true, (67207/500000)⟩, ⟨378, true, (25333/250000)⟩, ⟨169, true, (107187/1000000)⟩, ⟨678, true, (161651/1000000)⟩, ⟨468, true, (210323/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 83, 54, 1, 25, 12, 0], ⟨679, true, (7217/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [65, 24, 55, 56, 28, 81, 78], ⟨569, true, (8111/40000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [66, 81, 28, 62, 29, 82, 79], ⟨579, true, (62187/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [66, 24, 91, 58, 106, 35, 101], ⟨16, true, (15817/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [67, 60, 29, 64, 107, 36, 102], ⟨17, true, (42391/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [62, 41, 94, 59, 100, 25, 9], ⟨368, true, (50367/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [68, 80, 62, 9, 29, 20, 11], ⟨167, true, (139701/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [68, 15, 82, 22, 31, 90, 1], ⟨367, true, (142111/1000000)⟩⟩]
def state27 : List Endpoint := [⟨367, true, (142111/1000000)⟩, ⟨167, true, (139701/1000000)⟩, ⟨368, true, (50367/500000)⟩, ⟨17, true, (42391/200000)⟩, ⟨16, true, (15817/125000)⟩, ⟨579, true, (62187/500000)⟩, ⟨569, true, (8111/40000)⟩, ⟨679, true, (7217/50000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨367, true, (142111/1000000)⟩, ⟨167, true, (139701/1000000)⟩, ⟨17, true, (42391/200000)⟩, ⟨16, true, (15817/125000)⟩, ⟨579, true, (62187/500000)⟩, ⟨569, true, (8111/40000)⟩, ⟨679, true, (7217/50000)⟩, ⟨179, true, (109737/1000000)⟩, ⟨236, true, (134217/1000000)⟩, ⟨237, true, (54501/250000)⟩, ⟨478, true, (67207/500000)⟩, ⟨378, true, (25333/250000)⟩, ⟨678, true, (161651/1000000)⟩, ⟨468, true, (210323/1000000)⟩, ⟨178, true, (163099/1000000)⟩, ⟨145, true, (37677/250000)⟩, ⟨57, true, (133739/1000000)⟩, ⟨36, true, (46569/500000)⟩, ⟨358, true, (100911/1000000)⟩, ⟨38, true, (1311/12500)⟩, ⟨126, true, (52833/500000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨37, false, (619799/1000000)⟩, ⟨149, true, (55151/500000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨158, false, (31894733823/40000000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨35, false, (873693/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259924743893/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 26, 53, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 47, [17, 3, 49], ⟨13, true, (156337/500000)⟩⟩, ⟨.polynomial 48, [67, 3, 46], ⟨14, true, (79591/200000)⟩⟩, ⟨.polynomial 49, [69, 64, 15], ⟨48, true, (396323/1000000)⟩⟩, ⟨.polynomial 50, [66, 65, 15], ⟨78, true, (347651/1000000)⟩⟩, ⟨.polynomial 51, [13, 61, 54], ⟨235, true, (101001/250000)⟩⟩, ⟨.polynomial 52, [13, 25, 54], ⟨123, true, (332883/1000000)⟩⟩, ⟨.polynomial 53, [64, 60, 11], ⟨259, true, (15551/40000)⟩⟩, ⟨.polynomial 65, [27, 62, 8], ⟨127, true, (338367/1000000)⟩⟩]
def state28 : List Endpoint := [⟨127, true, (338367/1000000)⟩, ⟨259, true, (15551/40000)⟩, ⟨123, true, (332883/1000000)⟩, ⟨235, true, (101001/250000)⟩, ⟨78, true, (347651/1000000)⟩, ⟨48, true, (396323/1000000)⟩, ⟨14, true, (79591/200000)⟩, ⟨13, true, (156337/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 54, [63, 62, 14], ⟨279, true, (16517/50000)⟩⟩, ⟨.polynomial 55, [59, 9, 51], ⟨356, true, (328111/1000000)⟩⟩, ⟨.polynomial 56, [55, 54, 11], ⟨146, true, (325701/1000000)⟩⟩, ⟨.polynomial 57, [56, 21, 25], ⟨148, true, (390513/1000000)⟩⟩, ⟨.polynomial 58, [56, 34, 18], ⟨469, true, (334621/1000000)⟩⟩, ⟨.polynomial 5, [7, 65, 74, 66, 46], ⟨138, true, (64801/500000)⟩⟩, ⟨.polynomial 61, [80, 2, 11, 59, 51], ⟨478, true, (135307/1000000)⟩⟩, ⟨.polynomial 11, [14, 58, 79, 66, 51], ⟨139, true, (42777/250000)⟩⟩]
def state29 : List Endpoint := [⟨139, true, (42777/250000)⟩, ⟨478, true, (135307/1000000)⟩, ⟨138, true, (64801/500000)⟩, ⟨469, true, (334621/1000000)⟩, ⟨148, true, (390513/1000000)⟩, ⟨146, true, (325701/1000000)⟩, ⟨356, true, (328111/1000000)⟩, ⟨279, true, (16517/50000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 62, [31, 70, 5, 9, 64, 72, 45], ⟨156, true, (216873/1000000)⟩⟩, ⟨.polynomial 67, [77, 21, 42, 74, 73, 64, 46], ⟨157, true, (66039/500000)⟩⟩, ⟨.polynomial 27, [36, 21, 83, 67, 37, 1, 57], ⟨168, true, (114521/1000000)⟩⟩, ⟨.polynomial 63, [89, 26, 17, 10, 88, 41, 49], ⟨79, true, (103403/500000)⟩⟩, ⟨.polynomial 28, [88, 60, 38, 0, 39, 24, 55], ⟨379, true, (116729/1000000)⟩⟩, ⟨.polynomial 64, [66, 6, 35], ⟨148, true, (195703/500000)⟩⟩, ⟨.polynomial 45, [18, 56], ⟨178, true, (20483/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [61, 72, 26, 40, 20, 75, 1], ⟨468, true, (105761/500000)⟩⟩]
def state30 : List Endpoint := [⟨468, true, (105761/500000)⟩, ⟨178, true, (20483/125000)⟩, ⟨148, true, (195703/500000)⟩, ⟨379, true, (116729/1000000)⟩, ⟨79, true, (103403/500000)⟩, ⟨168, true, (114521/1000000)⟩, ⟨157, true, (66039/500000)⟩, ⟨156, true, (216873/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 73, 27, 41, 20, 35, 1], ⟨678, true, (162139/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [49, 25, 88, 42, 89, 9, 32], ⟨169, true, (21447/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [63, 71, 28, 92, 45, 78, 12], ⟨378, true, (101337/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [64, 72, 29, 93, 24, 5], ⟨478, true, (135461/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [63, 69, 24, 44, 99, 23, 89], ⟨237, true, (55297/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 10, 91, 32, 100, 23, 90], ⟨236, true, (134251/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [62, 80, 87, 1, 86, 14, 73], ⟨179, true, (109771/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 80, 51, 1, 22, 10, 0], ⟨679, true, (28899/200000)⟩⟩]
def state31 : List Endpoint := [⟨679, true, (28899/200000)⟩, ⟨179, true, (109771/1000000)⟩, ⟨236, true, (134251/1000000)⟩, ⟨237, true, (55297/250000)⟩, ⟨478, true, (135461/1000000)⟩, ⟨378, true, (101337/1000000)⟩, ⟨169, true, (21447/200000)⟩, ⟨678, true, (162139/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 21, 52, 53, 25, 78, 75], ⟨569, true, (20397/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 78, 25, 59, 26, 79, 76], ⟨579, true, (62343/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 21, 88, 55, 103, 32, 98], ⟨16, true, (127121/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 57, 26, 61, 104, 33, 99], ⟨17, true, (1071/5000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [59, 37, 91, 56, 97, 22, 9], ⟨368, true, (5037/50000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [65, 77, 59, 9, 26, 18, 11], ⟨167, true, (8739/62500)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [65, 15, 79, 20, 28, 87, 1], ⟨367, true, (71299/500000)⟩⟩, ⟨.polynomial 47, [56, 4, 88], ⟨13, true, (313259/1000000)⟩⟩]
def state32 : List Endpoint := [⟨13, true, (313259/1000000)⟩, ⟨367, true, (71299/500000)⟩, ⟨167, true, (8739/62500)⟩, ⟨368, true, (5037/50000)⟩, ⟨17, true, (1071/5000)⟩, ⟨16, true, (127121/1000000)⟩, ⟨579, true, (62343/500000)⟩, ⟨569, true, (20397/100000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨13, true, (313259/1000000)⟩, ⟨367, true, (71299/500000)⟩, ⟨167, true, (8739/62500)⟩, ⟨17, true, (1071/5000)⟩, ⟨16, true, (127121/1000000)⟩, ⟨579, true, (62343/500000)⟩, ⟨569, true, (20397/100000)⟩, ⟨679, true, (28899/200000)⟩, ⟨179, true, (109771/1000000)⟩, ⟨236, true, (134251/1000000)⟩, ⟨237, true, (55297/250000)⟩, ⟨478, true, (135461/1000000)⟩, ⟨378, true, (101337/1000000)⟩, ⟨678, true, (162139/1000000)⟩, ⟨468, true, (105761/500000)⟩, ⟨178, true, (20483/125000)⟩, ⟨145, true, (37677/250000)⟩, ⟨57, true, (133739/1000000)⟩, ⟨36, true, (46569/500000)⟩, ⟨358, true, (100911/1000000)⟩, ⟨38, true, (1311/12500)⟩, ⟨126, true, (52833/500000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨37, false, (619799/1000000)⟩, ⟨149, true, (55151/500000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨158, false, (31894733823/40000000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨35, false, (873693/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (259924743893/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.polynomial 48, [67, 3, 46], ⟨14, true, (2001/5000)⟩⟩, ⟨.polynomial 49, [69, 64, 15], ⟨48, true, (198761/500000)⟩⟩, ⟨.polynomial 50, [66, 65, 15], ⟨78, true, (348139/1000000)⟩⟩, ⟨.polynomial 51, [13, 61, 54], ⟨235, true, (101797/250000)⟩⟩, ⟨.polynomial 52, [13, 25, 54], ⟨123, true, (332917/1000000)⟩⟩, ⟨.polynomial 53, [64, 60, 11], ⟨259, true, (38997/100000)⟩⟩, ⟨.polynomial 65, [27, 62, 8], ⟨127, true, (33849/100000)⟩⟩, ⟨.polynomial 54, [63, 62, 14], ⟨279, true, (66099/200000)⟩⟩]
def state33 : List Endpoint := [⟨279, true, (66099/200000)⟩, ⟨127, true, (33849/100000)⟩, ⟨259, true, (38997/100000)⟩, ⟨123, true, (332917/1000000)⟩, ⟨235, true, (101797/250000)⟩, ⟨78, true, (348139/1000000)⟩, ⟨48, true, (198761/500000)⟩, ⟨14, true, (2001/5000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 55, [59, 9, 51], ⟨356, true, (164299/500000)⟩⟩, ⟨.polynomial 56, [55, 54, 11], ⟨146, true, (5091/15625)⟩⟩, ⟨.polynomial 57, [56, 21, 25], ⟨148, true, (15693/40000)⟩⟩, ⟨.polynomial 58, [56, 34, 18], ⟨469, true, (41847/125000)⟩⟩, ⟨.polynomial 5, [7, 65, 74, 66, 46], ⟨138, true, (16201/125000)⟩⟩, ⟨.polynomial 61, [80, 2, 11, 59, 51], ⟨478, true, (5433/40000)⟩⟩, ⟨.polynomial 11, [14, 58, 79, 66, 51], ⟨139, true, (171223/1000000)⟩⟩, ⟨.polynomial 62, [31, 70, 5, 9, 64, 72, 45], ⟨156, true, (217399/1000000)⟩⟩]
def state34 : List Endpoint := [⟨156, true, (217399/1000000)⟩, ⟨139, true, (171223/1000000)⟩, ⟨478, true, (5433/40000)⟩, ⟨138, true, (16201/125000)⟩, ⟨469, true, (41847/125000)⟩, ⟨148, true, (15693/40000)⟩, ⟨146, true, (5091/15625)⟩, ⟨356, true, (164299/500000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 67, [77, 21, 42, 74, 73, 64, 46], ⟨157, true, (132339/1000000)⟩⟩, ⟨.polynomial 27, [36, 21, 83, 67, 37, 1, 57], ⟨168, true, (28663/250000)⟩⟩, ⟨.polynomial 63, [89, 26, 17, 10, 88, 41, 49], ⟨79, true, (41549/200000)⟩⟩, ⟨.polynomial 28, [88, 60, 38, 0, 39, 24, 55], ⟨379, true, (1461/12500)⟩⟩, ⟨.polynomial 64, [66, 6, 35], ⟨148, true, (392689/1000000)⟩⟩, ⟨.polynomial 45, [18, 56], ⟨178, true, (82047/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [61, 72, 26, 40, 20, 75, 1], ⟨468, true, (212011/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 73, 27, 41, 20, 35, 1], ⟨678, true, (40571/250000)⟩⟩]
def state35 : List Endpoint := [⟨678, true, (40571/250000)⟩, ⟨468, true, (212011/1000000)⟩, ⟨178, true, (82047/500000)⟩, ⟨148, true, (392689/1000000)⟩, ⟨379, true, (1461/12500)⟩, ⟨79, true, (41549/200000)⟩, ⟨168, true, (28663/250000)⟩, ⟨157, true, (132339/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [49, 25, 88, 42, 89, 9, 32], ⟨169, true, (107257/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [63, 71, 28, 92, 45, 78, 12], ⟨378, true, (50669/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [64, 72, 29, 93, 24, 5], ⟨478, true, (8493/62500)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [63, 69, 24, 44, 99, 23, 89], ⟨237, true, (111341/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 10, 91, 32, 100, 23, 90], ⟨236, true, (134257/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [62, 80, 87, 1, 86, 14, 73], ⟨179, true, (54893/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [62, 80, 51, 1, 22, 10, 0], ⟨679, true, (28911/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [62, 21, 52, 53, 25, 78, 75], ⟨569, true, (10223/50000)⟩⟩]
def state36 : List Endpoint := [⟨569, true, (10223/50000)⟩, ⟨679, true, (28911/200000)⟩, ⟨179, true, (54893/500000)⟩, ⟨236, true, (134257/1000000)⟩, ⟨237, true, (111341/500000)⟩, ⟨478, true, (8493/62500)⟩, ⟨378, true, (50669/500000)⟩, ⟨169, true, (107257/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 78, 25, 59, 26, 79, 76], ⟨579, true, (62407/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 21, 88, 55, 103, 32, 98], ⟨16, true, (31843/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 57, 26, 61, 104, 33, 99], ⟨17, true, (4303/20000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [59, 37, 91, 56, 97, 22, 9], ⟨368, true, (50371/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [65, 77, 59, 9, 26, 18, 11], ⟨167, true, (139877/1000000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [65, 15, 79, 20, 28, 87, 1], ⟨367, true, (142769/1000000)⟩⟩, ⟨.polynomial 47, [56, 4, 88], ⟨13, true, (31351/100000)⟩⟩, ⟨.polynomial 48, [106, 4, 85], ⟨14, true, (8023/20000)⟩⟩]
def state37 : List Endpoint := [⟨14, true, (8023/20000)⟩, ⟨13, true, (31351/100000)⟩, ⟨367, true, (142769/1000000)⟩, ⟨167, true, (139877/1000000)⟩, ⟨368, true, (50371/500000)⟩, ⟨17, true, (4303/20000)⟩, ⟨16, true, (31843/250000)⟩, ⟨579, true, (62407/500000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨14, true, (8023/20000)⟩, ⟨13, true, (31351/100000)⟩, ⟨367, true, (142769/1000000)⟩, ⟨167, true, (139877/1000000)⟩, ⟨368, true, (50371/500000)⟩, ⟨17, true, (4303/20000)⟩, ⟨16, true, (31843/250000)⟩, ⟨579, true, (62407/500000)⟩, ⟨569, true, (10223/50000)⟩, ⟨679, true, (28911/200000)⟩, ⟨179, true, (54893/500000)⟩, ⟨236, true, (134257/1000000)⟩, ⟨237, true, (111341/500000)⟩, ⟨478, true, (8493/62500)⟩, ⟨378, true, (50669/500000)⟩, ⟨678, true, (40571/250000)⟩, ⟨468, true, (212011/1000000)⟩, ⟨178, true, (82047/500000)⟩, ⟨145, true, (37677/250000)⟩, ⟨57, true, (133739/1000000)⟩, ⟨36, true, (46569/500000)⟩, ⟨358, true, (100911/1000000)⟩, ⟨38, true, (1311/12500)⟩, ⟨126, true, (52833/500000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨37, false, (619799/1000000)⟩, ⟨149, true, (55151/500000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨158, false, (31894733823/40000000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨35, false, (873693/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 56, 57, 58, 59, 60, 61, 62, 63, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 49, [67, 62, 16], ⟨48, true, (398011/1000000)⟩⟩, ⟨.polynomial 50, [64, 63, 16], ⟨78, true, (87071/250000)⟩⟩, ⟨.polynomial 51, [14, 59, 53], ⟨235, true, (204341/500000)⟩⟩, ⟨.polynomial 52, [14, 26, 53], ⟨123, true, (332923/1000000)⟩⟩, ⟨.polynomial 53, [62, 58, 12], ⟨259, true, (19523/50000)⟩⟩, ⟨.polynomial 65, [28, 60, 8], ⟨127, true, (338543/1000000)⟩⟩, ⟨.polynomial 54, [61, 60, 15], ⟨279, true, (66111/200000)⟩⟩, ⟨.polynomial 55, [58, 9, 50], ⟨356, true, (328769/1000000)⟩⟩]
def state38 : List Endpoint := [⟨356, true, (328769/1000000)⟩, ⟨279, true, (66111/200000)⟩, ⟨127, true, (338543/1000000)⟩, ⟨259, true, (19523/50000)⟩, ⟨123, true, (332923/1000000)⟩, ⟨235, true, (204341/500000)⟩, ⟨78, true, (87071/250000)⟩, ⟨48, true, (398011/1000000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 56, [54, 53, 11], ⟨146, true, (325877/1000000)⟩⟩, ⟨.polynomial 57, [55, 22, 26], ⟨148, true, (196491/500000)⟩⟩, ⟨.polynomial 58, [55, 35, 19], ⟨469, true, (83709/250000)⟩⟩, ⟨.polynomial 61, [77, 1, 10, 57, 49], ⟨478, true, (68011/500000)⟩⟩, ⟨.polynomial 11, [13, 56, 76, 64, 49], ⟨139, true, (21409/125000)⟩⟩, ⟨.polynomial 62, [31, 67, 4, 8, 62, 69, 44], ⟨156, true, (13601/62500)⟩⟩, ⟨.polynomial 67, [74, 21, 41, 71, 70, 62, 45], ⟨157, true, (26489/200000)⟩⟩, ⟨.polynomial 27, [36, 21, 80, 65, 37, 1, 55], ⟨168, true, (114707/1000000)⟩⟩]
def state39 : List Endpoint := [⟨168, true, (114707/1000000)⟩, ⟨157, true, (26489/200000)⟩, ⟨156, true, (13601/62500)⟩, ⟨139, true, (21409/125000)⟩, ⟨478, true, (68011/500000)⟩, ⟨469, true, (83709/250000)⟩, ⟨148, true, (196491/500000)⟩, ⟨146, true, (325877/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 63, [86, 26, 16, 9, 85, 41, 48], ⟨79, true, (208141/1000000)⟩⟩, ⟨.polynomial 28, [85, 58, 38, 0, 39, 24, 53], ⟨379, true, (116943/1000000)⟩⟩, ⟨.polynomial 64, [64, 6, 35], ⟨148, true, (98279/250000)⟩⟩, ⟨.polynomial 45, [17, 54], ⟨178, true, (164163/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [59, 70, 26, 40, 19, 73, 1], ⟨468, true, (212191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [60, 71, 27, 41, 19, 35, 1], ⟨678, true, (81163/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [48, 24, 85, 42, 86, 9, 32], ⟨169, true, (107267/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [61, 69, 28, 89, 22, 4], ⟨478, true, (27209/200000)⟩⟩]
def state40 : List Endpoint := [⟨478, true, (27209/200000)⟩, ⟨169, true, (107267/1000000)⟩, ⟨678, true, (81163/500000)⟩, ⟨468, true, (212191/1000000)⟩, ⟨178, true, (164163/1000000)⟩, ⟨148, true, (98279/250000)⟩, ⟨379, true, (116943/1000000)⟩, ⟨79, true, (208141/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [60, 66, 22, 43, 95, 21, 85], ⟨237, true, (223353/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [60, 9, 87, 31, 96, 21, 86], ⟨236, true, (67129/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [60, 77, 83, 1, 82, 13, 70], ⟨179, true, (3431/31250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 77, 50, 1, 20, 9, 0], ⟨679, true, (144579/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 19, 51, 52, 23, 75, 72], ⟨569, true, (102331/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 75, 23, 57, 24, 76, 73], ⟨579, true, (62433/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [61, 19, 84, 54, 99, 30, 94], ⟨16, true, (63739/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [62, 56, 24, 59, 100, 31, 95], ⟨17, true, (4311/20000)⟩⟩]
def state41 : List Endpoint := [⟨17, true, (4311/20000)⟩, ⟨16, true, (63739/500000)⟩, ⟨579, true, (62433/500000)⟩, ⟨569, true, (102331/500000)⟩, ⟨679, true, (144579/1000000)⟩, ⟨179, true, (3431/31250)⟩, ⟨236, true, (67129/500000)⟩, ⟨237, true, (223353/1000000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨17, true, (4311/20000)⟩, ⟨16, true, (63739/500000)⟩, ⟨579, true, (62433/500000)⟩, ⟨569, true, (102331/500000)⟩, ⟨679, true, (144579/1000000)⟩, ⟨179, true, (3431/31250)⟩, ⟨236, true, (67129/500000)⟩, ⟨237, true, (223353/1000000)⟩, ⟨478, true, (27209/200000)⟩, ⟨169, true, (107267/1000000)⟩, ⟨678, true, (81163/500000)⟩, ⟨468, true, (212191/1000000)⟩, ⟨178, true, (164163/1000000)⟩, ⟨168, true, (114707/1000000)⟩, ⟨157, true, (26489/200000)⟩, ⟨146, true, (325877/1000000)⟩, ⟨356, true, (328769/1000000)⟩, ⟨368, true, (50371/500000)⟩, ⟨378, true, (50669/500000)⟩, ⟨145, true, (37677/250000)⟩, ⟨57, true, (133739/1000000)⟩, ⟨36, true, (46569/500000)⟩, ⟨358, true, (100911/1000000)⟩, ⟨38, true, (1311/12500)⟩, ⟨126, true, (52833/500000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨37, false, (619799/1000000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨158, false, (31894733823/40000000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨35, false, (873693/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 23, 24, 36, 46, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [30, 41, 26, 8, 15, 13, 9], ⟨167, true, (1399/10000)⟩⟩, ⟨.barycentric ⟨(5,1,8), 7, 3,6, true⟩, [30, 13, 43, 15, 17, 50, 18], ⟨367, true, (71413/500000)⟩⟩, ⟨.polynomial 47, [23, 3, 51], ⟨13, true, (19601/62500)⟩⟩, ⟨.polynomial 48, [67, 3, 49], ⟨14, true, (8031/20000)⟩⟩, ⟨.polynomial 49, [69, 64, 15], ⟨48, true, (398191/1000000)⟩⟩, ⟨.polynomial 50, [66, 65, 15], ⟨78, true, (174163/500000)⟩⟩, ⟨.polynomial 51, [13, 62, 56], ⟨235, true, (409353/1000000)⟩⟩, ⟨.polynomial 53, [64, 60, 10], ⟨259, true, (195331/500000)⟩⟩]
def state42 : List Endpoint := [⟨259, true, (195331/500000)⟩, ⟨235, true, (409353/1000000)⟩, ⟨78, true, (174163/500000)⟩, ⟨48, true, (398191/1000000)⟩, ⟨14, true, (8031/20000)⟩, ⟨13, true, (19601/62500)⟩, ⟨367, true, (71413/500000)⟩, ⟨167, true, (1399/10000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 65, [32, 62, 7], ⟨127, true, (169283/500000)⟩⟩, ⟨.polynomial 54, [63, 62, 13], ⟨279, true, (330579/1000000)⟩⟩, ⟨.polynomial 56, [56, 55, 9], ⟨146, true, (3259/10000)⟩⟩, ⟨.polynomial 57, [57, 19, 23], ⟨148, true, (49151/125000)⟩⟩, ⟨.polynomial 58, [57, 38, 16], ⟨469, true, (16743/50000)⟩⟩, ⟨.polynomial 61, [77, 1, 8, 59, 51], ⟨478, true, (34023/250000)⟩⟩, ⟨.polynomial 11, [11, 58, 76, 65, 51], ⟨139, true, (171293/1000000)⟩⟩, ⟨.polynomial 62, [34, 68, 4, 7, 63, 70, 46], ⟨156, true, (108853/500000)⟩⟩]
def state43 : List Endpoint := [⟨156, true, (108853/500000)⟩, ⟨139, true, (171293/1000000)⟩, ⟨478, true, (34023/250000)⟩, ⟨469, true, (16743/50000)⟩, ⟨148, true, (49151/125000)⟩, ⟨146, true, (3259/10000)⟩, ⟨279, true, (330579/1000000)⟩, ⟨127, true, (169283/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 27, [38, 17, 79, 65, 39, 0, 56], ⟨168, true, (11473/100000)⟩⟩, ⟨.polynomial 63, [85, 22, 13, 7, 84, 43, 49], ⟨79, true, (208307/1000000)⟩⟩, ⟨.polynomial 28, [84, 59, 40, 0, 41, 20, 54], ⟨379, true, (11697/100000)⟩⟩, ⟨.polynomial 64, [65, 5, 31], ⟨148, true, (78651/200000)⟩⟩, ⟨.polynomial 45, [14, 55], ⟨178, true, (164183/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [60, 70, 22, 42, 16, 73, 1], ⟨468, true, (106127/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [61, 71, 23, 43, 16, 40, 1], ⟨678, true, (162339/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [50, 21, 84, 44, 85, 8, 28], ⟨169, true, (107271/1000000)⟩⟩]
def state44 : List Endpoint := [⟨169, true, (107271/1000000)⟩, ⟨678, true, (162339/1000000)⟩, ⟨468, true, (106127/500000)⟩, ⟨178, true, (164183/1000000)⟩, ⟨148, true, (78651/200000)⟩, ⟨379, true, (11697/100000)⟩, ⟨79, true, (208307/1000000)⟩, ⟨168, true, (11473/100000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [62, 70, 24, 88, 19, 4], ⟨478, true, (1361/10000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 67, 19, 45, 94, 18, 84], ⟨237, true, (111823/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [60, 76, 82, 0, 81, 11, 70], ⟨179, true, (21959/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 76, 51, 33, 17, 8, 0], ⟨679, true, (144589/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [60, 17, 52, 53, 20, 75, 72], ⟨569, true, (102373/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [61, 75, 20, 57, 21, 76, 73], ⟨579, true, (15611/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [61, 17, 83, 55, 97, 26, 92], ⟨16, true, (127523/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [62, 57, 21, 59, 98, 27, 93], ⟨17, true, (107859/500000)⟩⟩]
def state45 : List Endpoint := [⟨17, true, (107859/500000)⟩, ⟨16, true, (127523/1000000)⟩, ⟨579, true, (15611/125000)⟩, ⟨569, true, (102373/500000)⟩, ⟨679, true, (144589/1000000)⟩, ⟨179, true, (21959/200000)⟩, ⟨237, true, (111823/500000)⟩, ⟨478, true, (1361/10000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨17, true, (107859/500000)⟩, ⟨16, true, (127523/1000000)⟩, ⟨579, true, (15611/125000)⟩, ⟨569, true, (102373/500000)⟩, ⟨679, true, (144589/1000000)⟩, ⟨179, true, (21959/200000)⟩, ⟨237, true, (111823/500000)⟩, ⟨478, true, (1361/10000)⟩, ⟨169, true, (107271/1000000)⟩, ⟨678, true, (162339/1000000)⟩, ⟨468, true, (106127/500000)⟩, ⟨178, true, (164183/1000000)⟩, ⟨168, true, (11473/100000)⟩, ⟨146, true, (3259/10000)⟩, ⟨236, true, (67129/500000)⟩, ⟨57, true, (133739/1000000)⟩, ⟨36, true, (46569/500000)⟩, ⟨358, true, (100911/1000000)⟩, ⟨38, true, (1311/12500)⟩, ⟨126, true, (52833/500000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨489, false, (161293820079/250000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨235, false, (352433/500000)⟩, ⟨18, false, (54081/100000)⟩, ⟨58, false, (421725158881/500000000000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 21, 38, 52, 53, 54, 55, 56, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [23, 33, 21, 7, 13, 12, 8], ⟨167, true, (13991/100000)⟩⟩, ⟨.polynomial 47, [17, 2, 41], ⟨13, true, (313661/1000000)⟩⟩, ⟨.polynomial 48, [57, 2, 40], ⟨14, true, (200859/500000)⟩⟩, ⟨.polynomial 49, [59, 54, 13], ⟨48, true, (199127/500000)⟩⟩, ⟨.polynomial 50, [56, 55, 13], ⟨78, true, (348339/1000000)⟩⟩, ⟨.polynomial 51, [11, 52, 46], ⟨235, true, (204823/500000)⟩⟩, ⟨.polynomial 53, [54, 50, 9], ⟨259, true, (195373/500000)⟩⟩, ⟨.polynomial 54, [52, 51, 11], ⟨279, true, (330589/1000000)⟩⟩]
def state46 : List Endpoint := [⟨279, true, (330589/1000000)⟩, ⟨259, true, (195373/500000)⟩, ⟨235, true, (204823/500000)⟩, ⟨78, true, (348339/1000000)⟩, ⟨48, true, (199127/500000)⟩, ⟨14, true, (200859/500000)⟩, ⟨13, true, (313661/1000000)⟩, ⟨167, true, (13991/100000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 56, [46, 45, 7], ⟨146, true, (32591/100000)⟩⟩, ⟨.polynomial 57, [47, 16, 20], ⟨148, true, (393283/1000000)⟩⟩, ⟨.polynomial 61, [65, 0, 6, 48, 41], ⟨478, true, (34029/250000)⟩⟩, ⟨.polynomial 11, [9, 47, 64, 53, 41], ⟨139, true, (85651/500000)⟩⟩, ⟨.polynomial 63, [71, 17, 9, 4, 70, 33, 37], ⟨79, true, (208377/1000000)⟩⟩, ⟨.polynomial 28, [70, 46, 30, 0, 31, 15, 42], ⟨379, true, (116981/1000000)⟩⟩, ⟨.polynomial 64, [52, 3, 25], ⟨148, true, (393299/1000000)⟩⟩, ⟨.polynomial 45, [10, 43], ⟨178, true, (164189/1000000)⟩⟩]
def state47 : List Endpoint := [⟨178, true, (164189/1000000)⟩, ⟨148, true, (393299/1000000)⟩, ⟨379, true, (116981/1000000)⟩, ⟨79, true, (208377/1000000)⟩, ⟨139, true, (85651/500000)⟩, ⟨478, true, (34029/250000)⟩, ⟨148, true, (393283/1000000)⟩, ⟨146, true, (32591/100000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [48, 56, 17, 32, 12, 59, 1], ⟨468, true, (8491/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [48, 55, 17, 72, 13, 2], ⟨478, true, (68059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [47, 52, 13, 33, 78, 12, 68], ⟨237, true, (55943/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [46, 60, 66, 0, 65, 7, 55], ⟨179, true, (27449/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [46, 60, 39, 34, 12, 6, 0], ⟨679, true, (72297/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [46, 12, 40, 41, 14, 60, 57], ⟨569, true, (204781/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [46, 43, 14, 44, 80, 19, 75], ⟨17, true, (53947/250000)⟩⟩, ⟨.polynomial 48, [78, 0, 61], ⟨14, true, (100447/250000)⟩⟩]
def state48 : List Endpoint := [⟨14, true, (100447/250000)⟩, ⟨17, true, (53947/250000)⟩, ⟨569, true, (204781/1000000)⟩, ⟨679, true, (72297/500000)⟩, ⟨179, true, (27449/250000)⟩, ⟨237, true, (55943/250000)⟩, ⟨478, true, (68059/500000)⟩, ⟨468, true, (8491/40000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def kept49 : List Endpoint := [⟨14, true, (100447/250000)⟩, ⟨17, true, (53947/250000)⟩, ⟨569, true, (204781/1000000)⟩, ⟨679, true, (72297/500000)⟩, ⟨237, true, (55943/250000)⟩, ⟨478, true, (68059/500000)⟩, ⟨468, true, (8491/40000)⟩, ⟨178, true, (164189/1000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked49 : references state48 [0, 1, 2, 3, 5, 6, 7, 8, 55, 59, 60, 62, 64, 65, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 82] = some kept49 := by decide +kernel

def steps49 : List Step := [⟨.polynomial 49, [25, 21, 6], ⟨48, true, (15931/40000)⟩⟩, ⟨.polynomial 51, [5, 18, 14], ⟨235, true, (102443/250000)⟩⟩, ⟨.polynomial 53, [20, 17, 4], ⟨259, true, (390781/1000000)⟩⟩, ⟨.polynomial 54, [19, 18, 6], ⟨279, true, (165297/500000)⟩⟩, ⟨.polynomial 57, [15, 9, 11], ⟨148, true, (393307/1000000)⟩⟩, ⟨.polynomial 61, [29, 0, 4, 16, 13], ⟨478, true, (136123/1000000)⟩⟩, ⟨.polynomial 64, [17, 0, 13], ⟨148, true, (12291/31250)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [15, 18, 8, 31, 6, 0], ⟨478, true, (34031/250000)⟩⟩]
def state49 : List Endpoint := [⟨478, true, (34031/250000)⟩, ⟨148, true, (12291/31250)⟩, ⟨478, true, (136123/1000000)⟩, ⟨148, true, (393307/1000000)⟩, ⟨279, true, (165297/500000)⟩, ⟨259, true, (390781/1000000)⟩, ⟨235, true, (102443/250000)⟩, ⟨48, true, (15931/40000)⟩] ++ kept49
theorem checked49 : replayWithCorners facts clauses kept49 steps49 = some state49 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-15931/40000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-100447/250000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-102443/250000),[])]
def factor7 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor8 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-390781/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[8, 11]), (-1,[3, 8]), (-1,[11]), (-1,[9, 10]), (1,[9]), (1,[3, 10]), ((-34031/250000),[])]
def factor13 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-165297/500000),[])]
def factor19 : Polynomial := [(1,[5]),(-1,[3])]
def factor20 : Polynomial := [(1,[2]),(-1,[4])]
def factor21 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor29 : Polynomial := [(1,[6]), (-1,[1])]
def factor30 : Polynomial := [(-1,[7]), (1,[0])]
def factor31 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state49, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (15931/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((15931/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨14, true, (100447/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((100447/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨235, true, (102443/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((102443/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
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
  · have he := hb (⟨259, true, (390781/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((390781/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨478, true, (34031/250000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,8) true hs (by decide) (by decide +kernel)
    change (((34031/250000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,8)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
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
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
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
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨279, true, (165297/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((165297/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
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
  · have he := p.projected_budgets.2.t3
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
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
  · have he := p.projected_budgets.2.t8
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t1
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((5421/15625),(29067/62500)), ((177231/1000000),(210761/500000)), ((619283/1000000),(873093/1000000)), ((531397/1000000),(54149/62500)), ((569629/1000000),(873093/1000000)), ((185859/250000),(54149/62500)), ((270071/1000000),(210761/500000)), ((5421/15625),(29067/62500)), ((101533/200000),(9753/12500)), ((11/20),(773763/1000000)), ((193701/250000),1), ((133601/1000000),(300827/1000000)), ((177231/1000000),(209847/500000)), ((901957/1000000),1)]

def box0 : Box := [((327299/1000000),(466321/1000000)), ((42991/250000),(111847/250000)), ((145217/250000),(873693/1000000)), ((26507/50000),(868109/1000000)), ((276497/500000),(873693/1000000)), ((729087/1000000),(868109/1000000)), ((26157/100000),(111847/250000)), ((327299/1000000),(494061/1000000)), ((232313/500000),(220/251)), ((106071/200000),(775853/1000000)), ((93507/125000),1), ((132529/1000000),(302921/1000000)), ((42991/250000),(446239/1000000)), ((857927/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(42991/250000)⟩, ⟨1,3,true,(26507/50000)⟩, ⟨1,11,false,(234917/500000)⟩, ⟨2,11,false,(302921/1000000)⟩, ⟨3,0,false,(466321/1000000)⟩, ⟨3,5,true,(729087/1000000)⟩, ⟨4,12,true,(42991/250000)⟩, ⟨5,11,true,(132529/1000000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRppmmp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((327299/1000000),(466321/1000000)), ((42991/250000),(111847/250000)), ((296113/500000),(87357/100000)), ((26507/50000),(868109/1000000)), ((112549/200000),(873693/1000000)), ((729087/1000000),(867471/1000000)), ((26157/100000),(111847/250000)), ((327299/1000000),(494061/1000000)), ((232313/500000),(220/251)), ((106071/200000),(775853/1000000)), ((752719/1000000),1), ((132529/1000000),(302921/1000000)), ((42991/250000),(106199/250000)), ((888853/1000000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(72717/125000)⟩, ⟨7,12,false,(106199/250000)⟩, ⟨8,4,true,(112549/200000)⟩, ⟨9,2,false,(87357/100000)⟩, ⟨9,10,true,(752719/1000000)⟩, ⟨10,5,false,(867471/1000000)⟩, ⟨10,13,true,(888853/1000000)⟩, ⟨11,2,true,(296113/500000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((327299/1000000),(466321/1000000)), ((42991/250000),(111847/250000)), ((296113/500000),(87357/100000)), ((26507/50000),(868109/1000000)), ((112549/200000),(873693/1000000)), ((729087/1000000),(867471/1000000)), ((66241/250000),(218381/500000)), ((33523/100000),(494061/1000000)), ((251279/500000),(390333/500000)), ((106071/200000),(774991/1000000)), ((752719/1000000),1), ((132529/1000000),(302921/1000000)), ((42991/250000),(106199/250000)), ((888853/1000000),1)]
def cutGroup2 : List Cut := [⟨11,6,false,(218381/500000)⟩, ⟨12,8,false,(25467/31250)⟩, ⟨13,8,true,(466991/1000000)⟩, ⟨14,9,false,(774991/1000000)⟩, ⟨15,7,true,(33523/100000)⟩, ⟨16,6,true,(66241/250000)⟩, ⟨17,8,false,(390333/500000)⟩, ⟨18,8,true,(251279/500000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((327299/1000000),(466321/1000000)), ((42991/250000),(111847/250000)), ((296113/500000),(54591/62500)), ((26507/50000),(433713/500000)), ((112549/200000),(54591/62500)), ((729087/1000000),(433713/500000)), ((66241/250000),(218381/500000)), ((33523/100000),(494061/1000000)), ((251279/500000),(390333/500000)), ((106071/200000),(774991/1000000)), ((752719/1000000),1), ((132553/1000000),(302921/1000000)), ((172181/1000000),(106199/250000)), ((888853/1000000),1)]
def cutGroup3 : List Cut := [⟨19,3,false,(867471/1000000)⟩, ⟨20,4,false,(87357/100000)⟩, ⟨21,11,true,(132553/1000000)⟩, ⟨22,2,false,(54591/62500)⟩, ⟨23,4,false,(54591/62500)⟩, ⟨24,3,false,(433713/500000)⟩, ⟨25,5,false,(433713/500000)⟩, ⟨26,12,true,(172181/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((33523/100000),(466321/1000000)), ((174747/1000000),(218381/500000)), ((296113/500000),(54591/62500)), ((132707/250000),(433713/500000)), ((112549/200000),(54591/62500)), ((729087/1000000),(433713/500000)), ((66241/250000),(218381/500000)), ((33523/100000),(466321/1000000)), ((251279/500000),(390333/500000)), ((269143/500000),(774991/1000000)), ((754139/1000000),1), ((132553/1000000),(302921/1000000)), ((172181/1000000),(106199/250000)), ((888853/1000000),1)]
def cutGroup4 : List Cut := [⟨27,1,true,(172181/1000000)⟩, ⟨28,9,true,(269143/500000)⟩, ⟨29,1,false,(218381/500000)⟩, ⟨30,0,true,(33523/100000)⟩, ⟨30,7,false,(466321/1000000)⟩, ⟨0,1,true,(174747/1000000)⟩, ⟨1,3,true,(132707/250000)⟩, ⟨2,10,true,(754139/1000000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((33523/100000),(232819/500000)), ((174747/1000000),(218381/500000)), ((296113/500000),(873353/1000000)), ((132707/250000),(433713/500000)), ((70691/125000),(54591/62500)), ((368509/500000),(433713/500000)), ((66241/250000),(218381/500000)), ((33523/100000),(466321/1000000)), ((251279/500000),(390333/500000)), ((269143/500000),(774991/1000000)), ((754139/1000000),1), ((66551/500000),(150883/500000)), ((174747/1000000),(52751/125000)), ((888853/1000000),1)]
def cutGroup5 : List Cut := [⟨2,11,false,(150883/500000)⟩, ⟨3,0,false,(232819/500000)⟩, ⟨3,5,true,(368509/500000)⟩, ⟨4,12,true,(174747/1000000)⟩, ⟨5,11,true,(66551/500000)⟩, ⟨7,12,false,(52751/125000)⟩, ⟨8,4,true,(70691/125000)⟩, ⟨9,2,false,(873353/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((33523/100000),(232819/500000)), ((174747/1000000),(218381/500000)), ((606951/1000000),(873353/1000000)), ((132707/250000),(433713/500000)), ((70691/125000),(54591/62500)), ((368509/500000),(433449/500000)), ((267747/1000000),(107087/250000)), ((21353/62500),(466321/1000000)), ((251279/500000),(390333/500000)), ((269143/500000),(774311/1000000)), ((76201/100000),1), ((66551/500000),(150883/500000)), ((174747/1000000),(52751/125000)), ((112013/125000),1)]
def cutGroup6 : List Cut := [⟨9,10,true,(76201/100000)⟩, ⟨10,5,false,(433449/500000)⟩, ⟨10,13,true,(112013/125000)⟩, ⟨11,2,true,(606951/1000000)⟩, ⟨11,6,false,(107087/250000)⟩, ⟨14,9,false,(774311/1000000)⟩, ⟨15,7,true,(21353/62500)⟩, ⟨16,6,true,(267747/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((33523/100000),(232819/500000)), ((174747/1000000),(218381/500000)), ((606951/1000000),(873259/1000000)), ((132707/250000),(43343/50000)), ((70691/125000),(873259/1000000)), ((368509/500000),(433449/500000)), ((267747/1000000),(107087/250000)), ((21353/62500),(466321/1000000)), ((505341/1000000),(780433/1000000)), ((269143/500000),(774311/1000000)), ((76201/100000),1), ((66561/500000),(150883/500000)), ((174747/1000000),(52751/125000)), ((112013/125000),1)]
def cutGroup7 : List Cut := [⟨17,8,false,(780433/1000000)⟩, ⟨18,8,true,(505341/1000000)⟩, ⟨19,3,false,(433449/500000)⟩, ⟨20,4,false,(873353/1000000)⟩, ⟨21,11,true,(66561/500000)⟩, ⟨22,2,false,(873259/1000000)⟩, ⟨23,4,false,(873259/1000000)⟩, ⟨24,3,false,(43343/50000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((21353/62500),(232819/500000)), ((177071/1000000),(107087/250000)), ((606951/1000000),(873259/1000000)), ((132707/250000),(43343/50000)), ((70691/125000),(873259/1000000)), ((368509/500000),(43343/50000)), ((267747/1000000),(107087/250000)), ((21353/62500),(232819/500000)), ((505341/1000000),(780433/1000000)), ((8511/15625),(774311/1000000)), ((76201/100000),1), ((66561/500000),(150883/500000)), ((174933/1000000),(52751/125000)), ((112013/125000),1)]
def cutGroup8 : List Cut := [⟨25,5,false,(43343/50000)⟩, ⟨26,12,true,(174933/1000000)⟩, ⟨27,1,true,(174933/1000000)⟩, ⟨28,9,true,(8511/15625)⟩, ⟨29,1,false,(107087/250000)⟩, ⟨30,0,true,(21353/62500)⟩, ⟨30,7,false,(232819/500000)⟩, ⟨0,1,true,(177071/1000000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((21353/62500),(29067/62500)), ((177071/1000000),(107087/250000)), ((606951/1000000),(873259/1000000)), ((531397/1000000),(43343/50000)), ((141963/250000),(873259/1000000)), ((185859/250000),(43343/50000)), ((267747/1000000),(107087/250000)), ((21353/62500),(232819/500000)), ((505341/1000000),(780433/1000000)), ((8511/15625),(774311/1000000)), ((76201/100000),1), ((8349/62500),(300827/1000000)), ((177071/1000000),(209847/500000)), ((112013/125000),1)]
def cutGroup9 : List Cut := [⟨1,3,true,(531397/1000000)⟩, ⟨2,11,false,(300827/1000000)⟩, ⟨3,0,false,(29067/62500)⟩, ⟨3,5,true,(185859/250000)⟩, ⟨4,12,true,(177071/1000000)⟩, ⟨5,11,true,(8349/62500)⟩, ⟨7,12,false,(209847/500000)⟩, ⟨8,4,true,(141963/250000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((21353/62500),(29067/62500)), ((177071/1000000),(107087/250000)), ((619283/1000000),(218293/250000)), ((531397/1000000),(43343/50000)), ((141963/250000),(873259/1000000)), ((185859/250000),(54151/62500)), ((267747/1000000),(210761/500000)), ((5421/15625),(232819/500000)), ((505341/1000000),(780433/1000000)), ((8511/15625),(773763/1000000)), ((193701/250000),1), ((8349/62500),(300827/1000000)), ((177071/1000000),(209847/500000)), ((901957/1000000),1)]
def cutGroup10 : List Cut := [⟨9,2,false,(218293/250000)⟩, ⟨9,10,true,(193701/250000)⟩, ⟨10,5,false,(54151/62500)⟩, ⟨10,13,true,(901957/1000000)⟩, ⟨11,2,true,(619283/1000000)⟩, ⟨11,6,false,(210761/500000)⟩, ⟨14,9,false,(773763/1000000)⟩, ⟨15,7,true,(5421/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((21353/62500),(29067/62500)), ((177071/1000000),(107087/250000)), ((619283/1000000),(873093/1000000)), ((531397/1000000),(54151/62500)), ((141963/250000),(873093/1000000)), ((185859/250000),(54151/62500)), ((270071/1000000),(210761/500000)), ((5421/15625),(232819/500000)), ((101533/200000),(9753/12500)), ((8511/15625),(773763/1000000)), ((193701/250000),1), ((133601/1000000),(300827/1000000)), ((177071/1000000),(209847/500000)), ((901957/1000000),1)]
def cutGroup11 : List Cut := [⟨16,6,true,(270071/1000000)⟩, ⟨17,8,false,(9753/12500)⟩, ⟨18,8,true,(101533/200000)⟩, ⟨19,3,false,(54151/62500)⟩, ⟨20,4,false,(218293/250000)⟩, ⟨21,11,true,(133601/1000000)⟩, ⟨22,2,false,(873093/1000000)⟩, ⟨23,4,false,(873093/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def box12 : Box := [((5421/15625),(29067/62500)), ((177231/1000000),(210761/500000)), ((619283/1000000),(873093/1000000)), ((531397/1000000),(54149/62500)), ((141963/250000),(873093/1000000)), ((185859/250000),(54149/62500)), ((270071/1000000),(210761/500000)), ((5421/15625),(29067/62500)), ((101533/200000),(9753/12500)), ((11/20),(773763/1000000)), ((193701/250000),1), ((133601/1000000),(300827/1000000)), ((177231/1000000),(209847/500000)), ((901957/1000000),1)]
def cutGroup12 : List Cut := [⟨24,3,false,(54149/62500)⟩, ⟨25,5,false,(54149/62500)⟩, ⟨26,12,true,(177231/1000000)⟩, ⟨27,1,true,(177231/1000000)⟩, ⟨28,9,true,(11/20)⟩, ⟨29,1,false,(210761/500000)⟩, ⟨30,0,true,(5421/15625)⟩, ⟨30,7,false,(29067/62500)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some box12 := by
  decide +kernel

def cutGroup13 : List Cut := [⟨31,4,true,(569629/1000000)⟩]
theorem cutCheck13 : refineBox coordinateFactors box12 cutGroup13 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hQRS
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
  exact coordinate_bounds p hbox hs hstate49


end Stage0

namespace Stage1

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-18043452719/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 6 true
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((68312593837/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-100315303091/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-149183992037/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-92235462971/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb5 := (Bracket.fact (0,7,9) true) :: tb4
  have ht5 : AllHold (SFact.Holds W) tb5 :=
    List.forall_mem_cons.mpr ⟨hf4,ht4⟩
  have hf5 : SFact.Holds W (Bracket.fact (2,1,7) false) := by
    apply Bracket.fact_intro (2,1,7) false
    have hl := p.domain.abs_clearance (a := 2) (b := 1) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-73969726837/250000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-957570861/7812500000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-43196520107/500000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-78702681851/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-5458384841/31250000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((27214089467/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb11 := (Bracket.fact (3,6,9) false) :: tb10
  have ht11 : AllHold (SFact.Holds W) tb11 :=
    List.forall_mem_cons.mpr ⟨hf10,ht10⟩
  have hf11 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-94492448321/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb12 := (Bracket.fact (4,1,6) true) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,6,9) false) := by
    apply Bracket.fact_intro (4,6,9) false
    have hl := p.domain.abs_clearance (a := 4) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-25284960313/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb13 := (Bracket.fact (4,6,9) false) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (5,6,8) true) := by
    apply Bracket.fact_intro (5,6,8) true
    have hl := p.domain.abs_clearance (a := 5) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-213306267911/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((20690664107/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,6,8) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((5854101119/200000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,7,8) false) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-73368224509/1000000000000))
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

def seeds : List Endpoint := [⟨579, false, (3131379/10000000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨138, false, (516144164369/1000000000000)⟩, ⟨349, false, (5966435781/7812500000)⟩, ⟨259, false, (347931/500000)⟩, ⟨258, false, (385172117401/500000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨245, false, (307124939997/500000000000)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨234, false, (18840115719/31250000000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨48, false, (732783/1000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨45, false, (547986222063/1000000000000)⟩, ⟨37, false, (643352267727/1000000000000)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨35, false, (873093/1000000)⟩, ⟨34, false, (25482959313/31250000000)⟩, ⟨12, false, (1368471173/6250000000)⟩, ⟨24, false, (9909903701/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨179, true, (93/1000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (425683879617/1000000000000)⟩, ⟨156, true, (227854703/1000000000)⟩, ⟨489, true, (279/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (175579856863/1000000000000)⟩, ⟨137, true, (10225011103/62500000000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨345, true, (126907/1000000)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (58619224941/125000000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨237, true, (2175371/20000000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨18, true, (279/1000)⟩, ⟨17, true, (7065783003/50000000000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (461172607199/1000000000000)⟩, ⟨29, true, (159854741067/1000000000000)⟩, ⟨28, true, (17888483093/100000000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (4896423933/15625000000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,7,9) false (3131379/10000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 7 9 false
              [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12])] ((3131379/10000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,8,9) false (633000924863/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 4 8 9 false
              [(-1,[10, 13]), (1,[3, 10]), (1,[13]), (1,[11, 12]), (-1,[11]), (-1,[3, 12])] ((633000924863/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,8) false (516144164369/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 8 false
              [(1,[2, 11]), (1,[5, 10]), (-1,[2, 5])] ((516144164369/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,9) true (5966435781/7812500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((5966435781/7812500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,9) true (347931/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 9 true
              [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1])] ((347931/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (385172117401/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((385172117401/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (822769/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((822769/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (54149/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((54149/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (307124939997/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((307124939997/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (18840115719/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((18840115719/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (347931/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((347931/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (18840115719/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((18840115719/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (6493/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((6493/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (839324279899/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((839324279899/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,1) true (5668992849/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((5668992849/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (732783/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((732783/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (6493/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((6493/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (547986222063/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((547986222063/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,7) true (643352267727/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 7 true
              [(1,[2, 9]), (-1,[0, 2]), (1,[0, 8])] ((643352267727/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (5668992849/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((5668992849/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (873093/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((873093/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (25482959313/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((25482959313/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,1) true (1368471173/6250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 1 true
              [(1,[1, 5]), (-1,[0, 1])] ((1368471173/6250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (9909903701/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((9909903701/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (425683879617/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-425683879617/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (227854703/1000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-227854703/1000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,8,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,1,9) false (175579856863/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 9 true
              [(-1,[2, 13]), (-1,[5, 12]), (1,[2, 5])] ((-175579856863/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,1,7) false (10225011103/62500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 1 7 true
              [(-1,[2, 9]), (-1,[5, 8]), (1,[2, 5])] ((-10225011103/62500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (18008236527/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-18008236527/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,1) true (558306233373/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-558306233373/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (126907/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-126907/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (159854741067/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-159854741067/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (58619224941/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-58619224941/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,3,7) true (2175371/20000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 2 3 7 false
              [(-1,[2, 9]), (1,[1, 9])] ((-2175371/20000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,1,7) false (7065783003/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 1 7 true
              [(-1,[5, 8]), (1,[0, 8])] ((-7065783003/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (461172607199/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-461172607199/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (159854741067/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-159854741067/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (17888483093/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-17888483093/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (4896423933/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-4896423933/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,4) true (379634789643/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage0.terminalBox 0 2 4 false
              [(-1,[1, 3]), (1,[0, 1]), (-1,[0])] ((-379634789643/1000000000000))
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
def rel : Relation := Relation.fan (2,3,5) 7
def clause : Clause := [[(1,[235]), (-1,[237]), (-1,[357]), (-1,[257])]]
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
def rel : Relation := Relation.plucker ⟨2,4,1,6,9⟩
def clause : Clause := [[(-1,[124, 269]), (-1,[246, 129]), (1,[249, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨3,0,2,5,8⟩
def clause : Clause := [[(-1,[23, 358]), (-1,[35, 238]), (1,[38, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨3,0,4,5,8⟩
def clause : Clause := [[(1,[34, 358]), (-1,[35, 348]), (-1,[38, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,0,2,1,7⟩
def clause : Clause := [[(-1,[24, 147]), (1,[14, 247]), (-1,[47, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,0,2,1,9⟩
def clause : Clause := [[(-1,[24, 149]), (-1,[14, 249]), (1,[49, 124])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨4,2,3,8,9⟩
def clause : Clause := [[(-1,[234, 489]), (1,[248, 349]), (-1,[249, 348])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(1,[124, 479]), (-1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(-1,[47, 178]), (1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 4 2 3 5 7
def clause : Clause := [[(-1,[235, 47]), (-1,[357, 24]), (-1,[257, 34]), (1,[237, 45])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(-1,[267, 49]), (1,[679, 24]), (-1,[279, 46]), (-1,[269, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 0 4 3 5 6 7
def clause : Clause := [[(-1,[356, 47]), (-1,[567, 34]), (1,[367, 45]), (-1,[357, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [[(-1,[123, 68]), (-1,[136, 28]), (-1,[126, 38]), (1,[236, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 4 1 7 8 9
def clause : Clause := [[(1,[178, 249]), (-1,[789, 124]), (-1,[189, 247]), (-1,[179, 248])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 2 5 0 4 1 7
def clause : Clause := [[(-1,[14, 257]), (-1,[147, 25]), (1,[17, 245]), (-1,[47, 125])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 2 5 4 1 6 7
def clause : Clause := [[(-1,[146, 257]), (1,[167, 245]), (-1,[467, 125]), (-1,[147, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 2 6 0 4 1 7
def clause : Clause := [[(-1,[14, 267]), (-1,[147, 26]), (1,[17, 246]), (-1,[47, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 8
def clause : Clause := [[(-1,[35, 789]), (-1,[358, 79]), (1,[58, 379]), (-1,[38, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (8,7,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (4,1,6) 7
def clause : Clause := [[(1,[146]), (-1,[147]), (-1,[167]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,1,8) 7
def clause : Clause := [[(1,[148]), (-1,[147]), (-1,[178]), (-1,[478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨4,0,1,7,8⟩
def clause : Clause := [[(1,[14, 478]), (-1,[47, 148]), (-1,[48, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (1,[279]), (-1,[259]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C65

namespace C66
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (4,5,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel true (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel false (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (8,7,9,1,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel false (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,5,9,1,0) true (by decide +kernel) (by decide +kernel),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [75, 71, 36], ⟨14, true, (65463/200000)⟩⟩, ⟨.polynomial 0, [17, 76, 37], ⟨17, false, (1042/3125)⟩⟩, ⟨.polynomial 1, [66, 59, 48], ⟨235, true, (18423/62500)⟩⟩, ⟨.polynomial 2, [80, 70, 79, 76, 18], ⟨56, true, (61743/500000)⟩⟩, ⟨.polynomial 3, [66, 57, 64, 62, 8], ⟨246, true, (65019/500000)⟩⟩, ⟨.polynomial 4, [66, 58, 0, 60, 11], ⟨126, true, (103709/1000000)⟩⟩, ⟨.polynomial 5, [94, 51, 85, 69, 16], ⟨38, true, (5259/50000)⟩⟩, ⟨.polynomial 6, [86, 56, 0, 58, 28], ⟨358, true, (95517/1000000)⟩⟩]
def state0 : List Endpoint := [⟨358, true, (95517/1000000)⟩, ⟨38, true, (5259/50000)⟩, ⟨126, true, (103709/1000000)⟩, ⟨246, true, (65019/500000)⟩, ⟨56, true, (61743/500000)⟩, ⟨235, true, (18423/62500)⟩, ⟨17, false, (1042/3125)⟩, ⟨14, true, (65463/200000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [73, 57, 71, 58, 10], ⟨234, true, (150867/1000000)⟩⟩, ⟨.polynomial 7, [74, 58, 72, 59, 20], ⟨138, true, (129161/1000000)⟩⟩, ⟨.polynomial 8, [97, 46, 85, 71, 26], ⟨247, true, (96111/500000)⟩⟩, ⟨.polynomial 9, [98, 46, 10, 71, 18], ⟨49, true, (15147/50000)⟩⟩, ⟨.polynomial 10, [3, 45, 72, 61, 15], ⟨248, true, (139627/1000000)⟩⟩, ⟨.polynomial 11, [2, 48, 73, 49, 20], ⟨479, true, (95129/1000000)⟩⟩, ⟨.polynomial 12, [100, 60, 93, 71, 24], ⟨57, true, (16829/125000)⟩⟩, ⟨.polynomial 13, [85, 45, 84, 46, 29], ⟨189, true, (18063/125000)⟩⟩]
def state1 : List Endpoint := [⟨189, true, (18063/125000)⟩, ⟨57, true, (16829/125000)⟩, ⟨479, true, (95129/1000000)⟩, ⟨248, true, (139627/1000000)⟩, ⟨49, true, (15147/50000)⟩, ⟨247, true, (96111/500000)⟩, ⟨138, true, (129161/1000000)⟩, ⟨234, true, (150867/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [91, 42, 82, 52, 14], ⟨478, true, (51877/500000)⟩⟩, ⟨.polynomial 15, [99, 9, 90, 80, 22], ⟨38, true, (105963/1000000)⟩⟩, ⟨.polynomial 16, [0, 57, 91, 67, 33], ⟨358, true, (50763/500000)⟩⟩, ⟨.polynomial 17, [79, 49, 74, 57, 23], ⟨149, true, (22823/200000)⟩⟩, ⟨.polynomial 18, [17, 95, 66, 107, 77, 100, 37], ⟨237, true, (192721/1000000)⟩⟩, ⟨.polynomial 19, [75, 9, 73, 97, 74, 96, 44], ⟨679, true, (12371/125000)⟩⟩, ⟨.polynomial 20, [69, 97, 51, 102, 68, 98, 39], ⟨367, true, (141399/1000000)⟩⟩, ⟨.polynomial 21, [88, 90, 67, 105, 17, 5, 35], ⟨236, true, (20627/200000)⟩⟩]
def state2 : List Endpoint := [⟨236, true, (20627/200000)⟩, ⟨367, true, (141399/1000000)⟩, ⟨679, true, (12371/125000)⟩, ⟨237, true, (192721/1000000)⟩, ⟨149, true, (22823/200000)⟩, ⟨358, true, (50763/500000)⟩, ⟨38, true, (105963/1000000)⟩, ⟨478, true, (51877/500000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [48, 85, 8, 13, 49, 11, 30], ⟨178, true, (127987/1000000)⟩⟩, ⟨.polynomial 23, [24, 82, 61, 111, 100, 84, 33], ⟨17, true, (42001/250000)⟩⟩, ⟨.polynomial 24, [63, 83, 60, 85, 62, 84, 34], ⟨167, true, (127323/1000000)⟩⟩, ⟨.polynomial 25, [26, 81, 63, 111, 102, 21, 25], ⟨246, true, (29231/200000)⟩⟩, ⟨.polynomial 26, [104, 18, 95, 78, 102, 72, 47], ⟨468, true, (99093/500000)⟩⟩, ⟨.polynomial 27, [97, 19, 95, 73, 96, 72, 48], ⟨678, true, (58623/500000)⟩⟩, ⟨.polynomial 28, [88, 72, 83, 78, 86, 74, 39], ⟨569, true, (19877/125000)⟩⟩, ⟨.polynomial 29, [114, 11, 83, 30, 112, 67, 38], ⟨79, true, (9957/62500)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (9957/62500)⟩, ⟨569, true, (19877/125000)⟩, ⟨678, true, (58623/500000)⟩, ⟨468, true, (99093/500000)⟩, ⟨246, true, (29231/200000)⟩, ⟨167, true, (127323/1000000)⟩, ⟨17, true, (42001/250000)⟩, ⟨178, true, (127987/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def kept4 : List Endpoint := [⟨79, true, (9957/62500)⟩, ⟨569, true, (19877/125000)⟩, ⟨678, true, (58623/500000)⟩, ⟨468, true, (99093/500000)⟩, ⟨246, true, (29231/200000)⟩, ⟨167, true, (127323/1000000)⟩, ⟨17, true, (42001/250000)⟩, ⟨178, true, (127987/1000000)⟩, ⟨236, true, (20627/200000)⟩, ⟨367, true, (141399/1000000)⟩, ⟨679, true, (12371/125000)⟩, ⟨237, true, (192721/1000000)⟩, ⟨149, true, (22823/200000)⟩, ⟨358, true, (50763/500000)⟩, ⟨38, true, (105963/1000000)⟩, ⟨478, true, (51877/500000)⟩, ⟨57, true, (16829/125000)⟩, ⟨479, true, (95129/1000000)⟩, ⟨247, true, (96111/500000)⟩, ⟨138, true, (129161/1000000)⟩, ⟨126, true, (103709/1000000)⟩, ⟨56, true, (61743/500000)⟩, ⟨579, false, (3131379/10000000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨258, false, (385172117401/500000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨234, false, (18840115719/31250000000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨48, false, (732783/1000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨45, false, (547986222063/1000000000000)⟩, ⟨37, false, (643352267727/1000000000000)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨35, false, (873093/1000000)⟩, ⟨12, false, (1368471173/6250000000)⟩, ⟨24, false, (9909903701/15625000000)⟩, ⟨789, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (227854703/1000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨139, true, (175579856863/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (461172607199/1000000000000)⟩, ⟨29, true, (159854741067/1000000000000)⟩, ⟨28, true, (17888483093/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked4 : references state3 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 22, 26, 28, 32, 33, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 59, 60, 61, 62, 64, 66, 68, 70, 71, 72, 73, 74, 76, 78, 80, 81, 82, 85, 86, 87, 89, 90, 92, 93, 95, 99, 100, 101, 104, 105, 107, 108, 110, 111, 112, 113, 114, 116, 117, 119, 120] = some kept4 := by decide +kernel

def steps4 : List Step := [⟨.polynomial 30, [13, 70, 71, 54, 14, 46, 38], ⟨168, true, (112391/1000000)⟩⟩, ⟨.polynomial 31, [76, 42, 14, 1, 15, 43, 32], ⟨379, true, (107909/1000000)⟩⟩, ⟨.polynomial 32, [76, 70, 11], ⟨37, true, (327399/1000000)⟩⟩, ⟨.polynomial 33, [75, 19, 54], ⟨45, true, (40079/125000)⟩⟩, ⟨.polynomial 34, [76, 10, 52], ⟨14, true, (88501/250000)⟩⟩, ⟨.polynomial 35, [78, 72, 8], ⟨48, true, (192093/500000)⟩⟩, ⟨.polynomial 36, [74, 73, 8], ⟨78, true, (151623/500000)⟩⟩, ⟨.polynomial 37, [18, 69, 62], ⟨235, true, (378721/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (378721/1000000)⟩, ⟨78, true, (151623/500000)⟩, ⟨48, true, (192093/500000)⟩, ⟨14, true, (88501/250000)⟩, ⟨45, true, (40079/125000)⟩, ⟨37, true, (327399/1000000)⟩, ⟨379, true, (107909/1000000)⟩, ⟨168, true, (112391/1000000)⟩] ++ kept4
theorem checked4 : replayWithCorners facts clauses kept4 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 38, [16, 28, 62], ⟨123, true, (74961/250000)⟩⟩, ⟨.polynomial 39, [72, 68, 10], ⟨259, true, (43127/125000)⟩⟩, ⟨.polynomial 40, [30, 70, 15], ⟨127, true, (5063/15625)⟩⟩, ⟨.polynomial 41, [71, 70, 21], ⟨279, true, (35621/125000)⟩⟩, ⟨.polynomial 42, [67, 21, 56], ⟨356, true, (327399/1000000)⟩⟩, ⟨.polynomial 43, [61, 60, 18], ⟨146, true, (313323/1000000)⟩⟩, ⟨.polynomial 44, [62, 29, 21], ⟨148, true, (324741/1000000)⟩⟩, ⟨.polynomial 45, [62, 32, 25], ⟨469, true, (287097/1000000)⟩⟩]
def state5 : List Endpoint := [⟨469, true, (287097/1000000)⟩, ⟨148, true, (324741/1000000)⟩, ⟨146, true, (313323/1000000)⟩, ⟨356, true, (327399/1000000)⟩, ⟨279, true, (35621/125000)⟩, ⟨127, true, (5063/15625)⟩, ⟨259, true, (43127/125000)⟩, ⟨123, true, (74961/250000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 46, [60, 59, 18], ⟨568, true, (151623/500000)⟩⟩, ⟨.polynomial 47, [10, 47], ⟨178, true, (149269/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [56, 5, 39, 92, 12, 75, 68], ⟨468, true, (202191/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 1,9, true⟩, [57, 74, 35, 16, 88, 72, 64], ⟨179, true, (105733/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [57, 74, 90, 94, 13, 72, 2], ⟨678, true, (36913/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [57, 30, 89, 95, 90, 74, 1], ⟨169, true, (106777/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,2, true⟩, [56, 70, 28, 94, 62, 61], ⟨27, false, (446331/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,8, true⟩, [57, 71, 29, 95, 56, 53], ⟨78, false, (56339/100000)⟩⟩]
def state6 : List Endpoint := [⟨78, false, (56339/100000)⟩, ⟨27, false, (446331/1000000)⟩, ⟨169, true, (106777/1000000)⟩, ⟨678, true, (36913/250000)⟩, ⟨179, true, (105733/1000000)⟩, ⟨468, true, (202191/1000000)⟩, ⟨178, true, (149269/1000000)⟩, ⟨568, true, (151623/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [58, 72, 30, 96, 104, 50], ⟨127, false, (539501/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [59, 73, 31, 97, 102, 50, 86], ⟨279, false, (235457/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [60, 74, 32, 98, 40, 83, 45], ⟨378, true, (20359/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [61, 75, 33, 99, 21, 12], ⟨478, true, (5077/40000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [61, 9, 95, 101, 24, 99], ⟨56, true, (12877/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [60, 12, 96, 0, 104, 43], ⟨36, true, (46577/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 73, 23, 46, 112, 22, 96], ⟨237, true, (19623/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 30, 98, 101, 113, 22, 97], ⟨236, true, (130033/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (130033/1000000)⟩, ⟨237, true, (19623/100000)⟩, ⟨36, true, (46577/500000)⟩, ⟨56, true, (12877/100000)⟩, ⟨478, true, (5077/40000)⟩, ⟨378, true, (20359/200000)⟩, ⟨279, false, (235457/500000)⟩, ⟨127, false, (539501/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def kept8 : List Endpoint := [⟨236, true, (130033/1000000)⟩, ⟨237, true, (19623/100000)⟩, ⟨36, true, (46577/500000)⟩, ⟨478, true, (5077/40000)⟩, ⟨378, true, (20359/200000)⟩, ⟨279, false, (235457/500000)⟩, ⟨127, false, (539501/1000000)⟩, ⟨78, false, (56339/100000)⟩, ⟨27, false, (446331/1000000)⟩, ⟨169, true, (106777/1000000)⟩, ⟨678, true, (36913/250000)⟩, ⟨468, true, (202191/1000000)⟩, ⟨178, true, (149269/1000000)⟩, ⟨469, true, (287097/1000000)⟩, ⟨146, true, (313323/1000000)⟩, ⟨279, true, (35621/125000)⟩, ⟨127, true, (5063/15625)⟩, ⟨259, true, (43127/125000)⟩, ⟨14, true, (88501/250000)⟩, ⟨379, true, (107909/1000000)⟩, ⟨168, true, (112391/1000000)⟩, ⟨246, true, (29231/200000)⟩, ⟨149, true, (22823/200000)⟩, ⟨358, true, (50763/500000)⟩, ⟨38, true, (105963/1000000)⟩, ⟨57, true, (16829/125000)⟩, ⟨247, true, (96111/500000)⟩, ⟨126, true, (103709/1000000)⟩, ⟨579, false, (3131379/10000000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨258, false, (385172117401/500000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨234, false, (18840115719/31250000000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨48, false, (732783/1000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨45, false, (547986222063/1000000000000)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨35, false, (873093/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (227854703/1000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨139, true, (175579856863/1000000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (461172607199/1000000000000)⟩, ⟨28, true, (17888483093/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked8 : references state7 [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 21, 22, 27, 30, 31, 36, 44, 45, 46, 48, 50, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 69, 70, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 107, 108, 110, 111, 112, 113, 114] = some kept8 := by decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [7, 10, 68, 69, 25, 71], ⟨56, true, (8549/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [35, 57, 64, 2, 63, 55, 48], ⟨179, true, (112971/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [35, 57, 29, 2, 17, 21, 0], ⟨679, true, (136313/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [35, 17, 30, 24, 20, 54, 50], ⟨569, true, (9207/50000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [36, 54, 20, 30, 69, 26], ⟨479, true, (49907/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [37, 55, 21, 31, 22, 56, 52], ⟨579, true, (30013/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [37, 19, 66, 27, 84, 24, 76], ⟨16, true, (61251/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [38, 20, 67, 28, 73, 69], ⟨126, true, (106841/1000000)⟩⟩]
def state8 : List Endpoint := [⟨126, true, (106841/1000000)⟩, ⟨16, true, (61251/500000)⟩, ⟨579, true, (30013/250000)⟩, ⟨479, true, (49907/500000)⟩, ⟨569, true, (9207/50000)⟩, ⟨679, true, (136313/1000000)⟩, ⟨179, true, (112971/1000000)⟩, ⟨56, true, (8549/62500)⟩] ++ kept8
theorem checked8 : replayWithCorners facts clauses kept8 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 3, 23, 34, 86, 26, 78], ⟨17, true, (183399/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [14, 6, 69, 70, 35, 74], ⟨246, true, (87509/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [39, 54, 5, 13, 24, 30, 19], ⟨167, true, (138007/1000000)⟩⟩, ⟨.polynomial 48, [88, 10, 75], ⟨25, true, (10087/31250)⟩⟩, ⟨.polynomial 49, [14, 5, 67], ⟨13, true, (19291/62500)⟩⟩, ⟨.polynomial 0, [85, 4, 63], ⟨14, true, (369399/1000000)⟩⟩, ⟨.polynomial 50, [87, 82, 25], ⟨48, true, (388191/1000000)⟩⟩, ⟨.polynomial 51, [84, 83, 25], ⟨78, true, (83413/250000)⟩⟩]
def state9 : List Endpoint := [⟨78, true, (83413/250000)⟩, ⟨48, true, (388191/1000000)⟩, ⟨14, true, (369399/1000000)⟩, ⟨13, true, (19291/62500)⟩, ⟨25, true, (10087/31250)⟩, ⟨167, true, (138007/1000000)⟩, ⟨246, true, (87509/500000)⟩, ⟨17, true, (183399/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 1, [17, 79, 72], ⟨235, true, (38223/100000)⟩⟩, ⟨.polynomial 52, [17, 9, 72], ⟨123, true, (164937/500000)⟩⟩, ⟨.polynomial 53, [82, 78, 14], ⟨259, true, (18507/50000)⟩⟩, ⟨.polynomial 54, [80, 79, 16], ⟨279, true, (322313/1000000)⟩⟩, ⟨.polynomial 55, [70, 69, 9], ⟨146, true, (324007/1000000)⟩⟩, ⟨.polynomial 56, [71, 24, 33], ⟨148, true, (184597/500000)⟩⟩, ⟨.polynomial 57, [71, 17, 19], ⟨469, true, (329127/1000000)⟩⟩, ⟨.polynomial 58, [69, 68, 33], ⟨568, true, (83413/250000)⟩⟩]
def state10 : List Endpoint := [⟨568, true, (83413/250000)⟩, ⟨469, true, (329127/1000000)⟩, ⟨148, true, (184597/500000)⟩, ⟨146, true, (324007/1000000)⟩, ⟨279, true, (322313/1000000)⟩, ⟨259, true, (18507/50000)⟩, ⟨123, true, (164937/500000)⟩, ⟨235, true, (38223/100000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [98, 92, 48, 23, 61], ⟨36, true, (47083/500000)⟩⟩, ⟨.polynomial 4, [91, 85, 15, 87, 56], ⟨126, true, (1757/15625)⟩⟩, ⟨.polynomial 7, [8, 84, 93, 85, 61], ⟨138, true, (137009/1000000)⟩⟩, ⟨.polynomial 60, [99, 5, 12, 77, 67], ⟨478, true, (135601/1000000)⟩⟩, ⟨.polynomial 12, [16, 84, 102, 91, 62], ⟨57, true, (13589/100000)⟩⟩, ⟨.polynomial 61, [16, 76, 99, 86, 67], ⟨139, true, (22683/125000)⟩⟩, ⟨.polynomial 15, [106, 53, 101, 97, 60], ⟨38, true, (107359/1000000)⟩⟩, ⟨.polynomial 16, [0, 83, 102, 89, 70], ⟨358, true, (101703/1000000)⟩⟩]
def state11 : List Endpoint := [⟨358, true, (101703/1000000)⟩, ⟨38, true, (107359/1000000)⟩, ⟨139, true, (22683/125000)⟩, ⟨57, true, (13589/100000)⟩, ⟨478, true, (135601/1000000)⟩, ⟨138, true, (137009/1000000)⟩, ⟨126, true, (1757/15625)⟩, ⟨36, true, (47083/500000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 18, [15, 104, 88, 111, 95, 107, 73], ⟨237, true, (51891/250000)⟩⟩, ⟨.polynomial 26, [106, 6, 101, 92, 18, 88, 75], ⟨468, true, (111093/500000)⟩⟩, ⟨.polynomial 30, [2, 27, 105, 89, 3, 82, 77], ⟨168, true, (116211/1000000)⟩⟩, ⟨.polynomial 62, [114, 33, 21, 15, 113, 30, 67], ⟨79, true, (4941/25000)⟩⟩, ⟨.polynomial 31, [110, 80, 4, 0, 5, 30, 73], ⟨379, true, (58101/500000)⟩⟩, ⟨.polynomial 35, [110, 105, 3], ⟨48, true, (204093/500000)⟩⟩, ⟨.polynomial 37, [5, 101, 94], ⟨235, true, (98391/250000)⟩⟩, ⟨.polynomial 38, [39, 13, 94], ⟨123, true, (335481/1000000)⟩⟩]
def state12 : List Endpoint := [⟨123, true, (335481/1000000)⟩, ⟨235, true, (98391/250000)⟩, ⟨48, true, (204093/500000)⟩, ⟨379, true, (58101/500000)⟩, ⟨79, true, (4941/25000)⟩, ⟨168, true, (116211/1000000)⟩, ⟨468, true, (111093/500000)⟩, ⟨237, true, (51891/250000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def kept13 : List Endpoint := [⟨123, true, (335481/1000000)⟩, ⟨235, true, (98391/250000)⟩, ⟨48, true, (204093/500000)⟩, ⟨379, true, (58101/500000)⟩, ⟨168, true, (116211/1000000)⟩, ⟨358, true, (101703/1000000)⟩, ⟨38, true, (107359/1000000)⟩, ⟨139, true, (22683/125000)⟩, ⟨57, true, (13589/100000)⟩, ⟨478, true, (135601/1000000)⟩, ⟨138, true, (137009/1000000)⟩, ⟨126, true, (1757/15625)⟩, ⟨36, true, (47083/500000)⟩, ⟨568, true, (83413/250000)⟩, ⟨469, true, (329127/1000000)⟩, ⟨146, true, (324007/1000000)⟩, ⟨279, true, (322313/1000000)⟩, ⟨259, true, (18507/50000)⟩, ⟨78, true, (83413/250000)⟩, ⟨14, true, (369399/1000000)⟩, ⟨167, true, (138007/1000000)⟩, ⟨246, true, (87509/500000)⟩, ⟨17, true, (183399/1000000)⟩, ⟨16, true, (61251/500000)⟩, ⟨479, true, (49907/500000)⟩, ⟨179, true, (112971/1000000)⟩, ⟨56, true, (8549/62500)⟩, ⟨378, true, (20359/200000)⟩, ⟨279, false, (235457/500000)⟩, ⟨127, false, (539501/1000000)⟩, ⟨78, false, (56339/100000)⟩, ⟨27, false, (446331/1000000)⟩, ⟨178, true, (149269/1000000)⟩, ⟨247, true, (96111/500000)⟩, ⟨579, false, (3131379/10000000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨258, false, (385172117401/500000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨234, false, (18840115719/31250000000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨48, false, (732783/1000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨45, false, (547986222063/1000000000000)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨35, false, (873093/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (227854703/1000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (17888483093/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked13 : references state12 [0, 1, 2, 3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 24, 26, 29, 30, 31, 33, 35, 38, 39, 44, 45, 46, 47, 48, 52, 66, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120] = some kept13 := by decide +kernel

def steps13 : List Step := [⟨.polynomial 63, [68, 28, 34], ⟨259, false, (172763/250000)⟩⟩, ⟨.polynomial 40, [12, 67, 21], ⟨127, true, (68691/200000)⟩⟩, ⟨.polynomial 44, [58, 11, 34], ⟨148, true, (37787/100000)⟩⟩, ⟨.polynomial 47, [21, 45], ⟨178, true, (41059/250000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [35, 70, 77, 84, 78, 71, 29], ⟨169, true, (111091/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [53, 65, 28, 17, 23, 32, 1], ⟨678, true, (32461/200000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [52, 62, 28, 82, 12, 69, 16], ⟨378, true, (2069/20000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [53, 63, 29, 83, 9, 4], ⟨478, true, (70367/500000)⟩⟩]
def state13 : List Endpoint := [⟨478, true, (70367/500000)⟩, ⟨378, true, (2069/20000)⟩, ⟨678, true, (32461/200000)⟩, ⟨169, true, (111091/1000000)⟩, ⟨178, true, (41059/250000)⟩, ⟨148, true, (37787/100000)⟩, ⟨127, true, (68691/200000)⟩, ⟨259, false, (172763/250000)⟩] ++ kept13
theorem checked13 : replayWithCorners facts clauses kept13 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [51, 21, 80, 34, 86, 14], ⟨36, true, (94393/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [52, 60, 27, 17, 92, 10, 80], ⟨237, true, (212481/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 14, 82, 33, 93, 10, 81], ⟨236, true, (136413/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [41, 5, 83, 84, 19, 86], ⟨56, true, (136991/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [52, 73, 80, 2, 79, 19, 65], ⟨179, true, (113757/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [52, 73, 24, 2, 29, 16, 0], ⟨679, true, (9149/62500)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [52, 29, 25, 35, 31, 71, 67], ⟨569, true, (196643/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 71, 13, 48, 32, 72, 68], ⟨579, true, (30687/250000)⟩⟩]
def state14 : List Endpoint := [⟨579, true, (30687/250000)⟩, ⟨569, true, (196643/1000000)⟩, ⟨679, true, (9149/62500)⟩, ⟨179, true, (113757/1000000)⟩, ⟨56, true, (136991/1000000)⟩, ⟨236, true, (136413/1000000)⟩, ⟨237, true, (212481/1000000)⟩, ⟨36, true, (94393/1000000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 30, 81, 37, 97, 35, 90], ⟨16, true, (62121/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [54, 41, 33, 50, 98, 36, 91], ⟨17, true, (201277/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [53, 68, 42, 10, 33, 22, 13], ⟨167, true, (143179/1000000)⟩⟩, ⟨.polynomial 48, [99, 7, 88], ⟨25, true, (322991/1000000)⟩⟩, ⟨.polynomial 49, [11, 3, 80], ⟨13, true, (62327/200000)⟩⟩, ⟨.polynomial 0, [97, 3, 77], ⟨14, true, (387277/1000000)⟩⟩, ⟨.polynomial 51, [95, 94, 16], ⟨78, true, (69661/200000)⟩⟩, ⟨.polynomial 1, [13, 91, 84], ⟨235, true, (398481/1000000)⟩⟩]
def state15 : List Endpoint := [⟨235, true, (398481/1000000)⟩, ⟨78, true, (69661/200000)⟩, ⟨14, true, (387277/1000000)⟩, ⟨13, true, (62327/200000)⟩, ⟨25, true, (322991/1000000)⟩, ⟨167, true, (143179/1000000)⟩, ⟨17, true, (201277/1000000)⟩, ⟨16, true, (62121/500000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 52, [13, 35, 84], ⟨123, true, (341861/1000000)⟩⟩, ⟨.polynomial 53, [94, 90, 10], ⟨259, true, (382643/1000000)⟩⟩, ⟨.polynomial 64, [37, 92, 7], ⟨127, true, (348627/1000000)⟩⟩, ⟨.polynomial 54, [93, 92, 13], ⟨279, true, (10387/31250)⟩⟩, ⟨.polynomial 55, [84, 83, 9], ⟨146, true, (329179/1000000)⟩⟩, ⟨.polynomial 56, [85, 21, 25], ⟨148, true, (39797/100000)⟩⟩, ⟨.polynomial 57, [85, 54, 16], ⟨469, true, (169599/500000)⟩⟩, ⟨.polynomial 58, [83, 82, 25], ⟨568, true, (69661/200000)⟩⟩]
def state16 : List Endpoint := [⟨568, true, (69661/200000)⟩, ⟨469, true, (169599/500000)⟩, ⟨148, true, (39797/100000)⟩, ⟨146, true, (329179/1000000)⟩, ⟨279, true, (10387/31250)⟩, ⟨127, true, (348627/1000000)⟩, ⟨259, true, (382643/1000000)⟩, ⟨123, true, (341861/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨568, true, (69661/200000)⟩, ⟨469, true, (169599/500000)⟩, ⟨148, true, (39797/100000)⟩, ⟨146, true, (329179/1000000)⟩, ⟨279, true, (10387/31250)⟩, ⟨127, true, (348627/1000000)⟩, ⟨259, true, (382643/1000000)⟩, ⟨123, true, (341861/1000000)⟩, ⟨235, true, (398481/1000000)⟩, ⟨78, true, (69661/200000)⟩, ⟨14, true, (387277/1000000)⟩, ⟨13, true, (62327/200000)⟩, ⟨25, true, (322991/1000000)⟩, ⟨167, true, (143179/1000000)⟩, ⟨17, true, (201277/1000000)⟩, ⟨16, true, (62121/500000)⟩, ⟨579, true, (30687/250000)⟩, ⟨179, true, (113757/1000000)⟩, ⟨56, true, (136991/1000000)⟩, ⟨378, true, (2069/20000)⟩, ⟨178, true, (41059/250000)⟩, ⟨259, false, (172763/250000)⟩, ⟨48, true, (204093/500000)⟩, ⟨358, true, (101703/1000000)⟩, ⟨38, true, (107359/1000000)⟩, ⟨126, true, (1757/15625)⟩, ⟨246, true, (87509/500000)⟩, ⟨479, true, (49907/500000)⟩, ⟨127, false, (539501/1000000)⟩, ⟨78, false, (56339/100000)⟩, ⟨27, false, (446331/1000000)⟩, ⟨247, true, (96111/500000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨258, false, (385172117401/500000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨234, false, (18840115719/31250000000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨48, false, (732783/1000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨45, false, (547986222063/1000000000000)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨35, false, (873093/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (227854703/1000000000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (17888483093/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 25, 28, 31, 34, 37, 38, 43, 53, 56, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 59, [74, 68, 24, 18, 40], ⟨36, true, (4721/50000)⟩⟩, ⟨.polynomial 7, [8, 60, 68, 61, 39], ⟨138, true, (69429/500000)⟩⟩, ⟨.polynomial 60, [74, 4, 24, 54, 45], ⟨478, true, (144333/1000000)⟩⟩, ⟨.polynomial 12, [15, 60, 77, 67, 40], ⟨57, true, (135917/1000000)⟩⟩, ⟨.polynomial 61, [15, 53, 74, 62, 45], ⟨139, true, (7283/40000)⟩⟩, ⟨.polynomial 15, [80, 28, 76, 72, 38], ⟨38, true, (537/5000)⟩⟩, ⟨.polynomial 16, [0, 60, 77, 65, 48], ⟨358, true, (25427/250000)⟩⟩, ⟨.polynomial 17, [73, 56, 70, 60, 28], ⟨149, true, (114909/1000000)⟩⟩]
def state17 : List Endpoint := [⟨149, true, (114909/1000000)⟩, ⟨358, true, (25427/250000)⟩, ⟨38, true, (537/5000)⟩, ⟨139, true, (7283/40000)⟩, ⟨57, true, (135917/1000000)⟩, ⟨478, true, (144333/1000000)⟩, ⟨138, true, (69429/500000)⟩, ⟨36, true, (4721/50000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 26, [81, 6, 76, 68, 30, 64, 53], ⟨468, true, (113333/500000)⟩⟩, ⟨.polynomial 30, [2, 24, 80, 65, 3, 59, 55], ⟨168, true, (4657/40000)⟩⟩, ⟨.polynomial 62, [88, 27, 20, 14, 87, 37, 45], ⟨79, true, (209137/1000000)⟩⟩, ⟨.polynomial 31, [85, 58, 4, 0, 5, 27, 51], ⟨379, true, (117947/1000000)⟩⟩, ⟨.polynomial 35, [85, 80, 3], ⟨48, true, (206333/500000)⟩⟩, ⟨.polynomial 44, [65, 10, 33], ⟨148, true, (401569/1000000)⟩⟩, ⟨.polynomial 65, [24, 58], ⟨15, true, (7193/40000)⟩⟩, ⟨.polynomial 47, [24, 54], ⟨178, true, (171449/1000000)⟩⟩]
def state18 : List Endpoint := [⟨178, true, (171449/1000000)⟩, ⟨15, true, (7193/40000)⟩, ⟨148, true, (401569/1000000)⟩, ⟨48, true, (206333/500000)⟩, ⟨379, true, (117947/1000000)⟩, ⟨79, true, (209137/1000000)⟩, ⟨168, true, (4657/40000)⟩, ⟨468, true, (113333/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [46, 78, 85, 92, 86, 79, 33], ⟨169, true, (22251/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [62, 73, 32, 16, 26, 36, 1], ⟨678, true, (167817/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [61, 70, 32, 90, 12, 77, 16], ⟨378, true, (25947/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [62, 71, 33, 91, 6, 5], ⟨478, true, (145779/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [60, 20, 88, 38, 94, 14], ⟨36, true, (47213/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [61, 69, 30, 17, 100, 29, 88], ⟨237, true, (219769/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [61, 12, 90, 37, 101, 29, 89], ⟨236, true, (27511/200000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,5, true⟩, [52, 5, 91, 92, 19, 94], ⟨56, true, (34249/250000)⟩⟩]
def state19 : List Endpoint := [⟨56, true, (34249/250000)⟩, ⟨236, true, (27511/200000)⟩, ⟨237, true, (219769/1000000)⟩, ⟨36, true, (47213/500000)⟩, ⟨478, true, (145779/1000000)⟩, ⟨378, true, (25947/250000)⟩, ⟨678, true, (167817/1000000)⟩, ⟨169, true, (22251/200000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [61, 81, 88, 2, 87, 19, 73], ⟨179, true, (113839/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [61, 81, 50, 2, 29, 13, 0], ⟨679, true, (148317/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [61, 29, 51, 52, 32, 79, 75], ⟨569, true, (25381/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [62, 79, 32, 58, 93, 19], ⟨479, true, (9999/100000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [63, 80, 33, 59, 34, 81, 77], ⟨579, true, (124091/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [63, 30, 90, 55, 106, 39, 99], ⟨16, true, (63131/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [64, 2, 34, 61, 107, 40, 100], ⟨17, true, (105941/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [59, 44, 93, 56, 98, 29, 12], ⟨368, true, (103153/1000000)⟩⟩]
def state20 : List Endpoint := [⟨368, true, (103153/1000000)⟩, ⟨17, true, (105941/500000)⟩, ⟨16, true, (63131/500000)⟩, ⟨579, true, (124091/1000000)⟩, ⟨479, true, (9999/100000)⟩, ⟨569, true, (25381/125000)⟩, ⟨679, true, (148317/1000000)⟩, ⟨179, true, (113839/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨368, true, (103153/1000000)⟩, ⟨17, true, (105941/500000)⟩, ⟨16, true, (63131/500000)⟩, ⟨579, true, (124091/1000000)⟩, ⟨479, true, (9999/100000)⟩, ⟨569, true, (25381/125000)⟩, ⟨679, true, (148317/1000000)⟩, ⟨179, true, (113839/1000000)⟩, ⟨56, true, (34249/250000)⟩, ⟨236, true, (27511/200000)⟩, ⟨237, true, (219769/1000000)⟩, ⟨36, true, (47213/500000)⟩, ⟨478, true, (145779/1000000)⟩, ⟨378, true, (25947/250000)⟩, ⟨678, true, (167817/1000000)⟩, ⟨169, true, (22251/200000)⟩, ⟨178, true, (171449/1000000)⟩, ⟨15, true, (7193/40000)⟩, ⟨48, true, (206333/500000)⟩, ⟨168, true, (4657/40000)⟩, ⟨358, true, (25427/250000)⟩, ⟨38, true, (537/5000)⟩, ⟨146, true, (329179/1000000)⟩, ⟨126, true, (1757/15625)⟩, ⟨246, true, (87509/500000)⟩, ⟨127, false, (539501/1000000)⟩, ⟨27, false, (446331/1000000)⟩, ⟨247, true, (96111/500000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨258, false, (385172117401/500000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨234, false, (18840115719/31250000000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨45, false, (547986222063/1000000000000)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨35, false, (873093/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨28, true, (17888483093/100000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 22, 25, 26, 35, 57, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [28, 42, 4, 12, 22, 19, 15], ⟨167, true, (18011/125000)⟩⟩, ⟨.polynomial 48, [70, 9, 59], ⟨25, true, (80749/250000)⟩⟩, ⟨.polynomial 49, [13, 4, 51], ⟨13, true, (39211/125000)⟩⟩, ⟨.polynomial 0, [68, 4, 49], ⟨14, true, (198941/500000)⟩⟩, ⟨.polynomial 51, [66, 65, 18], ⟨78, true, (353817/1000000)⟩⟩, ⟨.polynomial 1, [15, 62, 55], ⟨235, true, (405769/1000000)⟩⟩, ⟨.polynomial 52, [15, 29, 55], ⟨123, true, (343003/1000000)⟩⟩, ⟨.polynomial 53, [65, 61, 12], ⟨259, true, (48631/125000)⟩⟩]
def state21 : List Endpoint := [⟨259, true, (48631/125000)⟩, ⟨123, true, (343003/1000000)⟩, ⟨235, true, (405769/1000000)⟩, ⟨78, true, (353817/1000000)⟩, ⟨14, true, (198941/500000)⟩, ⟨13, true, (39211/125000)⟩, ⟨25, true, (80749/250000)⟩, ⟨167, true, (18011/125000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 64, [31, 63, 7], ⟨127, true, (10923/31250)⟩⟩, ⟨.polynomial 54, [64, 63, 15], ⟨279, true, (334317/1000000)⟩⟩, ⟨.polynomial 55, [56, 55, 9], ⟨146, true, (41261/125000)⟩⟩, ⟨.polynomial 56, [57, 23, 27], ⟨148, true, (102557/250000)⟩⟩, ⟨.polynomial 57, [57, 16, 18], ⟨469, true, (341307/1000000)⟩⟩, ⟨.polynomial 59, [80, 74, 34, 21, 49], ⟨36, true, (94427/1000000)⟩⟩, ⟨.polynomial 7, [7, 66, 74, 67, 48], ⟨138, true, (69517/500000)⟩⟩, ⟨.polynomial 60, [80, 3, 33, 61, 53], ⟨478, true, (14733/100000)⟩⟩]
def state22 : List Endpoint := [⟨478, true, (14733/100000)⟩, ⟨138, true, (69517/500000)⟩, ⟨36, true, (94427/1000000)⟩, ⟨469, true, (341307/1000000)⟩, ⟨148, true, (102557/250000)⟩, ⟨146, true, (41261/125000)⟩, ⟨279, true, (334317/1000000)⟩, ⟨127, true, (10923/31250)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 12, [14, 66, 83, 73, 49], ⟨57, true, (67959/500000)⟩⟩, ⟨.polynomial 61, [14, 61, 80, 68, 54], ⟨139, true, (5703/31250)⟩⟩, ⟨.polynomial 15, [86, 38, 82, 78, 47], ⟨38, true, (107401/1000000)⟩⟩, ⟨.polynomial 66, [68, 83, 19, 36, 4, 27, 60], ⟨168, true, (14623/125000)⟩⟩, ⟨.polynomial 26, [86, 5, 81, 73, 38, 69, 60], ⟨468, true, (227621/1000000)⟩⟩, ⟨.polynomial 62, [92, 28, 17, 11, 91, 25, 52], ⟨79, true, (53537/250000)⟩⟩, ⟨.polynomial 31, [89, 64, 42, 0, 3, 25, 58], ⟨379, true, (59363/500000)⟩⟩, ⟨.polynomial 33, [88, 6, 71], ⟨45, true, (160959/500000)⟩⟩]
def state23 : List Endpoint := [⟨45, true, (160959/500000)⟩, ⟨379, true, (59363/500000)⟩, ⟨79, true, (53537/250000)⟩, ⟨468, true, (227621/1000000)⟩, ⟨168, true, (14623/125000)⟩, ⟨38, true, (107401/1000000)⟩, ⟨139, true, (5703/31250)⟩, ⟨57, true, (67959/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 35, [90, 85, 3], ⟨48, true, (413621/1000000)⟩⟩, ⟨.polynomial 44, [71, 9, 41], ⟨148, true, (411779/1000000)⟩⟩, ⟨.polynomial 67, [2, 64], ⟨145, true, (7923/50000)⟩⟩, ⟨.polynomial 65, [23, 66], ⟨15, true, (739/4000)⟩⟩, ⟨.polynomial 47, [23, 63], ⟨178, true, (87081/500000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [55, 84, 91, 98, 92, 85, 36], ⟨169, true, (13909/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 79, 32, 16, 25, 43, 1], ⟨678, true, (10607/62500)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [69, 77, 32, 96, 12, 83, 16], ⟨378, true, (5191/50000)⟩⟩]
def state24 : List Endpoint := [⟨378, true, (5191/50000)⟩, ⟨678, true, (10607/62500)⟩, ⟨169, true, (13909/125000)⟩, ⟨178, true, (87081/500000)⟩, ⟨15, true, (739/4000)⟩, ⟨145, true, (7923/50000)⟩, ⟨148, true, (411779/1000000)⟩, ⟨48, true, (413621/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [70, 78, 33, 97, 7, 6], ⟨478, true, (73889/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [69, 76, 28, 16, 105, 27, 93], ⟨237, true, (224847/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 14, 95, 36, 106, 27, 94], ⟨236, true, (861/6250)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [68, 85, 92, 1, 91, 17, 79], ⟨179, true, (22779/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [68, 85, 59, 1, 26, 13, 0], ⟨679, true, (74399/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [68, 26, 60, 61, 29, 84, 81], ⟨569, true, (6431/31250)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [69, 84, 29, 65, 30, 85, 82], ⟨579, true, (62389/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [69, 26, 93, 63, 109, 35, 102], ⟨16, true, (127461/1000000)⟩⟩]
def state25 : List Endpoint := [⟨16, true, (127461/1000000)⟩, ⟨579, true, (62389/500000)⟩, ⟨569, true, (6431/31250)⟩, ⟨679, true, (74399/500000)⟩, ⟨179, true, (22779/200000)⟩, ⟨236, true, (861/6250)⟩, ⟨237, true, (224847/1000000)⟩, ⟨478, true, (73889/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨16, true, (127461/1000000)⟩, ⟨579, true, (62389/500000)⟩, ⟨569, true, (6431/31250)⟩, ⟨679, true, (74399/500000)⟩, ⟨179, true, (22779/200000)⟩, ⟨236, true, (861/6250)⟩, ⟨237, true, (224847/1000000)⟩, ⟨478, true, (73889/500000)⟩, ⟨378, true, (5191/50000)⟩, ⟨678, true, (10607/62500)⟩, ⟨169, true, (13909/125000)⟩, ⟨178, true, (87081/500000)⟩, ⟨15, true, (739/4000)⟩, ⟨145, true, (7923/50000)⟩, ⟨48, true, (413621/1000000)⟩, ⟨168, true, (14623/125000)⟩, ⟨38, true, (107401/1000000)⟩, ⟨57, true, (67959/500000)⟩, ⟨138, true, (69517/500000)⟩, ⟨36, true, (94427/1000000)⟩, ⟨146, true, (41261/125000)⟩, ⟨279, true, (334317/1000000)⟩, ⟨14, true, (198941/500000)⟩, ⟨167, true, (18011/125000)⟩, ⟨479, true, (9999/100000)⟩, ⟨56, true, (34249/250000)⟩, ⟨358, true, (25427/250000)⟩, ⟨126, true, (1757/15625)⟩, ⟨246, true, (87509/500000)⟩, ⟨127, false, (539501/1000000)⟩, ⟨27, false, (446331/1000000)⟩, ⟨247, true, (96111/500000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨234, false, (18840115719/31250000000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨45, false, (547986222063/1000000000000)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨35, false, (873093/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 20, 21, 23, 25, 26, 29, 30, 36, 39, 44, 48, 60, 63, 64, 65, 66, 67, 68, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 109, 110, 111, 112] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [33, 24, 21, 31, 71, 22, 65], ⟨17, true, (216883/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [30, 24, 58, 28, 63, 19, 9], ⟨368, true, (10319/100000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [34, 47, 26, 9, 22, 17, 12], ⟨167, true, (72161/500000)⟩⟩, ⟨.polynomial 49, [22, 3, 54], ⟨13, true, (39361/125000)⟩⟩, ⟨.polynomial 0, [71, 3, 53], ⟨14, true, (402883/1000000)⟩⟩, ⟨.polynomial 51, [69, 68, 14], ⟨78, true, (5558/15625)⟩⟩, ⟨.polynomial 1, [12, 65, 58], ⟨235, true, (410847/1000000)⟩⟩, ⟨.polynomial 52, [12, 34, 58], ⟨123, true, (42901/125000)⟩⟩]
def state26 : List Endpoint := [⟨123, true, (42901/125000)⟩, ⟨235, true, (410847/1000000)⟩, ⟨78, true, (5558/15625)⟩, ⟨14, true, (402883/1000000)⟩, ⟨13, true, (39361/125000)⟩, ⟨167, true, (72161/500000)⟩, ⟨368, true, (10319/100000)⟩, ⟨17, true, (216883/1000000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 53, [68, 64, 10], ⟨259, true, (24487/62500)⟩⟩, ⟨.polynomial 64, [36, 66, 6], ⟨127, true, (34977/100000)⟩⟩, ⟨.polynomial 54, [67, 66, 13], ⟨279, true, (167399/500000)⟩⟩, ⟨.polynomial 55, [60, 59, 8], ⟨146, true, (165161/500000)⟩⟩, ⟨.polynomial 56, [61, 19, 23], ⟨148, true, (20747/50000)⟩⟩, ⟨.polynomial 57, [61, 37, 16], ⟨469, true, (85447/250000)⟩⟩, ⟨.polynomial 7, [6, 68, 76, 69, 51], ⟨138, true, (69533/500000)⟩⟩, ⟨.polynomial 60, [82, 2, 29, 64, 56], ⟨478, true, (18543/125000)⟩⟩]
def state27 : List Endpoint := [⟨478, true, (18543/125000)⟩, ⟨138, true, (69533/500000)⟩, ⟨469, true, (85447/250000)⟩, ⟨148, true, (20747/50000)⟩, ⟨146, true, (165161/500000)⟩, ⟨279, true, (167399/500000)⟩, ⟨127, true, (34977/100000)⟩, ⟨259, true, (24487/62500)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 61, [12, 63, 81, 69, 56], ⟨139, true, (91371/500000)⟩⟩, ⟨.polynomial 68, [12, 64, 82, 30, 57], ⟨149, true, (11511/100000)⟩⟩, ⟨.polynomial 66, [69, 84, 16, 30, 3, 43, 62], ⟨168, true, (117579/1000000)⟩⟩, ⟨.polynomial 26, [87, 4, 82, 74, 33, 70, 62], ⟨468, true, (227823/1000000)⟩⟩, ⟨.polynomial 62, [92, 24, 15, 9, 91, 44, 54], ⟨79, true, (108163/500000)⟩⟩, ⟨.polynomial 31, [90, 66, 47, 0, 37, 22, 60], ⟨379, true, (59539/500000)⟩⟩, ⟨.polynomial 35, [90, 85, 2], ⟨48, true, (413823/1000000)⟩⟩, ⟨.polynomial 44, [72, 7, 34], ⟨148, true, (207753/500000)⟩⟩]
def state28 : List Endpoint := [⟨148, true, (207753/500000)⟩, ⟨48, true, (413823/1000000)⟩, ⟨379, true, (59539/500000)⟩, ⟨79, true, (108163/500000)⟩, ⟨468, true, (227823/1000000)⟩, ⟨168, true, (117579/1000000)⟩, ⟨149, true, (11511/100000)⟩, ⟨139, true, (91371/500000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 65, [19, 66], ⟨15, true, (2923/15625)⟩⟩, ⟨.polynomial 47, [19, 63], ⟨178, true, (35019/200000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [56, 83, 90, 96, 91, 84, 30], ⟨169, true, (27821/250000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [70, 78, 27, 46, 21, 35, 1], ⟨678, true, (170313/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [69, 77, 27, 95, 44, 82, 13], ⟨378, true, (4153/40000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [70, 78, 28, 96, 6, 5], ⟨478, true, (74241/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [69, 76, 24, 47, 103, 23, 92], ⟨237, true, (45541/200000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 12, 94, 31, 104, 23, 93], ⟨236, true, (34449/250000)⟩⟩]
def state29 : List Endpoint := [⟨236, true, (34449/250000)⟩, ⟨237, true, (45541/200000)⟩, ⟨478, true, (74241/500000)⟩, ⟨378, true, (4153/40000)⟩, ⟨678, true, (170313/1000000)⟩, ⟨169, true, (27821/250000)⟩, ⟨178, true, (35019/200000)⟩, ⟨15, true, (2923/15625)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨236, true, (34449/250000)⟩, ⟨237, true, (45541/200000)⟩, ⟨478, true, (74241/500000)⟩, ⟨378, true, (4153/40000)⟩, ⟨678, true, (170313/1000000)⟩, ⟨169, true, (27821/250000)⟩, ⟨178, true, (35019/200000)⟩, ⟨15, true, (2923/15625)⟩, ⟨48, true, (413823/1000000)⟩, ⟨379, true, (59539/500000)⟩, ⟨168, true, (117579/1000000)⟩, ⟨149, true, (11511/100000)⟩, ⟨139, true, (91371/500000)⟩, ⟨138, true, (69533/500000)⟩, ⟨469, true, (85447/250000)⟩, ⟨146, true, (165161/500000)⟩, ⟨279, true, (167399/500000)⟩, ⟨127, true, (34977/100000)⟩, ⟨259, true, (24487/62500)⟩, ⟨14, true, (402883/1000000)⟩, ⟨167, true, (72161/500000)⟩, ⟨145, true, (7923/50000)⟩, ⟨38, true, (107401/1000000)⟩, ⟨57, true, (67959/500000)⟩, ⟨36, true, (94427/1000000)⟩, ⟨56, true, (34249/250000)⟩, ⟨358, true, (25427/250000)⟩, ⟨126, true, (1757/15625)⟩, ⟨246, true, (87509/500000)⟩, ⟨127, false, (539501/1000000)⟩, ⟨27, false, (446331/1000000)⟩, ⟨247, true, (96111/500000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨234, false, (18840115719/31250000000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨45, false, (547986222063/1000000000000)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨35, false, (873093/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 13, 14, 15, 17, 18, 20, 21, 22, 23, 27, 29, 45, 48, 49, 51, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [36, 52, 59, 1, 58, 12, 47], ⟨179, true, (14241/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [36, 52, 28, 1, 17, 10, 0], ⟨679, true, (148959/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [36, 17, 29, 30, 20, 52, 49], ⟨569, true, (103459/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [37, 52, 20, 34, 64, 14], ⟨479, true, (50017/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [38, 53, 21, 35, 22, 54, 51], ⟨579, true, (125073/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [38, 19, 61, 33, 76, 24, 70], ⟨16, true, (64013/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [39, 2, 22, 37, 77, 25, 71], ⟨17, true, (27387/125000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [36, 27, 64, 34, 69, 20, 10], ⟨368, true, (103197/1000000)⟩⟩]
def state30 : List Endpoint := [⟨368, true, (103197/1000000)⟩, ⟨17, true, (27387/125000)⟩, ⟨16, true, (64013/500000)⟩, ⟨579, true, (125073/1000000)⟩, ⟨479, true, (50017/500000)⟩, ⟨569, true, (103459/500000)⟩, ⟨679, true, (148959/1000000)⟩, ⟨179, true, (14241/125000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [40, 53, 4, 10, 23, 18, 13], ⟨167, true, (144459/1000000)⟩⟩, ⟨.polynomial 49, [33, 3, 60], ⟨13, true, (315453/1000000)⟩⟩, ⟨.polynomial 0, [77, 3, 59], ⟨14, true, (50637/125000)⟩⟩, ⟨.polynomial 51, [75, 74, 15], ⟨78, true, (356313/1000000)⟩⟩, ⟨.polynomial 1, [13, 71, 64], ⟨235, true, (82741/200000)⟩⟩, ⟨.polynomial 52, [13, 40, 64], ⟨123, true, (85811/250000)⟩⟩, ⟨.polynomial 53, [74, 70, 11], ⟨259, true, (196459/500000)⟩⟩, ⟨.polynomial 64, [42, 72, 6], ⟨127, true, (349907/1000000)⟩⟩]
def state31 : List Endpoint := [⟨127, true, (349907/1000000)⟩, ⟨259, true, (196459/500000)⟩, ⟨123, true, (85811/250000)⟩, ⟨235, true, (82741/200000)⟩, ⟨78, true, (356313/1000000)⟩, ⟨14, true, (50637/125000)⟩, ⟨13, true, (315453/1000000)⟩, ⟨167, true, (144459/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 54, [73, 72, 14], ⟨279, true, (334959/1000000)⟩⟩, ⟨.polynomial 55, [66, 65, 8], ⟨146, true, (330459/1000000)⟩⟩, ⟨.polynomial 56, [67, 20, 24], ⟨148, true, (416577/1000000)⟩⟩, ⟨.polynomial 57, [67, 15, 17], ⟨469, true, (341993/1000000)⟩⟩, ⟨.polynomial 7, [6, 74, 82, 75, 57], ⟨138, true, (139071/1000000)⟩⟩, ⟨.polynomial 60, [88, 2, 29, 70, 62], ⟨478, true, (148673/1000000)⟩⟩, ⟨.polynomial 61, [12, 69, 87, 75, 62], ⟨139, true, (182857/1000000)⟩⟩, ⟨.polynomial 68, [12, 70, 88, 44, 63], ⟨149, true, (28891/250000)⟩⟩]
def state32 : List Endpoint := [⟨149, true, (28891/250000)⟩, ⟨139, true, (182857/1000000)⟩, ⟨478, true, (148673/1000000)⟩, ⟨138, true, (139071/1000000)⟩, ⟨469, true, (341993/1000000)⟩, ⟨148, true, (416577/1000000)⟩, ⟨146, true, (330459/1000000)⟩, ⟨279, true, (334959/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 66, [75, 90, 16, 31, 3, 49, 68], ⟨168, true, (3683/31250)⟩⟩, ⟨.polynomial 26, [93, 4, 88, 80, 33, 76, 68], ⟨468, true, (45573/200000)⟩⟩, ⟨.polynomial 62, [98, 25, 15, 9, 97, 22, 60], ⟨79, true, (54319/250000)⟩⟩, ⟨.polynomial 31, [96, 72, 53, 0, 49, 22, 66], ⟨379, true, (119231/1000000)⟩⟩, ⟨.polynomial 35, [96, 91, 2], ⟨48, true, (82773/200000)⟩⟩, ⟨.polynomial 44, [78, 7, 35], ⟨148, true, (6512/15625)⟩⟩, ⟨.polynomial 65, [19, 72], ⟨15, true, (188099/1000000)⟩⟩, ⟨.polynomial 47, [19, 69], ⟨178, true, (17539/100000)⟩⟩]
def state33 : List Endpoint := [⟨178, true, (17539/100000)⟩, ⟨15, true, (188099/1000000)⟩, ⟨148, true, (6512/15625)⟩, ⟨48, true, (82773/200000)⟩, ⟨379, true, (119231/1000000)⟩, ⟨79, true, (54319/250000)⟩, ⟨468, true, (45573/200000)⟩, ⟨168, true, (3683/31250)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [62, 89, 96, 102, 97, 90, 31], ⟨169, true, (11129/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [76, 84, 27, 57, 21, 36, 1], ⟨678, true, (170501/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [75, 83, 27, 101, 56, 88, 13], ⟨378, true, (51913/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [76, 84, 28, 102, 6, 5], ⟨478, true, (29743/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [75, 82, 24, 59, 109, 23, 98], ⟨237, true, (114573/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [75, 12, 100, 31, 110, 23, 99], ⟨236, true, (137803/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [74, 90, 97, 1, 96, 15, 85], ⟨179, true, (14243/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [74, 90, 66, 1, 22, 11, 0], ⟨679, true, (149023/1000000)⟩⟩]
def state34 : List Endpoint := [⟨679, true, (149023/1000000)⟩, ⟨179, true, (14243/125000)⟩, ⟨236, true, (137803/1000000)⟩, ⟨237, true, (114573/500000)⟩, ⟨478, true, (29743/200000)⟩, ⟨378, true, (51913/500000)⟩, ⟨678, true, (170501/1000000)⟩, ⟨169, true, (11129/100000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨679, true, (149023/1000000)⟩, ⟨179, true, (14243/125000)⟩, ⟨236, true, (137803/1000000)⟩, ⟨237, true, (114573/500000)⟩, ⟨478, true, (29743/200000)⟩, ⟨378, true, (51913/500000)⟩, ⟨678, true, (170501/1000000)⟩, ⟨169, true, (11129/100000)⟩, ⟨178, true, (17539/100000)⟩, ⟨15, true, (188099/1000000)⟩, ⟨48, true, (82773/200000)⟩, ⟨168, true, (3683/31250)⟩, ⟨149, true, (28891/250000)⟩, ⟨138, true, (139071/1000000)⟩, ⟨469, true, (341993/1000000)⟩, ⟨146, true, (330459/1000000)⟩, ⟨279, true, (334959/1000000)⟩, ⟨127, true, (349907/1000000)⟩, ⟨259, true, (196459/500000)⟩, ⟨14, true, (50637/125000)⟩, ⟨167, true, (144459/1000000)⟩, ⟨145, true, (7923/50000)⟩, ⟨38, true, (107401/1000000)⟩, ⟨57, true, (67959/500000)⟩, ⟨36, true, (94427/1000000)⟩, ⟨56, true, (34249/250000)⟩, ⟨358, true, (25427/250000)⟩, ⟨126, true, (1757/15625)⟩, ⟨246, true, (87509/500000)⟩, ⟨127, false, (539501/1000000)⟩, ⟨27, false, (446331/1000000)⟩, ⟨247, true, (96111/500000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨234, false, (18840115719/31250000000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨45, false, (547986222063/1000000000000)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨35, false, (873093/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 15, 16, 19, 20, 22, 23, 24, 25, 29, 31, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [34, 15, 27, 28, 18, 50, 47], ⟨569, true, (41479/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [35, 50, 18, 32, 62, 13], ⟨479, true, (20027/200000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [36, 51, 19, 33, 20, 52, 49], ⟨579, true, (62597/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [36, 17, 59, 31, 74, 22, 68], ⟨16, true, (128277/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [37, 2, 20, 35, 75, 23, 69], ⟨17, true, (220057/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [34, 25, 62, 32, 67, 18, 10], ⟨368, true, (51599/500000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [38, 51, 4, 10, 21, 17, 13], ⟨167, true, (9033/62500)⟩⟩, ⟨.polynomial 49, [31, 3, 58], ⟨13, true, (39463/125000)⟩⟩]
def state35 : List Endpoint := [⟨13, true, (39463/125000)⟩, ⟨167, true, (9033/62500)⟩, ⟨368, true, (51599/500000)⟩, ⟨17, true, (220057/1000000)⟩, ⟨16, true, (128277/1000000)⟩, ⟨579, true, (62597/500000)⟩, ⟨479, true, (20027/200000)⟩, ⟨569, true, (41479/200000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 0, [75, 3, 57], ⟨14, true, (406057/1000000)⟩⟩, ⟨.polynomial 51, [73, 72, 15], ⟨78, true, (356501/1000000)⟩⟩, ⟨.polynomial 1, [13, 69, 62], ⟨235, true, (207573/500000)⟩⟩, ⟨.polynomial 52, [13, 38, 62], ⟨123, true, (343251/1000000)⟩⟩, ⟨.polynomial 53, [72, 68, 11], ⟨259, true, (78679/200000)⟩⟩, ⟨.polynomial 64, [40, 70, 6], ⟨127, true, (43747/125000)⟩⟩, ⟨.polynomial 54, [71, 70, 14], ⟨279, true, (335023/1000000)⟩⟩, ⟨.polynomial 55, [64, 63, 8], ⟨146, true, (10329/31250)⟩⟩]
def state36 : List Endpoint := [⟨146, true, (10329/31250)⟩, ⟨279, true, (335023/1000000)⟩, ⟨127, true, (43747/125000)⟩, ⟨259, true, (78679/200000)⟩, ⟨123, true, (343251/1000000)⟩, ⟨235, true, (207573/500000)⟩, ⟨78, true, (356501/1000000)⟩, ⟨14, true, (406057/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 56, [65, 20, 24], ⟨148, true, (83421/200000)⟩⟩, ⟨.polynomial 57, [65, 15, 17], ⟨469, true, (171079/500000)⟩⟩, ⟨.polynomial 7, [6, 72, 80, 73, 55], ⟨138, true, (2173/15625)⟩⟩, ⟨.polynomial 60, [86, 2, 29, 68, 60], ⟨478, true, (18597/125000)⟩⟩, ⟨.polynomial 61, [12, 67, 85, 73, 60], ⟨139, true, (182909/1000000)⟩⟩, ⟨.polynomial 68, [12, 68, 86, 42, 61], ⟨149, true, (115761/1000000)⟩⟩, ⟨.polynomial 66, [73, 88, 16, 31, 3, 47, 66], ⟨168, true, (117977/1000000)⟩⟩, ⟨.polynomial 26, [91, 4, 86, 78, 33, 74, 66], ⟨468, true, (113937/500000)⟩⟩]
def state37 : List Endpoint := [⟨468, true, (113937/500000)⟩, ⟨168, true, (117977/1000000)⟩, ⟨149, true, (115761/1000000)⟩, ⟨139, true, (182909/1000000)⟩, ⟨478, true, (18597/125000)⟩, ⟨138, true, (2173/15625)⟩, ⟨469, true, (171079/500000)⟩, ⟨148, true, (83421/200000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 62, [96, 25, 15, 9, 95, 22, 58], ⟨79, true, (43539/200000)⟩⟩, ⟨.polynomial 31, [94, 70, 51, 0, 47, 22, 64], ⟨379, true, (119297/1000000)⟩⟩, ⟨.polynomial 35, [94, 89, 2], ⟨48, true, (206937/500000)⟩⟩, ⟨.polynomial 44, [76, 7, 35], ⟨148, true, (208583/500000)⟩⟩, ⟨.polynomial 65, [19, 70], ⟨15, true, (94273/500000)⟩⟩, ⟨.polynomial 47, [19, 67], ⟨178, true, (175483/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [60, 87, 94, 100, 95, 88, 31], ⟨169, true, (55647/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [74, 82, 27, 55, 21, 36, 1], ⟨678, true, (170559/1000000)⟩⟩]
def state38 : List Endpoint := [⟨678, true, (170559/1000000)⟩, ⟨169, true, (55647/500000)⟩, ⟨178, true, (175483/1000000)⟩, ⟨15, true, (94273/500000)⟩, ⟨148, true, (208583/500000)⟩, ⟨48, true, (206937/500000)⟩, ⟨379, true, (119297/1000000)⟩, ⟨79, true, (43539/200000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨678, true, (170559/1000000)⟩, ⟨169, true, (55647/500000)⟩, ⟨178, true, (175483/1000000)⟩, ⟨15, true, (94273/500000)⟩, ⟨148, true, (208583/500000)⟩, ⟨48, true, (206937/500000)⟩, ⟨379, true, (119297/1000000)⟩, ⟨168, true, (117977/1000000)⟩, ⟨149, true, (115761/1000000)⟩, ⟨139, true, (182909/1000000)⟩, ⟨138, true, (2173/15625)⟩, ⟨469, true, (171079/500000)⟩, ⟨146, true, (10329/31250)⟩, ⟨279, true, (335023/1000000)⟩, ⟨127, true, (43747/125000)⟩, ⟨259, true, (78679/200000)⟩, ⟨123, true, (343251/1000000)⟩, ⟨235, true, (207573/500000)⟩, ⟨78, true, (356501/1000000)⟩, ⟨14, true, (406057/1000000)⟩, ⟨368, true, (51599/500000)⟩, ⟨17, true, (220057/1000000)⟩, ⟨16, true, (128277/1000000)⟩, ⟨145, true, (7923/50000)⟩, ⟨38, true, (107401/1000000)⟩, ⟨57, true, (67959/500000)⟩, ⟨36, true, (94427/1000000)⟩, ⟨56, true, (34249/250000)⟩, ⟨358, true, (25427/250000)⟩, ⟨126, true, (1757/15625)⟩, ⟨246, true, (87509/500000)⟩, ⟨27, false, (446331/1000000)⟩, ⟨247, true, (96111/500000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨234, false, (18840115719/31250000000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨35, false, (873093/1000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 9, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 3,8, false⟩, [42, 49, 21, 67, 24, 54, 10], ⟨378, true, (103827/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [43, 50, 22, 68, 6, 5], ⟨478, true, (37197/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [42, 48, 20, 27, 75, 19, 64], ⟨237, true, (22983/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [42, 10, 66, 25, 76, 19, 65], ⟨236, true, (34451/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [41, 56, 63, 1, 62, 13, 51], ⟨179, true, (113951/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [41, 56, 34, 1, 18, 11, 0], ⟨679, true, (2981/20000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [41, 18, 35, 36, 21, 56, 53], ⟨569, true, (207601/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [42, 56, 21, 39, 68, 15], ⟨479, true, (100179/1000000)⟩⟩]
def state39 : List Endpoint := [⟨479, true, (100179/1000000)⟩, ⟨569, true, (207601/1000000)⟩, ⟨679, true, (2981/20000)⟩, ⟨179, true, (113951/1000000)⟩, ⟨236, true, (34451/250000)⟩, ⟨237, true, (22983/100000)⟩, ⟨478, true, (37197/250000)⟩, ⟨378, true, (103827/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [43, 57, 22, 40, 23, 58, 55], ⟨579, true, (25049/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [43, 20, 65, 39, 80, 28, 74], ⟨16, true, (25677/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [44, 2, 23, 42, 81, 29, 75], ⟨17, true, (220473/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [44, 56, 3, 9, 23, 18, 12], ⟨167, true, (144561/1000000)⟩⟩, ⟨.polynomial 49, [38, 2, 63], ⟨13, true, (78953/250000)⟩⟩, ⟨.polynomial 0, [80, 2, 62], ⟨14, true, (406473/1000000)⟩⟩, ⟨.polynomial 51, [78, 77, 14], ⟨78, true, (356559/1000000)⟩⟩, ⟨.polynomial 1, [12, 74, 67], ⟨235, true, (41583/100000)⟩⟩]
def state40 : List Endpoint := [⟨235, true, (41583/100000)⟩, ⟨78, true, (356559/1000000)⟩, ⟨14, true, (406473/1000000)⟩, ⟨13, true, (78953/250000)⟩, ⟨167, true, (144561/1000000)⟩, ⟨17, true, (220473/1000000)⟩, ⟨16, true, (25677/200000)⟩, ⟨579, true, (25049/200000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 52, [12, 45, 67], ⟨123, true, (85813/250000)⟩⟩, ⟨.polynomial 53, [77, 73, 10], ⟨259, true, (393601/1000000)⟩⟩, ⟨.polynomial 64, [47, 75, 6], ⟨127, true, (350009/1000000)⟩⟩, ⟨.polynomial 54, [76, 75, 13], ⟨279, true, (6701/20000)⟩⟩, ⟨.polynomial 55, [69, 68, 8], ⟨146, true, (330561/1000000)⟩⟩, ⟨.polynomial 56, [70, 19, 23], ⟨148, true, (417271/1000000)⟩⟩, ⟨.polynomial 57, [70, 14, 16], ⟨469, true, (342229/1000000)⟩⟩, ⟨.polynomial 7, [6, 77, 85, 78, 61], ⟨138, true, (139073/1000000)⟩⟩]
def state41 : List Endpoint := [⟨138, true, (139073/1000000)⟩, ⟨469, true, (342229/1000000)⟩, ⟨148, true, (417271/1000000)⟩, ⟨146, true, (330561/1000000)⟩, ⟨279, true, (6701/20000)⟩, ⟨127, true, (350009/1000000)⟩, ⟨259, true, (393601/1000000)⟩, ⟨123, true, (85813/250000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 60, [91, 2, 29, 73, 66], ⟨478, true, (148807/1000000)⟩⟩, ⟨.polynomial 61, [12, 72, 90, 78, 66], ⟨139, true, (182931/1000000)⟩⟩, ⟨.polynomial 68, [12, 73, 91, 49, 67], ⟨149, true, (57923/500000)⟩⟩, ⟨.polynomial 66, [78, 93, 47, 30, 3, 54, 71], ⟨168, true, (11803/100000)⟩⟩, ⟨.polynomial 26, [96, 4, 91, 83, 33, 79, 71], ⟨468, true, (56969/250000)⟩⟩, ⟨.polynomial 62, [101, 24, 15, 9, 100, 21, 64], ⟨79, true, (217877/1000000)⟩⟩, ⟨.polynomial 31, [99, 75, 58, 0, 54, 21, 70], ⟨379, true, (59663/500000)⟩⟩, ⟨.polynomial 35, [99, 94, 2], ⟨48, true, (103469/250000)⟩⟩]
def state42 : List Endpoint := [⟨48, true, (103469/250000)⟩, ⟨379, true, (59663/500000)⟩, ⟨79, true, (217877/1000000)⟩, ⟨468, true, (56969/250000)⟩, ⟨168, true, (11803/100000)⟩, ⟨149, true, (57923/500000)⟩, ⟨139, true, (182931/1000000)⟩, ⟨478, true, (148807/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def kept43 : List Endpoint := [⟨48, true, (103469/250000)⟩, ⟨379, true, (59663/500000)⟩, ⟨168, true, (11803/100000)⟩, ⟨149, true, (57923/500000)⟩, ⟨139, true, (182931/1000000)⟩, ⟨478, true, (148807/1000000)⟩, ⟨138, true, (139073/1000000)⟩, ⟨469, true, (342229/1000000)⟩, ⟨146, true, (330561/1000000)⟩, ⟨279, true, (6701/20000)⟩, ⟨127, true, (350009/1000000)⟩, ⟨259, true, (393601/1000000)⟩, ⟨235, true, (41583/100000)⟩, ⟨78, true, (356559/1000000)⟩, ⟨14, true, (406473/1000000)⟩, ⟨17, true, (220473/1000000)⟩, ⟨16, true, (25677/200000)⟩, ⟨179, true, (113951/1000000)⟩, ⟨236, true, (34451/250000)⟩, ⟨378, true, (103827/1000000)⟩, ⟨178, true, (175483/1000000)⟩, ⟨145, true, (7923/50000)⟩, ⟨38, true, (107401/1000000)⟩, ⟨57, true, (67959/500000)⟩, ⟨36, true, (94427/1000000)⟩, ⟨358, true, (25427/250000)⟩, ⟨126, true, (1757/15625)⟩, ⟨246, true, (87509/500000)⟩, ⟨27, false, (446331/1000000)⟩, ⟨247, true, (96111/500000)⟩, ⟨489, false, (633000924863/1000000000000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨18, false, (6493/12500)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨15, false, (5668992849/12500000000)⟩, ⟨14, false, (6493/12500)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (18008236527/31250000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked43 : references state42 [0, 1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 17, 18, 21, 22, 27, 28, 31, 34, 55, 56, 57, 58, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105] = some kept43 := by decide +kernel

def steps43 : List Step := [⟨.polynomial 44, [44, 5, 20], ⟨148, true, (41729/100000)⟩⟩, ⟨.polynomial 47, [14, 36], ⟨178, true, (21939/125000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 1,9, true⟩, [30, 54, 61, 67, 62, 55, 19], ⟨169, true, (22259/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [42, 49, 19, 27, 16, 22, 1], ⟨678, true, (85289/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [42, 48, 19, 66, 4, 3], ⟨478, true, (148811/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [41, 46, 18, 28, 73, 17, 62], ⟨237, true, (230143/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [40, 53, 60, 0, 59, 10, 48], ⟨179, true, (113953/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [40, 53, 33, 25, 16, 8, 0], ⟨679, true, (149061/1000000)⟩⟩]
def state43 : List Endpoint := [⟨679, true, (149061/1000000)⟩, ⟨179, true, (113953/1000000)⟩, ⟨237, true, (230143/1000000)⟩, ⟨478, true, (148811/1000000)⟩, ⟨678, true, (85289/500000)⟩, ⟨169, true, (22259/200000)⟩, ⟨178, true, (21939/125000)⟩, ⟨148, true, (41729/100000)⟩] ++ kept43
theorem checked43 : replayWithCorners facts clauses kept43 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [40, 16, 34, 35, 19, 53, 50], ⟨569, true, (207691/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [41, 53, 19, 38, 65, 12], ⟨479, true, (50099/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [42, 54, 20, 39, 21, 55, 52], ⟨579, true, (125267/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [42, 18, 62, 38, 77, 25, 71], ⟨16, true, (8027/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [43, 2, 21, 41, 78, 26, 72], ⟨17, true, (220653/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,8), 7, 1,6, false⟩, [43, 53, 3, 8, 21, 15, 10], ⟨167, true, (5783/40000)⟩⟩, ⟨.polynomial 49, [38, 2, 60], ⟨13, true, (315859/1000000)⟩⟩, ⟨.polynomial 0, [77, 2, 59], ⟨14, true, (406653/1000000)⟩⟩]
def state44 : List Endpoint := [⟨14, true, (406653/1000000)⟩, ⟨13, true, (315859/1000000)⟩, ⟨167, true, (5783/40000)⟩, ⟨17, true, (220653/1000000)⟩, ⟨16, true, (8027/62500)⟩, ⟨579, true, (125267/1000000)⟩, ⟨479, true, (50099/500000)⟩, ⟨569, true, (207691/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 51, [75, 74, 12], ⟨78, true, (178289/500000)⟩⟩, ⟨.polynomial 1, [11, 71, 64], ⟨235, true, (416143/1000000)⟩⟩, ⟨.polynomial 53, [73, 69, 9], ⟨259, true, (393691/1000000)⟩⟩, ⟨.polynomial 64, [45, 71, 5], ⟨127, true, (350023/1000000)⟩⟩, ⟨.polynomial 54, [72, 71, 12], ⟨279, true, (335061/1000000)⟩⟩, ⟨.polynomial 55, [65, 64, 7], ⟨146, true, (13223/40000)⟩⟩, ⟨.polynomial 61, [7, 64, 82, 70, 59], ⟨139, true, (182941/1000000)⟩⟩, ⟨.polynomial 68, [7, 65, 83, 44, 60], ⟨149, true, (115883/1000000)⟩⟩]
def state45 : List Endpoint := [⟨149, true, (115883/1000000)⟩, ⟨139, true, (182941/1000000)⟩, ⟨146, true, (13223/40000)⟩, ⟨279, true, (335061/1000000)⟩, ⟨127, true, (350023/1000000)⟩, ⟨259, true, (393691/1000000)⟩, ⟨235, true, (416143/1000000)⟩, ⟨78, true, (178289/500000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def kept46 : List Endpoint := [⟨149, true, (115883/1000000)⟩, ⟨139, true, (182941/1000000)⟩, ⟨146, true, (13223/40000)⟩, ⟨279, true, (335061/1000000)⟩, ⟨127, true, (350023/1000000)⟩, ⟨259, true, (393691/1000000)⟩, ⟨235, true, (416143/1000000)⟩, ⟨78, true, (178289/500000)⟩, ⟨14, true, (406653/1000000)⟩, ⟨579, true, (125267/1000000)⟩, ⟨479, true, (50099/500000)⟩, ⟨179, true, (113953/1000000)⟩, ⟨48, true, (103469/250000)⟩, ⟨138, true, (139073/1000000)⟩, ⟨236, true, (34451/250000)⟩, ⟨38, true, (107401/1000000)⟩, ⟨57, true, (67959/500000)⟩, ⟨358, true, (25427/250000)⟩, ⟨126, true, (1757/15625)⟩, ⟨246, true, (87509/500000)⟩, ⟨247, true, (96111/500000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨123, false, (18840115719/31250000000)⟩, ⟨235, false, (347931/500000)⟩, ⟨58, false, (839324279899/1000000000000)⟩, ⟨13, false, (5668992849/12500000000)⟩, ⟨789, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (558306233373/1000000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (159854741067/1000000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (379634789643/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked46 : references state45 [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 17, 24, 30, 42, 46, 47, 49, 50, 51, 53, 55, 56, 57, 58, 60, 63, 64, 65, 66, 68, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 91, 92] = some kept46 := by decide +kernel

def steps46 : List Step := [⟨.polynomial 26, [47, 13, 43, 35, 12, 32, 26], ⟨468, true, (227877/1000000)⟩⟩, ⟨.polynomial 62, [51, 12, 9, 4, 50, 11, 23], ⟨79, true, (108977/500000)⟩⟩, ⟨.polynomial 31, [50, 29, 19, 0, 17, 11, 27], ⟨379, true, (59669/500000)⟩⟩, ⟨.polynomial 35, [50, 46, 2], ⟨48, true, (413877/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 7, 2,3, false⟩, [29, 32, 11, 20, 55, 10, 46], ⟨237, true, (230283/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [29, 38, 44, 0, 43, 6, 34], ⟨179, true, (22791/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [29, 38, 24, 20, 9, 3, 0], ⟨679, true, (74533/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [29, 9, 25, 26, 12, 38, 36], ⟨569, true, (20773/100000)⟩⟩]
def state46 : List Endpoint := [⟨569, true, (20773/100000)⟩, ⟨679, true, (74533/500000)⟩, ⟨179, true, (22791/200000)⟩, ⟨237, true, (230283/1000000)⟩, ⟨48, true, (413877/1000000)⟩, ⟨379, true, (59669/500000)⟩, ⟨79, true, (108977/500000)⟩, ⟨468, true, (227877/1000000)⟩] ++ kept46
theorem checked46 : replayWithCorners facts clauses kept46 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨569, true, (20773/100000)⟩, ⟨679, true, (74533/500000)⟩, ⟨48, true, (413877/1000000)⟩, ⟨149, true, (115883/1000000)⟩, ⟨279, true, (335061/1000000)⟩, ⟨127, true, (350023/1000000)⟩, ⟨14, true, (406653/1000000)⟩, ⟨247, true, (96111/500000)⟩, ⟨249, false, (822769/1000000)⟩, ⟨124, false, (54149/62500)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨47, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 4, 8, 11, 12, 16, 28, 29, 30, 37, 38, 40, 41, 42, 44, 45, 48, 49, 50, 51, 52, 53, 54, 57] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [9, 11, 5, 7, 18, 3], ⟨479, true, (50103/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [9, 0, 5, 8, 25, 7, 22], ⟨17, true, (22073/100000)⟩⟩, ⟨.polynomial 0, [25, 0, 13], ⟨14, true, (40673/100000)⟩⟩, ⟨.polynomial 53, [20, 18, 3], ⟨259, true, (39373/100000)⟩⟩, ⟨.polynomial 54, [20, 19, 5], ⟨279, true, (167533/500000)⟩⟩]
def state47 : List Endpoint := [⟨279, true, (167533/500000)⟩, ⟨259, true, (39373/100000)⟩, ⟨14, true, (40673/100000)⟩, ⟨17, true, (22073/100000)⟩, ⟨479, true, (50103/500000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor1 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-413877/1000000),[])]
def factor2 : Polynomial := [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10]), ((-347/500),[])]
def factor3 : Polynomial := [(1,[5]), (-1,[0]), ((-40673/100000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-347/500),[])]
def factor7 : Polynomial := [(1,[4, 13]), (-1,[1, 13]), (-1,[12]), (1,[1]), ((-39373/100000),[])]
def factor8 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor12 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor13 : Polynomial := [(1,[6, 13]), (-1,[1, 13]), (-1,[7, 12]), (1,[1, 7]), ((-93/1000),[])]
def factor14 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[8, 13]), (-1,[1, 13]), (-1,[9, 12]), (1,[1, 9]), ((-167533/500000),[])]
def factor16 : Polynomial := [(1,[5]),(-1,[3])]
def factor17 : Polynomial := [(1,[2]),(-1,[4])]
def factor18 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor19 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[3]), (-1,[11]), (-1,[3, 4]), (1,[4, 11]), ((-93/1000),[])]
def factor21 : Polynomial := [(1,[4]), (-1,[12]), (-1,[3, 4]), (1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor23 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor24 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor26 : Polynomial := [(1,[6]), (-1,[1])]
def factor27 : Polynomial := [(-1,[7]), (1,[0])]
def factor28 : Polynomial := [(1,[4]),(-1,[4,0]),(-93/250,[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state47, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨12, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,1) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,1)) at he
    rw [← hsg] at he
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (413877/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((413877/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨14, true, (40673/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,1) true hs (by decide) (by decide +kernel)
    change (((40673/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,1)) at he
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
  · have he := hb (⟨249, true, (347/500)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((347/500):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨259, true, (39373/100000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,9) true hs (by decide) (by decide +kernel)
    change (((39373/100000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,9)) at he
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
  · have he := hb (⟨279, true, (167533/500000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,7,9) true hs (by decide) (by decide +kernel)
    change (((167533/500000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,7,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.2.2
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t5
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t6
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
  · have he := p.projected_budgets.2.t1
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.1
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.order.2
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.simple_cap_costs.2
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    nlinarith only [he]

def terminalBox : Box := [((358387/1000000),(229449/500000)), ((182291/1000000),(407101/1000000)), ((646551/1000000),(872721/1000000)), ((274119/500000),(865323/1000000)), ((144947/250000),(872721/1000000)), ((380941/500000),(865323/1000000)), ((137591/500000),(407101/1000000)), ((358387/1000000),(229449/500000)), ((8082/15625),(97477/125000)), ((561443/1000000),(386283/500000)), ((401191/500000),1), ((134667/1000000),(298839/1000000)), ((182291/1000000),(40803/100000)), ((918133/1000000),1)]

def box0 : Box := [((5421/15625),(229827/500000)), ((89519/500000),(210761/500000)), ((619283/1000000),(873093/1000000)), ((273739/500000),(54149/62500)), ((569629/1000000),(873093/1000000)), ((376837/500000),(54149/62500)), ((270071/1000000),(210761/500000)), ((5421/15625),(29067/62500)), ((101533/200000),(9753/12500)), ((11/20),(773763/1000000)), ((193701/250000),1), ((26799/200000),(300049/1000000)), ((89519/500000),(205471/500000)), ((901957/1000000),1)]
def cutGroup0 : List Cut := [⟨0,1,true,(89519/500000)⟩, ⟨1,3,true,(273739/500000)⟩, ⟨2,11,false,(300049/1000000)⟩, ⟨3,0,false,(229827/500000)⟩, ⟨3,5,true,(376837/500000)⟩, ⟨4,12,true,(89519/500000)⟩, ⟨5,11,true,(26799/200000)⟩, ⟨6,12,false,(205471/500000)⟩]
theorem cutCheck0 : refineBox coordinateFactors Stage0.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((5421/15625),(229827/500000)), ((89519/500000),(210761/500000)), ((314879/500000),(873019/1000000)), ((273739/500000),(54149/62500)), ((17899/31250),(873093/1000000)), ((376837/500000),(173201/200000)), ((270071/1000000),(103969/250000)), ((5421/15625),(29067/62500)), ((101533/200000),(9753/12500)), ((11/20),(773301/1000000)), ((785507/1000000),1), ((26799/200000),(300049/1000000)), ((89519/500000),(205471/500000)), ((910703/1000000),1)]
def cutGroup1 : List Cut := [⟨7,4,true,(17899/31250)⟩, ⟨8,2,false,(873019/1000000)⟩, ⟨8,10,true,(785507/1000000)⟩, ⟨9,5,false,(173201/200000)⟩, ⟨9,13,true,(910703/1000000)⟩, ⟨10,2,true,(314879/500000)⟩, ⟨10,6,false,(103969/250000)⟩, ⟨11,9,false,(773301/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((5421/15625),(229827/500000)), ((89519/500000),(210761/500000)), ((314879/500000),(872951/1000000)), ((273739/500000),(173201/200000)), ((17899/31250),(873019/1000000)), ((376837/500000),(173201/200000)), ((136019/500000),(103969/250000)), ((351383/1000000),(29067/62500)), ((64263/125000),(780077/1000000)), ((11/20),(773301/1000000)), ((785507/1000000),1), ((134009/1000000),(300049/1000000)), ((89519/500000),(205471/500000)), ((910703/1000000),1)]
def cutGroup2 : List Cut := [⟨12,7,true,(351383/1000000)⟩, ⟨13,6,true,(136019/500000)⟩, ⟨14,8,false,(780077/1000000)⟩, ⟨15,8,true,(64263/125000)⟩, ⟨16,3,false,(173201/200000)⟩, ⟨17,4,false,(873019/1000000)⟩, ⟨18,11,true,(134009/1000000)⟩, ⟨19,2,false,(872951/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((351383/1000000),(229827/500000)), ((179179/1000000),(103969/250000)), ((314879/500000),(872951/1000000)), ((273739/500000),(432989/500000)), ((17899/31250),(872951/1000000)), ((376837/500000),(432989/500000)), ((136019/500000),(103969/250000)), ((351383/1000000),(29067/62500)), ((64263/125000),(780077/1000000)), ((554439/1000000),(773301/1000000)), ((785507/1000000),1), ((134009/1000000),(300049/1000000)), ((179179/1000000),(205471/500000)), ((910703/1000000),1)]
def cutGroup3 : List Cut := [⟨20,4,false,(872951/1000000)⟩, ⟨21,3,false,(432989/500000)⟩, ⟨22,5,false,(432989/500000)⟩, ⟨23,12,true,(179179/1000000)⟩, ⟨24,1,true,(179179/1000000)⟩, ⟨25,9,true,(554439/1000000)⟩, ⟨26,1,false,(103969/250000)⟩, ⟨27,0,true,(351383/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((351383/1000000),(28703/62500)), ((45181/250000),(103969/250000)), ((314879/500000),(872951/1000000)), ((273943/500000),(432989/500000)), ((573527/1000000),(872951/1000000)), ((758113/1000000),(432989/500000)), ((136019/500000),(103969/250000)), ((351383/1000000),(229827/500000)), ((64263/125000),(780077/1000000)), ((554439/1000000),(773301/1000000)), ((785507/1000000),1), ((134009/1000000),(59879/200000)), ((45181/250000),(205471/500000)), ((910703/1000000),1)]
def cutGroup4 : List Cut := [⟨27,7,false,(229827/500000)⟩, ⟨28,4,true,(573527/1000000)⟩, ⟨0,1,true,(45181/250000)⟩, ⟨1,3,true,(273943/500000)⟩, ⟨2,11,false,(59879/200000)⟩, ⟨3,0,false,(28703/62500)⟩, ⟨3,5,true,(758113/1000000)⟩, ⟨4,12,true,(45181/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((351383/1000000),(28703/62500)), ((45181/250000),(103969/250000)), ((638751/1000000),(872887/1000000)), ((273943/500000),(432989/500000)), ((287227/500000),(872951/1000000)), ((758113/1000000),(216413/250000)), ((136019/500000),(103969/250000)), ((351383/1000000),(229827/500000)), ((64263/125000),(780077/1000000)), ((554439/1000000),(773301/1000000)), ((79459/100000),1), ((33587/250000),(59879/200000)), ((45181/250000),(204689/500000)), ((36589/40000),1)]
def cutGroup5 : List Cut := [⟨5,11,true,(33587/250000)⟩, ⟨6,12,false,(204689/500000)⟩, ⟨7,4,true,(287227/500000)⟩, ⟨8,2,false,(872887/1000000)⟩, ⟨8,10,true,(79459/100000)⟩, ⟨9,5,false,(216413/250000)⟩, ⟨9,13,true,(36589/40000)⟩, ⟨10,2,true,(638751/1000000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((351383/1000000),(28703/62500)), ((45181/250000),(103969/250000)), ((638751/1000000),(872887/1000000)), ((273943/500000),(216413/250000)), ((287227/500000),(872887/1000000)), ((758113/1000000),(216413/250000)), ((68431/250000),(205567/500000)), ((22197/62500),(229827/500000)), ((51579/100000),(779937/1000000)), ((554439/1000000),(772907/1000000)), ((79459/100000),1), ((33587/250000),(59879/200000)), ((45181/250000),(204689/500000)), ((36589/40000),1)]
def cutGroup6 : List Cut := [⟨10,6,false,(205567/500000)⟩, ⟨11,9,false,(772907/1000000)⟩, ⟨12,7,true,(22197/62500)⟩, ⟨13,6,true,(68431/250000)⟩, ⟨14,8,false,(779937/1000000)⟩, ⟨15,8,true,(51579/100000)⟩, ⟨16,3,false,(216413/250000)⟩, ⟨17,4,false,(872887/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((351383/1000000),(28703/62500)), ((180847/1000000),(103969/250000)), ((638751/1000000),(218207/250000)), ((273943/500000),(216407/250000)), ((287227/500000),(218207/250000)), ((758113/1000000),(216407/250000)), ((68431/250000),(205567/500000)), ((22197/62500),(229827/500000)), ((51579/100000),(779937/1000000)), ((8722/15625),(772907/1000000)), ((79459/100000),1), ((134361/1000000),(59879/200000)), ((180847/1000000),(204689/500000)), ((36589/40000),1)]
def cutGroup7 : List Cut := [⟨18,11,true,(134361/1000000)⟩, ⟨19,2,false,(218207/250000)⟩, ⟨20,4,false,(218207/250000)⟩, ⟨21,3,false,(216407/250000)⟩, ⟨22,5,false,(216407/250000)⟩, ⟨23,12,true,(180847/1000000)⟩, ⟨24,1,true,(180847/1000000)⟩, ⟨25,9,true,(8722/15625)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def box8 : Box := [((22197/62500),(229449/500000)), ((91091/500000),(205567/500000)), ((638751/1000000),(218207/250000)), ((274119/500000),(216407/250000)), ((7211/12500),(218207/250000)), ((758113/1000000),(216407/250000)), ((68431/250000),(205567/500000)), ((22197/62500),(28703/62500)), ((51579/100000),(779937/1000000)), ((8722/15625),(772907/1000000)), ((79459/100000),1), ((134361/1000000),(298839/1000000)), ((180847/1000000),(204689/500000)), ((36589/40000),1)]
def cutGroup8 : List Cut := [⟨26,1,false,(205567/500000)⟩, ⟨27,0,true,(22197/62500)⟩, ⟨27,7,false,(28703/62500)⟩, ⟨28,4,true,(7211/12500)⟩, ⟨0,1,true,(91091/500000)⟩, ⟨1,3,true,(274119/500000)⟩, ⟨2,11,false,(298839/1000000)⟩, ⟨3,0,false,(229449/500000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some box8 := by
  decide +kernel

def box9 : Box := [((22197/62500),(229449/500000)), ((91091/500000),(205567/500000)), ((638751/1000000),(872773/1000000)), ((274119/500000),(216407/250000)), ((7211/12500),(218207/250000)), ((380941/500000),(13521/15625)), ((68431/250000),(205567/500000)), ((22197/62500),(28703/62500)), ((51579/100000),(779937/1000000)), ((8722/15625),(772907/1000000)), ((401191/500000),1), ((2104/15625),(298839/1000000)), ((91091/500000),(40803/100000)), ((918133/1000000),1)]
def cutGroup9 : List Cut := [⟨3,5,true,(380941/500000)⟩, ⟨4,12,true,(91091/500000)⟩, ⟨5,11,true,(2104/15625)⟩, ⟨6,12,false,(40803/100000)⟩, ⟨8,2,false,(872773/1000000)⟩, ⟨8,10,true,(401191/500000)⟩, ⟨9,5,false,(13521/15625)⟩, ⟨9,13,true,(918133/1000000)⟩]
theorem cutCheck9 : refineBox coordinateFactors box8 cutGroup9 = some box9 := by
  decide +kernel

def box10 : Box := [((22197/62500),(229449/500000)), ((91091/500000),(205567/500000)), ((646551/1000000),(872773/1000000)), ((274119/500000),(13521/15625)), ((7211/12500),(218207/250000)), ((380941/500000),(13521/15625)), ((137591/500000),(407101/1000000)), ((358387/1000000),(28703/62500)), ((8082/15625),(97477/125000)), ((8722/15625),(386283/500000)), ((401191/500000),1), ((2104/15625),(298839/1000000)), ((91091/500000),(40803/100000)), ((918133/1000000),1)]
def cutGroup10 : List Cut := [⟨10,2,true,(646551/1000000)⟩, ⟨10,6,false,(407101/1000000)⟩, ⟨11,9,false,(386283/500000)⟩, ⟨12,7,true,(358387/1000000)⟩, ⟨13,6,true,(137591/500000)⟩, ⟨14,8,false,(97477/125000)⟩, ⟨15,8,true,(8082/15625)⟩, ⟨16,3,false,(13521/15625)⟩]
theorem cutCheck10 : refineBox coordinateFactors box9 cutGroup10 = some box10 := by
  decide +kernel

def box11 : Box := [((22197/62500),(229449/500000)), ((182291/1000000),(205567/500000)), ((646551/1000000),(872721/1000000)), ((274119/500000),(865323/1000000)), ((7211/12500),(872721/1000000)), ((380941/500000),(865323/1000000)), ((137591/500000),(407101/1000000)), ((358387/1000000),(28703/62500)), ((8082/15625),(97477/125000)), ((8722/15625),(386283/500000)), ((401191/500000),1), ((134667/1000000),(298839/1000000)), ((182291/1000000),(40803/100000)), ((918133/1000000),1)]
def cutGroup11 : List Cut := [⟨17,4,false,(872773/1000000)⟩, ⟨18,11,true,(134667/1000000)⟩, ⟨19,2,false,(872721/1000000)⟩, ⟨20,4,false,(872721/1000000)⟩, ⟨21,3,false,(865323/1000000)⟩, ⟨22,5,false,(865323/1000000)⟩, ⟨23,12,true,(182291/1000000)⟩, ⟨24,1,true,(182291/1000000)⟩]
theorem cutCheck11 : refineBox coordinateFactors box10 cutGroup11 = some box11 := by
  decide +kernel

def cutGroup12 : List Cut := [⟨25,9,true,(561443/1000000)⟩, ⟨26,1,false,(407101/1000000)⟩, ⟨27,0,true,(358387/1000000)⟩, ⟨27,7,false,(229449/500000)⟩, ⟨28,4,true,(144947/250000)⟩]
theorem cutCheck12 : refineBox coordinateFactors box11 cutGroup12 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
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

theorem phaseOne_box (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage0.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : terminalBox.Holds (coords a h b c e f X) := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hQRS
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
  have hkept46 := retain_endpoints hstate45 retainChecked46
  have hstate46 := replayWithCorners_sound hs hx hr hkept46 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  exact coordinate_bounds p hbox hs hstate47


end Stage1

namespace Stage2

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (2,5,6) true, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,6) false, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (7,8,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (7,8,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (7,8,9) false hQRS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-303664644999/1000000000000))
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
            [(1,[7]), (-1,[0]), (-1,[3, 6]), (1,[0, 6])] ((24133711059/500000000000))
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
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-56510260221/500000000000))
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
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-82535229911/500000000000))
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
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((-2738810781/25000000000))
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
            [(-1,[4, 7]), (1,[1, 7]), (1,[6]), (-1,[1])] ((82352242661/1000000000000))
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
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-312483023397/1000000000000))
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
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-141663571747/1000000000000))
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
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-55272986299/500000000000))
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
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((-100411881737/1000000000000))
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
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-104406296413/500000000000))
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
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((-679896137/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb12 := (Bracket.fact (3,6,9) false) :: tb11
  have ht12 : AllHold (SFact.Holds W) tb12 :=
    List.forall_mem_cons.mpr ⟨hf11,ht11⟩
  have hf12 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-54002328489/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-3398780043/12500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-48305489639/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((12230945827/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (1,6,8) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  have hf16 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((5306291/488281250))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb17 := (Bracket.fact (1,7,8) false) :: tb16
  have ht17 : AllHold (SFact.Holds W) tb17 :=
    List.forall_mem_cons.mpr ⟨hf16,ht16⟩
  have hf17 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-4345459957/40000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb18 := (Bracket.fact (6,8,9) true) :: tb17
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    List.forall_mem_cons.mpr ⟨hf17,ht17⟩
  let tb20 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,8,5) true) :: tb18
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht18 (by rfl)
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

def seeds : List Endpoint := [⟨789, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (_hbox : Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cost_seed p.domain hs (7,8,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

def clauses : List Clause := []
theorem clauses_hold (_p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (_hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  exact List.forall_mem_nil _

def factor0 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor1 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[4]), (-1,[12]), (-1,[4, 5]), (1,[5, 12]), ((-93/1000),[])]
def factor3 : Polynomial := [(1,[8]), (-1,[6]), ((-93/458),[])]
def factor4 : Polynomial := [(1,[9]), (-1,[7]), ((-93/458),[])]
def factor5 : Polynomial := [(-1,[7]), (1,[0])]
def factor6 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation7
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,8,4)]), (1,[(0,4,1)]), (1,[(8,6,7)]), (-1,[(1,6,7)])]
end CoordinateRelation7
def factor7 : Polynomial := [(-1,[11]), (1,[3, 10]), (-1,[0, 10]), (1,[5]), (1,[8, 11]), (-1,[6, 11]), (-1,[9, 10]), (1,[7, 10]), (1,[5, 6]), (-1,[5, 8]), ((-2697/5000),[])]
def factor8 : Polynomial := [(1,[9]), (-1,[0]), (-1,[3, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor9 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor10 : Polynomial := [(1,[6, 9]), (-1,[0, 6]), (-1,[7, 8]), (1,[0, 8]), ((-93/1000),[])]
def factor11 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor12 : Polynomial := [(1,[4, 7]), (-1,[1, 7]), (-1,[6]), (1,[1]), ((-93/1000),[])]
def factor13 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor14 : Polynomial := [(-1,[9]), (-1,[5, 8]), (1,[5]), (1,[3, 8]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[4, 13]), (1,[5, 12]), (-1,[4, 5]), (-1,[12]), ((-93/1000),[])]
def factor16 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor17 : Polynomial := [(-1,[10, 13]), (1,[9, 10]), (1,[8, 13]), (1,[11, 12]), (-1,[8, 11]), (-1,[9, 12]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[1]), ((-182291/1000000),[])]
def factor19 : Polynomial := [(1,[7]), ((-358387/1000000),[])]
def factor20 : Polynomial := [(1,[0]), ((-358387/1000000),[])]
def factor21 : Polynomial := [(-1,[6]), ((407101/1000000),[])]
def factor22 : Polynomial := [(-1,[8]), ((97477/125000),[])]
def factor23 : Polynomial := [(1,[11]), ((-134667/1000000),[])]
def factor24 : Polynomial := [(1,[12]), ((-182291/1000000),[])]
def factor25 : Polynomial := [(-1,[2]), ((872721/1000000),[])]
def factor26 : Polynomial := [(-1,[3]), ((865323/1000000),[])]
def factor27 : Polynomial := [(1,[3]), ((-274119/500000),[])]
def factor28 : Polynomial := [(-1,[10]), (1,[])]
def factor29 : Polynomial := [(-1,[4]), ((872721/1000000),[])]
def factor30 : Polynomial := [(-1,[5]), ((865323/1000000),[])]
def factor31 : Polynomial := [(1,[4]), ((-144947/250000),[])]
def factor32 : Polynomial := [(-1,[7]), ((229449/500000),[])]
def factor33 : Polynomial := [(-1,[13]), (1,[])]
def factor34 : Polynomial := [(1,[6]), ((-137591/500000),[])]
def factor35 : Polynomial := [(-1,[9]), ((386283/500000),[])]
def factor36 : Polynomial := [(1,[9]), ((-561443/1000000),[])]
def factor37 : Polynomial := [(1,[8]), ((-8082/15625),[])]
def factor38 : Polynomial := [(-1,[12]), ((40803/100000),[])]
def factor39 : Polynomial := [(1,[5]), ((-380941/500000),[])]
def factor40 : Polynomial := [(1,[10]), ((-401191/500000),[])]

def weightedFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32, factor33, factor34, factor35, factor36, factor37, factor38, factor39, factor40]
def weightedCombination : Combination := ⟨[.physical 0, .physical 1, .physical 2, .physical 3, .physical 4, .physical 5, .physical 6, .physical 7, .physical 8, .physical 9, .physical 10, .physical 11, .physical 12, .physical 13, .physical 14, .physical 15, .physical 16, .physical 17, .physical 18, .physical 19, .physical 20, .physical 21, .physical 22, .physical 23, .physical 24, .physical 25, .physical 26, .physical 27, .physical 28, .physical 29, .physical 30, .physical 31, .physical 32, .physical 33, .physical 34, .physical 35, .physical 36, .physical 37, .physical 38, .physical 39, .physical 40], [(9,[18, 19]), (65,[20, 21]), (17,[20, 22]), (44,[18, 23]), (10,[20, 24]), (8,[25, 26]), (52,[25, 23]), (5,[27, 28]), (30,[29, 30]), (9,[31, 32]), (2,[31, 33]), (75,[30, 22]), (40,[30, 24]), (22,[34, 35]), (69,[21, 36]), (100,[34, 23]), (3,[37, 33]), (3,[36, 24]), (3,[28, 33]), (3,[23, 38]), (44,[0]), (6,[1]), (27,[2]), (3,[3, 39]), (58,[4, 31]), (47,[5]), (91,[5, 22]), (100,[5, 40]), (4,[6]), (3,[7]), (75,[8]), (10,[9]), (33,[10]), (97,[11]), (9,[12]), (2,[13]), (75,[14]), (2,[15]), (58,[16]), (3,[17])]⟩
theorem weightedCheck : weightedCombination.check weightedFactors Stage1.terminalBox = true := by
  decide +kernel

theorem weighted_false (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ seeds, e.Holds (areaVars W)) : False := by
  apply Combination.false_of_check (b := Stage1.terminalBox) hbox ?_ weightedCheck
  simp only [weightedFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := p.projected_budgets.2.t3
    unfold factor0
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
    unfold factor1
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t7
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).1
    unfold factor3
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := (p.corner_separation (Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel))).2
    unfold factor4
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical] at he ⊢
    nlinarith only [he]
  · have he := p.order.2
    unfold factor5
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.contact_order
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := signed_clause hs CoordinateRelation7.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 3) (k := 4) (l := 7) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 8)
          (c := 4) (d := 1) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 8) (c := 4) (d := 1) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 8) (c := 4) (d := 1) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (8,1,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (8,1,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 1) (W 6) (W 7)-sarea (W 8) (W 6) (W 7))
      norm_num [CoordinateRelation7.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel)
    have hrel := nonneg_of_index_clause (p := CoordinateRelation7.terms) hs (by decide +kernel) hr
    unfold factor7
    norm_num [CoordinateRelation7.terms,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨47, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,7)) at he
    rw [← hsg] at he
    unfold factor8
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨19, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,9)) at he
    rw [← hsg] at he
    unfold factor9
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨67, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,7)) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨256, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,5,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,5,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨348, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,4,8)) at he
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
  · have he := hb (⟨159, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,1,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,1,9)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨789, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (7,8,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (7,8,9)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have hbnd := (hbox 1).1
    have h' : (182291/1000000) ≤ coords a h b c e f X 1 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).1
    have h' : (358387/1000000) ≤ coords a h b c e f X 7 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 0).1
    have h' : (358387/1000000) ≤ coords a h b c e f X 0 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).2
    have h' : coords a h b c e f X 6 ≤ (407101/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).2
    have h' : coords a h b c e f X 8 ≤ (97477/125000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 11).1
    have h' : (134667/1000000) ≤ coords a h b c e f X 11 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).1
    have h' : (182291/1000000) ≤ coords a h b c e f X 12 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 2).2
    have h' : coords a h b c e f X 2 ≤ (872721/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor25
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).2
    have h' : coords a h b c e f X 3 ≤ (865323/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor26
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 3).1
    have h' : (274119/500000) ≤ coords a h b c e f X 3 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor27
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).2
    have h' : coords a h b c e f X 10 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).2
    have h' : coords a h b c e f X 4 ≤ (872721/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor29
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).2
    have h' : coords a h b c e f X 5 ≤ (865323/1000000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor30
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 4).1
    have h' : (144947/250000) ≤ coords a h b c e f X 4 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 7).2
    have h' : coords a h b c e f X 7 ≤ (229449/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 13).2
    have h' : coords a h b c e f X 13 ≤ 1 := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor33
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 6).1
    have h' : (137591/500000) ≤ coords a h b c e f X 6 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor34
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).2
    have h' : coords a h b c e f X 9 ≤ (386283/500000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor35
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 9).1
    have h' : (561443/1000000) ≤ coords a h b c e f X 9 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor36
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 8).1
    have h' : (8082/15625) ≤ coords a h b c e f X 8 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor37
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 12).2
    have h' : coords a h b c e f X 12 ≤ (40803/100000) := by
      norm_num [Box.upper,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor38
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 5).1
    have h' : (380941/500000) ≤ coords a h b c e f X 5 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor39
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']
  · have hbnd := (hbox 10).1
    have h' : (401191/500000) ≤ coords a h b c e f X 10 := by
      norm_num [Box.lower,Stage1.terminalBox] at hbnd
      exact hbnd
    unfold factor40
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    norm_num [coords,physical] at h'
    linarith only [h']

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hQRS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hs
  have hb := seeds_hold p hbox hs
  exact weighted_false p hbox hs hb


end Stage2

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hQRS : OrientHolds false (Bracket.eval W (7,8,9))) : False := by
  have hbox := BoundsRppmmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  have hbox := Stage0.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hQRS
  have hbox := Stage1.phaseOne_box p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hQRS
  exact Stage2.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hCQS hQRS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rppmmpppm
