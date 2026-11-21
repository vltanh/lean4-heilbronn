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

/-! The scalar contradiction of the AB/EF route Rppmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rppmmpm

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

def facts : List SFact := [Bracket.fact (1,8,7) true, Bracket.fact (2,5,6) true, Bracket.fact (0,4,6) false, Bracket.fact (0,4,7) true, Bracket.fact (7,9,4) false, Bracket.fact (7,9,3) true, Bracket.fact (6,8,1) true, Bracket.fact (7,2,5) false, Bracket.fact (6,8,9) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) true, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) true :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) true hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩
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
  let tb18 := (Bracket.fact (7,9,4) false) :: (Bracket.fact (7,9,3) true) :: (Bracket.fact (6,8,1) true) :: (Bracket.fact (7,2,5) false) :: tb14
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩, ⟨4, .central true, .hull 2, .hull 3, false, false⟩]) ht14 (by rfl)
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
  have hf21 : SFact.Holds W (Bracket.fact (1,8,7) true) := by
    apply Bracket.fact_intro (1,8,7) true
    change 0 < sarea (W 1) (W 8) (W 7)
    by_contra! hn
    have hne := p.actual_noncollinear 1 8 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds false (Bracket.eval W (1,8,7)) :=
      lt_of_le_of_ne hn hne
    let ts := (Bracket.fact (1,8,7) false) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (1,8,7) false hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (0,1,8)) (sg := false) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 1 8 false
          [(1,[5, 10]), (-1,[0, 10])] ((54081/100000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (1,8,7) true) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨169, false, (300539152679/1000000000000)⟩, ⟨469, false, (27344947063/50000000000)⟩, ⟨148, false, (184061/250000)⟩, ⟨138, false, (163244246229/250000000000)⟩, ⟨349, false, (776828500469/1000000000000)⟩, ⟨345, false, (221664835133/500000000000)⟩, ⟨128, false, (805581725799/1000000000000)⟩, ⟨259, false, (352433/500000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨245, false, (320516308343/500000000000)⟩, ⟨123, false, (305950259197/500000000000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨15, false, (47250191133/100000000000)⟩, ⟨49, false, (644398335239/1000000000000)⟩, ⟨48, false, (184061/250000)⟩, ⟨14, false, (54081/100000)⟩, ⟨45, false, (289997713429/500000000000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨24, false, (10334462291/15625000000)⟩, ⟨178, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨146, true, (279/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨145, true, (131891/1000000)⟩, ⟨378, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (50811585657/250000000000)⟩, ⟨134, true, (259924743893/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (347/500)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨236, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨78, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨48, true, (279/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (283548271843/500000000000)⟩, ⟨34, true, (106169363531/250000000000)⟩, ⟨29, true, (144841241629/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨24, true, (355601664761/1000000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (1,6,9) true (300539152679/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 1 6 9 true
              [(1,[6, 13]), (-1,[5, 6]), (-1,[7, 12]), (1,[5, 12])] ((300539152679/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,6,9) false (27344947063/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((27344947063/50000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,8) true (184061/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 1 8 true
              [(-1,[11]), (-1,[5, 10]), (1,[5]), (1,[3, 10])] ((184061/250000))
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
    cap_seed hs (3,4,9) true (776828500469/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 9 true
              [(1,[13]), (-1,[2, 13]), (-1,[3, 12]), (1,[2, 3])] ((776828500469/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (221664835133/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((221664835133/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (805581725799/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((805581725799/1000000000000))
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
    cap_seed hs (0,5,1) true (47250191133/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((47250191133/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (644398335239/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((644398335239/1000000000000))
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
    cap_seed hs (0,3,1) true (47250191133/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((47250191133/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (10334462291/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((10334462291/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (4,5,1) true (131891/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 4 5 1 false
              [(-1,[4, 5]), (1,[3, 4]), (1,[5]), (-1,[])] ((-131891/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,7,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,1) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,7,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (283548271843/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRppmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-283548271843/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
def rel : Relation := Relation.plucker ⟨3,0,5,1,6⟩
def clause : Clause := [[(-1,[35, 136]), (1,[13, 356]), (-1,[36, 135])]]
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
def rel : Relation := Relation.plucker ⟨4,0,3,1,7⟩
def clause : Clause := [[(-1,[34, 147]), (1,[14, 347]), (-1,[47, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨7,0,4,1,8⟩
def clause : Clause := [[(-1,[47, 178]), (1,[17, 478]), (-1,[78, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨9,2,4,5,1⟩
def clause : Clause := [[(-1,[249, 159]), (1,[259, 149]), (-1,[129, 459])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 2 4 3 5 1 7
def clause : Clause := [[(-1,[135, 247]), (-1,[157, 234]), (1,[137, 245]), (-1,[357, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.six 2 6 0 4 1 7
def clause : Clause := [[(-1,[14, 267]), (-1,[147, 26]), (1,[17, 246]), (-1,[47, 126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.six 3 5 0 4 1 7
def clause : Clause := [[(-1,[14, 357]), (-1,[147, 35]), (1,[17, 345]), (-1,[47, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 3 5 4 1 6 7
def clause : Clause := [[(-1,[146, 357]), (1,[167, 345]), (-1,[467, 135]), (-1,[147, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 3 6 2 4 1 9
def clause : Clause := [[(1,[124, 369]), (-1,[149, 236]), (-1,[129, 346]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 4 7 3 1 6 8
def clause : Clause := [[(-1,[136, 478]), (1,[168, 347]), (-1,[368, 147]), (-1,[138, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.affine (0,4,1,7)
def clause : Clause := [[(1,[14]), (-1,[17]), (-1,[47]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(1,[134]), (-1,[137]), (-1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (4,1,6,7)
def clause : Clause := [[(1,[146]), (-1,[467]), (-1,[147]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (4,1,7,8)
def clause : Clause := [[(-1,[147]), (-1,[478]), (1,[148]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C35

namespace C36
def rel : Relation := Relation.supportPent (4,5,9,1,0) true
def clause : Clause := [(rel.index facts true).getD []]
end C36

namespace C37
def rel : Relation := Relation.supportPent (0,1,9,5,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C37

namespace C38
def rel : Relation := Relation.supportPent (1,6,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C38

namespace C39
def rel : Relation := Relation.supportPent (6,7,5,9,1) true
def clause : Clause := [(rel.index facts true).getD []]
end C39

namespace C40
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C40

namespace C41
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C41

namespace C42
def terms : SignedPoly := [((-10137/20000),[]), (1,[(1,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C42

namespace C43
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C43

namespace C44
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (3,4,1) 7
def clause : Clause := [[(1,[134]), (-1,[347]), (-1,[147]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (4,6,9) 7
def clause : Clause := [[(1,[469]), (-1,[467]), (-1,[679]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.plucker ⟨2,0,1,7,9⟩
def clause : Clause := [[(-1,[12, 279]), (-1,[27, 129]), (1,[29, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(1,[126, 279]), (-1,[127, 269]), (-1,[129, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.plucker ⟨3,4,5,1,7⟩
def clause : Clause := [[(1,[345, 137]), (-1,[134, 357]), (-1,[347, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨4,0,5,1,7⟩
def clause : Clause := [[(-1,[45, 147]), (1,[14, 457]), (-1,[47, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨5,0,3,1,7⟩
def clause : Clause := [[(-1,[35, 157]), (-1,[15, 357]), (1,[57, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨1,0,2,7,9⟩
def clause : Clause := [[(-1,[12, 179]), (1,[17, 129]), (-1,[19, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,0,3,7,9⟩
def clause : Clause := [[(-1,[13, 179]), (1,[17, 139]), (-1,[19, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨7,0,2,4,1⟩
def clause : Clause := [[(-1,[27, 147]), (-1,[47, 127]), (1,[17, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨7,2,4,1,9⟩
def clause : Clause := [[(-1,[247, 179]), (1,[127, 479]), (-1,[279, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 0 8 3 1 6 7
def clause : Clause := [[(-1,[136, 78]), (-1,[167, 38]), (1,[367, 18]), (-1,[137, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(-1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 2 7 0 4 1 9
def clause : Clause := [[(-1,[14, 279]), (-1,[149, 27]), (-1,[19, 247]), (1,[49, 127])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 2 9 4 5 1 6
def clause : Clause := [[(-1,[145, 269]), (1,[156, 249]), (-1,[146, 259]), (-1,[456, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 3 5 0 4 7 9
def clause : Clause := [[(-1,[47, 359]), (-1,[479, 35]), (1,[79, 345]), (-1,[49, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 3 6 0 1 7 9
def clause : Clause := [[(1,[17, 369]), (-1,[179, 36]), (-1,[79, 136]), (-1,[19, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 4 1 0 2 7 9
def clause : Clause := [[(-1,[27, 149]), (-1,[279, 14]), (1,[79, 124]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 5 9 2 1 6 7
def clause : Clause := [[(-1,[126, 579]), (-1,[167, 259]), (-1,[267, 159]), (1,[127, 569])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 6 7 2 3 4 1
def clause : Clause := [[(-1,[234, 167]), (-1,[134, 267]), (1,[124, 367]), (-1,[123, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 6 9 2 3 4 5
def clause : Clause := [[(-1,[234, 569]), (-1,[345, 269]), (-1,[245, 369]), (1,[235, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 6 9 3 4 5 7
def clause : Clause := [[(1,[345, 679]), (-1,[457, 369]), (-1,[357, 469]), (-1,[347, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.affine (0,4,1,8)
def clause : Clause := [[(-1,[14]), (1,[18]), (-1,[48]), (1,[148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (2,5,1,6)
def clause : Clause := [[(1,[125]), (-1,[126]), (-1,[256]), (-1,[156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (4,6,7,9)
def clause : Clause := [[(-1,[467]), (-1,[479]), (1,[469]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def terms : SignedPoly := [((-2697/5000),[]), (1,[(0,8,4)]), (1,[(0,4,1)]), (1,[(8,6,7)]), (-1,[(1,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C92

namespace C93
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C93

namespace C94
def rel : Relation := Relation.supportPent (1,6,3,8,7) true
def clause : Clause := [(rel.index facts true).getD []]
end C94

namespace C95
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.fan (2,4,1) 7
def clause : Clause := [[(1,[124]), (-1,[247]), (-1,[147]), (-1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨2,5,1,7,9⟩
def clause : Clause := [[(1,[125, 279]), (-1,[257, 129]), (-1,[259, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨3,0,5,1,7⟩
def clause : Clause := [[(1,[35, 137]), (-1,[13, 357]), (-1,[37, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨4,2,3,7,8⟩
def clause : Clause := [[(-1,[234, 478]), (-1,[247, 348]), (1,[248, 347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨5,2,3,4,1⟩
def clause : Clause := [[(-1,[235, 145]), (1,[245, 135]), (-1,[125, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨1,0,4,6,9⟩
def clause : Clause := [[(1,[14, 169]), (-1,[16, 149]), (-1,[19, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,0,2,1,7⟩
def clause : Clause := [[(1,[26, 167]), (-1,[16, 267]), (-1,[67, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(1,[246, 679]), (-1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨7,0,2,1,9⟩
def clause : Clause := [[(-1,[27, 179]), (-1,[17, 279]), (1,[79, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨7,0,2,6,9⟩
def clause : Clause := [[(1,[27, 679]), (-1,[67, 279]), (-1,[79, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨7,0,5,1,9⟩
def clause : Clause := [[(-1,[57, 179]), (-1,[17, 579]), (1,[79, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,2,3,5,1⟩
def clause : Clause := [[(-1,[237, 157]), (1,[257, 137]), (-1,[127, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.plucker ⟨7,2,4,6,9⟩
def clause : Clause := [[(1,[247, 679]), (-1,[267, 479]), (-1,[279, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.plucker ⟨7,2,1,6,9⟩
def clause : Clause := [[(1,[127, 679]), (-1,[267, 179]), (-1,[279, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(1,[457, 679]), (-1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 0 4 2 1 6 7
def clause : Clause := [[(-1,[126, 47]), (1,[167, 24]), (-1,[267, 14]), (-1,[127, 46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 0 4 2 1 7 9
def clause : Clause := [[(1,[127, 49]), (-1,[179, 24]), (-1,[279, 14]), (-1,[129, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 0 4 2 6 7 9
def clause : Clause := [[(-1,[267, 49]), (1,[679, 24]), (-1,[279, 46]), (-1,[269, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 0 6 2 1 7 9
def clause : Clause := [[(1,[127, 69]), (-1,[179, 26]), (-1,[279, 16]), (-1,[129, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 0 7 5 1 6 9
def clause : Clause := [[(1,[156, 79]), (-1,[169, 57]), (-1,[569, 17]), (-1,[159, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 2 4 3 5 1 6
def clause : Clause := [[(-1,[135, 246]), (-1,[156, 234]), (-1,[136, 245]), (1,[356, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 2 7 4 5 1 9
def clause : Clause := [[(1,[145, 279]), (-1,[159, 247]), (-1,[149, 257]), (-1,[459, 127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 2 7 4 1 6 9
def clause : Clause := [[(-1,[146, 279]), (-1,[169, 247]), (1,[469, 127]), (-1,[149, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 3 1 2 6 7 9
def clause : Clause := [[(-1,[267, 139]), (1,[679, 123]), (-1,[279, 136]), (-1,[269, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.six 4 1 0 3 5 7
def clause : Clause := [[(-1,[35, 147]), (-1,[357, 14]), (1,[57, 134]), (-1,[37, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (1,[257, 134]), (-1,[237, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.six 4 1 2 5 6 7
def clause : Clause := [[(-1,[256, 147]), (1,[567, 124]), (-1,[267, 145]), (-1,[257, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.six 6 7 3 5 1 9
def clause : Clause := [[(1,[135, 679]), (-1,[159, 367]), (-1,[139, 567]), (-1,[359, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.six 6 9 0 3 5 7
def clause : Clause := [[(1,[35, 679]), (-1,[357, 69]), (-1,[57, 369]), (-1,[37, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (0,2,1,7)
def clause : Clause := [[(1,[12]), (-1,[17]), (-1,[27]), (1,[127])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.affine (2,1,7,9)
def clause : Clause := [[(-1,[127]), (1,[279]), (1,[129]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.affine (3,5,1,9)
def clause : Clause := [[(-1,[135]), (1,[139]), (1,[359]), (-1,[159])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.affine (3,1,6,7)
def clause : Clause := [[(-1,[136]), (1,[367]), (-1,[137]), (1,[167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.supportPent (1,9,5,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C136

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause]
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
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel true (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel false (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel false (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel false (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel true (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel false (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,5,9,1,0) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,5,4) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (6,7,5,9,1) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C40.terms (by
      have h := p.upper_area.1
      norm_num [C40.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C41.terms (by
      have h := p.upper_area.2
      norm_num [C41.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C42.terms (by
      have hS := p.triangle_spread (i := 7) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 1) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,1)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 1) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C42.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C43.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C43.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel false (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel false (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel true (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel true (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel false (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel false (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel true (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel false (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel false (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel false (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel true (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel true (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel false (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel false (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    signed_clause hs C92.terms (by
      have hSpread := p.quad_spread (i := 0) (j := 3) (k := 4) (l := 7) (by decide +kernel)
        (OneCorner.Pentagon.quadConvex_sound (a := 0) (b := 8)
          (c := 4) (d := 1) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 8) (c := 4) (d := 1) (r := 6) hs (by decide +kernel))
        (OneCorner.Pentagon.quadInside_sound (a := 0) (b := 8) (c := 4) (d := 1) (r := 7) hs (by decide +kernel))
        (mul_neg_of_pos_of_neg (Bracket.read_sound (b := (8,1,6)) (sg := true) hs (by decide +kernel)) (Bracket.read_sound (b := (8,1,7)) (sg := false) hs (by decide +kernel)))
        (mul_neg_of_neg_of_pos (Bracket.read_sound (b := (0,4,6)) (sg := false) hs (by decide +kernel)) (Bracket.read_sound (b := (0,4,7)) (sg := true) hs (by decide +kernel)))
      have hS := hSpread.1
      have hg := le_abs_self (sarea (W 1) (W 6) (W 7)-sarea (W 8) (W 6) (W 7))
      norm_num [C92.terms,SignedPoly.evaluate,Bracket.eval,quadArea,octagonXY,vertices,sixConfig,nConfig,sarea] at hg hS ⊢
      nlinarith only [hS,hg]) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (1,6,3,8,7) true (by decide +kernel) (by decide +kernel),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel false (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel false (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel false (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel false (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel false (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel false (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (1,9,5,7,3) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [17, 56, 25], ⟨17, false, (35481/100000)⟩⟩, ⟨.polynomial 1, [6, 34, 29], ⟨347, false, (25733/100000)⟩⟩, ⟨.polynomial 2, [47, 40, 45, 44, 9], ⟨246, true, (128377/1000000)⟩⟩, ⟨.polynomial 3, [47, 41, 0, 43, 11], ⟨126, true, (1556/15625)⟩⟩, ⟨.polynomial 4, [66, 36, 64, 38, 23], ⟨356, true, (3456/15625)⟩⟩, ⟨.polynomial 5, [54, 40, 52, 42, 8], ⟨234, true, (4551/40000)⟩⟩, ⟨.polynomial 5, [55, 41, 53, 43, 18], ⟨138, true, (121413/1000000)⟩⟩, ⟨.polynomial 6, [74, 32, 63, 51, 24], ⟨247, true, (180493/1000000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (180493/1000000)⟩, ⟨138, true, (121413/1000000)⟩, ⟨234, true, (4551/40000)⟩, ⟨356, true, (3456/15625)⟩, ⟨126, true, (1556/15625)⟩, ⟨246, true, (128377/1000000)⟩, ⟨347, false, (25733/100000)⟩, ⟨17, false, (35481/100000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [71, 33, 64, 45, 6], ⟨14, true, (68271/200000)⟩⟩, ⟨.polynomial 7, [72, 34, 65, 46, 26], ⟨347, true, (20303/125000)⟩⟩, ⟨.polynomial 8, [72, 38, 68, 43, 15], ⟨57, true, (17749/100000)⟩⟩, ⟨.polynomial 9, [45, 39, 44, 40, 16], ⟨157, true, (144443/1000000)⟩⟩, ⟨.polynomial 10, [73, 35, 65, 46, 26], ⟨139, true, (514/3125)⟩⟩, ⟨.polynomial 11, [69, 34, 63, 38, 12], ⟨478, true, (19501/200000)⟩⟩, ⟨.polynomial 12, [57, 37, 54, 41, 21], ⟨149, true, (55151/500000)⟩⟩, ⟨.polynomial 13, [49, 7, 3, 9, 48, 59, 25], ⟨137, true, (14153/50000)⟩⟩]
def state1 : List Endpoint := [⟨137, true, (14153/50000)⟩, ⟨149, true, (55151/500000)⟩, ⟨478, true, (19501/200000)⟩, ⟨139, true, (514/3125)⟩, ⟨157, true, (144443/1000000)⟩, ⟨57, true, (17749/100000)⟩, ⟨347, true, (20303/125000)⟩, ⟨14, true, (68271/200000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [7, 55, 41, 81, 72, 12, 15], ⟨246, true, (139951/1000000)⟩⟩, ⟨.polynomial 15, [8, 50, 42, 79, 73, 51, 22], ⟨17, true, (307347/1000000)⟩⟩, ⟨.polynomial 15, [9, 51, 43, 80, 74, 52, 17], ⟨345, true, (192013/500000)⟩⟩, ⟨.polynomial 16, [45, 52, 43, 53, 44, 14, 24], ⟨167, true, (110851/500000)⟩⟩, ⟨.polynomial 17, [77, 13, 71, 57, 75, 52, 39], ⟨468, true, (18113/100000)⟩⟩, ⟨.polynomial 18, [73, 14, 71, 53, 72, 5, 40], ⟨678, true, (33631/250000)⟩⟩, ⟨.polynomial 19, [64, 9, 60, 56, 63, 54, 33], ⟨569, true, (19001/125000)⟩⟩, ⟨.polynomial 20, [8, 71, 63, 59, 66, 55, 32], ⟨369, true, (119411/1000000)⟩⟩]
def state2 : List Endpoint := [⟨369, true, (119411/1000000)⟩, ⟨569, true, (19001/125000)⟩, ⟨678, true, (33631/250000)⟩, ⟨468, true, (18113/100000)⟩, ⟨167, true, (110851/500000)⟩, ⟨345, true, (192013/500000)⟩, ⟨17, true, (307347/1000000)⟩, ⟨246, true, (139951/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [56, 10, 55, 49, 17, 48, 22], ⟨168, true, (14091/125000)⟩⟩, ⟨.polynomial 22, [19, 47, 68, 58, 71, 53, 29], ⟨257, true, (65053/500000)⟩⟩, ⟨.polynomial 23, [82, 15, 54], ⟨45, true, (36349/100000)⟩⟩, ⟨.polynomial 24, [83, 9, 52], ⟨14, true, (493347/1000000)⟩⟩, ⟨.polynomial 25, [85, 79, 7], ⟨48, true, (36713/100000)⟩⟩, ⟨.polynomial 26, [83, 80, 4], ⟨18, true, (37341/125000)⟩⟩, ⟨.polynomial 27, [82, 81, 8], ⟨78, true, (80131/250000)⟩⟩, ⟨.polynomial 28, [79, 27, 63], ⟨123, true, (17849/62500)⟩⟩]
def state3 : List Endpoint := [⟨123, true, (17849/62500)⟩, ⟨78, true, (80131/250000)⟩, ⟨18, true, (37341/125000)⟩, ⟨48, true, (36713/100000)⟩, ⟨14, true, (493347/1000000)⟩, ⟨45, true, (36349/100000)⟩, ⟨257, true, (65053/500000)⟩, ⟨168, true, (14091/125000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [24, 6, 60], ⟨245, true, (403599/1000000)⟩⟩, ⟨.polynomial 30, [75, 71, 10], ⟨259, true, (42251/125000)⟩⟩, ⟨.polynomial 31, [30, 73, 14], ⟨127, true, (207143/500000)⟩⟩, ⟨.polynomial 32, [25, 19, 60], ⟨134, true, (134621/250000)⟩⟩, ⟨.polynomial 33, [61, 60, 16], ⟨146, true, (203851/500000)⟩⟩, ⟨.polynomial 34, [62, 23, 58], ⟨148, true, (56701/200000)⟩⟩, ⟨.polynomial 35, [9, 58], ⟨248, true, (129767/1000000)⟩⟩, ⟨.polynomial 36, [12, 56], ⟨145, true, (17133/100000)⟩⟩]
def state4 : List Endpoint := [⟨145, true, (17133/100000)⟩, ⟨248, true, (129767/1000000)⟩, ⟨148, true, (56701/200000)⟩, ⟨146, true, (203851/500000)⟩, ⟨134, true, (134621/250000)⟩, ⟨127, true, (207143/500000)⟩, ⟨259, true, (42251/125000)⟩, ⟨245, true, (403599/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨145, true, (17133/100000)⟩, ⟨248, true, (129767/1000000)⟩, ⟨148, true, (56701/200000)⟩, ⟨146, true, (203851/500000)⟩, ⟨134, true, (134621/250000)⟩, ⟨127, true, (207143/500000)⟩, ⟨259, true, (42251/125000)⟩, ⟨245, true, (403599/1000000)⟩, ⟨123, true, (17849/62500)⟩, ⟨78, true, (80131/250000)⟩, ⟨18, true, (37341/125000)⟩, ⟨48, true, (36713/100000)⟩, ⟨14, true, (493347/1000000)⟩, ⟨45, true, (36349/100000)⟩, ⟨369, true, (119411/1000000)⟩, ⟨167, true, (110851/500000)⟩, ⟨345, true, (192013/500000)⟩, ⟨17, true, (307347/1000000)⟩, ⟨246, true, (139951/1000000)⟩, ⟨149, true, (55151/500000)⟩, ⟨139, true, (514/3125)⟩, ⟨157, true, (144443/1000000)⟩, ⟨57, true, (17749/100000)⟩, ⟨247, true, (180493/1000000)⟩, ⟨356, true, (3456/15625)⟩, ⟨126, true, (1556/15625)⟩, ⟨17, false, (35481/100000)⟩, ⟨169, false, (300539152679/1000000000000)⟩, ⟨469, false, (27344947063/50000000000)⟩, ⟨148, false, (184061/250000)⟩, ⟨349, false, (776828500469/1000000000000)⟩, ⟨345, false, (221664835133/500000000000)⟩, ⟨128, false, (805581725799/1000000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨245, false, (320516308343/500000000000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨49, false, (644398335239/1000000000000)⟩, ⟨48, false, (184061/250000)⟩, ⟨14, false, (54081/100000)⟩, ⟨45, false, (289997713429/500000000000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨178, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨378, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (283548271843/500000000000)⟩, ⟨34, true, (106169363531/250000000000)⟩, ⟨29, true, (144841241629/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 20, 21, 22, 23, 25, 27, 28, 29, 32, 35, 36, 39, 40, 41, 42, 44, 45, 46, 48, 49, 50, 52, 53, 55, 56, 57, 58, 59, 61, 63, 64, 65, 67, 68, 70, 72, 73, 74, 75, 78, 79, 80, 82, 83, 87, 91, 92, 93, 94, 96, 97, 99, 100, 102, 103, 104, 105, 106, 108] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [12, 41], ⟨15, true, (213641/1000000)⟩⟩, ⟨.polynomial 38, [4, 30], ⟨168, true, (57141/500000)⟩⟩, ⟨.polynomial 39, [17, 29], ⟨679, true, (156569/1000000)⟩⟩, ⟨.polynomial 40, [3], ⟨134, false, (82867/100000)⟩⟩, ⟨.polynomial 41, [20], ⟨135, false, (307987/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,8, true⟩, [47, 55, 68, 72, 16, 58, 7], ⟨468, true, (184451/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [48, 56, 69, 73, 28, 57, 27], ⟨567, true, (59877/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [49, 57, 70, 74, 16, 56, 50], ⟨678, true, (68891/500000)⟩⟩]
def state5 : List Endpoint := [⟨678, true, (68891/500000)⟩, ⟨567, true, (59877/500000)⟩, ⟨468, true, (184451/1000000)⟩, ⟨135, false, (307987/500000)⟩, ⟨134, false, (82867/100000)⟩, ⟨679, true, (156569/1000000)⟩, ⟨168, true, (57141/500000)⟩, ⟨15, true, (213641/1000000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.barycentric ⟨(0,4,1), 7, 0,5, false⟩, [48, 54, 25, 72, 49, 7], ⟨57, false, (17189/50000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 0,9, false⟩, [49, 55, 26, 73, 47, 71], ⟨79, false, (406779/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [50, 56, 27, 74, 82, 44], ⟨127, false, (553549/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [51, 57, 28, 75, 81, 44, 67], ⟨279, false, (247991/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [52, 58, 29, 76, 81, 16], ⟨347, true, (165629/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 1,8, true⟩, [53, 59, 30, 77, 23, 42], ⟨178, false, (431659/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,1, true⟩, [53, 8, 74, 79, 26, 24], ⟨16, true, (25013/250000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [52, 13, 75, 0, 88, 23, 74], ⟨236, true, (126117/1000000)⟩⟩]
def state6 : List Endpoint := [⟨236, true, (126117/1000000)⟩, ⟨16, true, (25013/250000)⟩, ⟨178, false, (431659/1000000)⟩, ⟨347, true, (165629/1000000)⟩, ⟨279, false, (247991/500000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨79, false, (406779/1000000)⟩, ⟨57, false, (17189/50000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [50, 19, 41, 34, 74, 35], ⟨469, true, (171857/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [51, 20, 42, 35, 23, 64, 61], ⟨569, true, (104033/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [52, 64, 23, 41, 76, 37], ⟨479, true, (97281/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [53, 65, 24, 42, 25, 66, 63], ⟨579, true, (119247/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [53, 3, 74, 38, 92, 32, 82], ⟨16, true, (68897/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [9, 18, 75, 76, 44, 79], ⟨246, true, (163973/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [10, 19, 76, 77, 27, 78], ⟨126, true, (26077/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [54, 71, 74, 10, 91, 36], ⟨57, true, (97607/500000)⟩⟩]
def state7 : List Endpoint := [⟨57, true, (97607/500000)⟩, ⟨126, true, (26077/250000)⟩, ⟨246, true, (163973/1000000)⟩, ⟨16, true, (68897/500000)⟩, ⟨579, true, (119247/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨569, true, (104033/500000)⟩, ⟨469, true, (171857/500000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 72, 75, 11, 8, 2, 81], ⟨267, true, (22967/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,1, true⟩, [56, 73, 76, 12, 29, 77], ⟨137, true, (160467/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [57, 74, 77, 13, 46, 45, 70], ⟨179, true, (13953/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [58, 75, 78, 14, 41, 10, 9], ⟨679, true, (99793/500000)⟩⟩, ⟨.polynomial 42, [3, 73], ⟨124, true, (142937/200000)⟩⟩, ⟨.polynomial 43, [4, 74], ⟨249, true, (142937/200000)⟩⟩, ⟨.polynomial 44, [101, 91, 5], ⟨27, true, (60167/200000)⟩⟩, ⟨.polynomial 45, [98, 10, 81], ⟨13, true, (161897/500000)⟩⟩]
def state8 : List Endpoint := [⟨13, true, (161897/500000)⟩, ⟨27, true, (60167/200000)⟩, ⟨249, true, (142937/200000)⟩, ⟨124, true, (142937/200000)⟩, ⟨679, true, (99793/500000)⟩, ⟨179, true, (13953/125000)⟩, ⟨137, true, (160467/500000)⟩, ⟨267, true, (22967/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def kept9 : List Endpoint := [⟨13, true, (161897/500000)⟩, ⟨27, true, (60167/200000)⟩, ⟨249, true, (142937/200000)⟩, ⟨124, true, (142937/200000)⟩, ⟨679, true, (99793/500000)⟩, ⟨179, true, (13953/125000)⟩, ⟨137, true, (160467/500000)⟩, ⟨267, true, (22967/200000)⟩, ⟨57, true, (97607/500000)⟩, ⟨126, true, (26077/250000)⟩, ⟨16, true, (68897/500000)⟩, ⟨579, true, (119247/1000000)⟩, ⟨479, true, (97281/1000000)⟩, ⟨569, true, (104033/500000)⟩, ⟨236, true, (126117/1000000)⟩, ⟨178, false, (431659/1000000)⟩, ⟨347, true, (165629/1000000)⟩, ⟨279, false, (247991/500000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨79, false, (406779/1000000)⟩, ⟨57, false, (17189/50000)⟩, ⟨678, true, (68891/500000)⟩, ⟨567, true, (59877/500000)⟩, ⟨468, true, (184451/1000000)⟩, ⟨135, false, (307987/500000)⟩, ⟨134, false, (82867/100000)⟩, ⟨15, true, (213641/1000000)⟩, ⟨145, true, (17133/100000)⟩, ⟨248, true, (129767/1000000)⟩, ⟨146, true, (203851/500000)⟩, ⟨245, true, (403599/1000000)⟩, ⟨14, true, (493347/1000000)⟩, ⟨369, true, (119411/1000000)⟩, ⟨167, true, (110851/500000)⟩, ⟨345, true, (192013/500000)⟩, ⟨356, true, (3456/15625)⟩, ⟨17, false, (35481/100000)⟩, ⟨469, false, (27344947063/50000000000)⟩, ⟨349, false, (776828500469/1000000000000)⟩, ⟨345, false, (221664835133/500000000000)⟩, ⟨128, false, (805581725799/1000000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨245, false, (320516308343/500000000000)⟩, ⟨234, false, (305950259197/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨49, false, (644398335239/1000000000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (142004933527/1000000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨38, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (283548271843/500000000000)⟩, ⟨34, true, (106169363531/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked9 : references state8 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 31, 32, 33, 35, 39, 44, 46, 47, 48, 56, 58, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 72, 74, 76, 77, 78, 79, 80, 82, 83, 84, 85, 86, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 105] = some kept9 := by decide +kernel

def steps9 : List Step := [⟨.polynomial 46, [65, 8, 53], ⟨45, true, (190607/500000)⟩⟩, ⟨.polynomial 47, [67, 63, 24], ⟨48, true, (370451/1000000)⟩⟩, ⟨.polynomial 48, [47, 12, 64], ⟨168, false, (4844/15625)⟩⟩, ⟨.polynomial 49, [66, 65, 24], ⟨78, true, (161891/500000)⟩⟩, ⟨.polynomial 50, [18, 13, 58], ⟨123, true, (12937/40000)⟩⟩, ⟨.polynomial 51, [19, 63, 37], ⟨239, true, (10579/31250)⟩⟩, ⟨.polynomial 52, [66, 64, 19], ⟨259, true, (197033/500000)⟩⟩, ⟨.polynomial 53, [16, 14, 40], ⟨127, true, (88169/200000)⟩⟩]
def state9 : List Endpoint := [⟨127, true, (88169/200000)⟩, ⟨259, true, (197033/500000)⟩, ⟨239, true, (10579/31250)⟩, ⟨123, true, (12937/40000)⟩, ⟨78, true, (161891/500000)⟩, ⟨168, false, (4844/15625)⟩, ⟨48, true, (370451/1000000)⟩, ⟨45, true, (190607/500000)⟩] ++ kept9
theorem checked9 : replayWithCorners facts clauses kept9 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.polynomial 54, [15, 66, 12], ⟨279, true, (407421/1000000)⟩⟩, ⟨.polynomial 55, [25, 15, 60], ⟨134, true, (579563/1000000)⟩⟩, ⟨.polynomial 56, [63, 60, 32], ⟨456, true, (152877/500000)⟩⟩, ⟨.polynomial 57, [61, 23, 15], ⟨469, true, (389867/1000000)⟩⟩, ⟨.polynomial 58, [84, 3, 13, 71, 30], ⟨29, true, (18203/125000)⟩⟩, ⟨.polynomial 59, [8, 41, 74, 16, 53], ⟨234, true, (26921/200000)⟩⟩, ⟨.polynomial 60, [6, 72, 73, 21, 31], ⟨126, true, (115539/1000000)⟩⟩, ⟨.polynomial 61, [1, 71, 10, 49, 40], ⟨235, true, (48061/200000)⟩⟩]
def state10 : List Endpoint := [⟨235, true, (48061/200000)⟩, ⟨126, true, (115539/1000000)⟩, ⟨234, true, (26921/200000)⟩, ⟨29, true, (18203/125000)⟩, ⟨469, true, (389867/1000000)⟩, ⟨456, true, (152877/500000)⟩, ⟨134, true, (579563/1000000)⟩, ⟨279, true, (407421/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 5, [11, 73, 77, 6, 60], ⟨138, true, (137241/1000000)⟩⟩, ⟨.polynomial 62, [7, 72, 33, 73, 56], ⟨137, true, (329551/1000000)⟩⟩, ⟨.polynomial 7, [88, 69, 83, 8, 65], ⟨347, true, (172693/1000000)⟩⟩, ⟨.polynomial 63, [18, 70, 84, 46, 66], ⟨457, true, (95017/1000000)⟩⟩, ⟨.polynomial 8, [89, 0, 19, 75, 59], ⟨57, true, (201513/1000000)⟩⟩, ⟨.polynomial 64, [41, 45, 47, 76, 90], ⟨157, false, (2707/8000)⟩⟩, ⟨.polynomial 65, [6, 74, 15, 56, 65], ⟨359, true, (270937/1000000)⟩⟩, ⟨.polynomial 9, [79, 3, 78, 50, 62], ⟨157, true, (155249/1000000)⟩⟩]
def state11 : List Endpoint := [⟨157, true, (155249/1000000)⟩, ⟨359, true, (270937/1000000)⟩, ⟨157, false, (2707/8000)⟩, ⟨57, true, (201513/1000000)⟩, ⟨457, true, (95017/1000000)⟩, ⟨347, true, (172693/1000000)⟩, ⟨137, true, (329551/1000000)⟩, ⟨138, true, (137241/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 66, [96, 29, 88, 16, 60], ⟨129, true, (18101/125000)⟩⟩, ⟨.polynomial 67, [25, 30, 89, 7, 61], ⟨139, true, (37649/200000)⟩⟩, ⟨.polynomial 68, [16, 75, 0, 53, 50], ⟨149, true, (69931/500000)⟩⟩, ⟨.polynomial 69, [28, 78, 92, 19, 63], ⟨247, true, (194403/1000000)⟩⟩, ⟨.polynomial 70, [0, 33, 19, 79, 46], ⟨479, true, (107651/1000000)⟩⟩, ⟨.polynomial 71, [83, 25, 62, 96, 11, 91, 74], ⟨367, true, (75237/500000)⟩⟩, ⟨.polynomial 14, [61, 37, 81, 101, 95, 15, 66], ⟨246, true, (214333/1000000)⟩⟩, ⟨.polynomial 72, [62, 89, 4, 102, 95, 0, 77], ⟨126, true, (122317/1000000)⟩⟩]
def state12 : List Endpoint := [⟨126, true, (122317/1000000)⟩, ⟨246, true, (214333/1000000)⟩, ⟨367, true, (75237/500000)⟩, ⟨479, true, (107651/1000000)⟩, ⟨247, true, (194403/1000000)⟩, ⟨149, true, (69931/500000)⟩, ⟨139, true, (37649/200000)⟩, ⟨129, true, (18101/125000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 73, [63, 23, 5, 33, 96, 4, 50], ⟨49, true, (235891/500000)⟩⟩, ⟨.polynomial 74, [60, 91, 62, 26, 22, 8, 74], ⟨156, true, (265733/1000000)⟩⟩, ⟨.polynomial 15, [70, 73, 65, 89, 99, 90, 103], ⟨147, false, (105179/1000000)⟩⟩, ⟨.polynomial 15, [71, 74, 66, 90, 100, 91, 86], ⟨35, false, (641357/1000000)⟩⟩, ⟨.polynomial 15, [67, 91, 87, 105, 101, 92, 75], ⟨17, true, (339231/1000000)⟩⟩, ⟨.polynomial 15, [68, 92, 88, 106, 102, 93, 73], ⟨345, true, (84773/200000)⟩⟩, ⟨.polynomial 75, [103, 15, 9, 107, 5, 93, 77], ⟨79, true, (293509/1000000)⟩⟩, ⟨.polynomial 16, [68, 94, 89, 95, 90, 74, 78], ⟨167, true, (248701/1000000)⟩⟩]
def state13 : List Endpoint := [⟨167, true, (248701/1000000)⟩, ⟨79, true, (293509/1000000)⟩, ⟨345, true, (84773/200000)⟩, ⟨17, true, (339231/1000000)⟩, ⟨35, false, (641357/1000000)⟩, ⟨147, false, (105179/1000000)⟩, ⟨156, true, (265733/1000000)⟩, ⟨49, true, (235891/500000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨167, true, (248701/1000000)⟩, ⟨79, true, (293509/1000000)⟩, ⟨345, true, (84773/200000)⟩, ⟨17, true, (339231/1000000)⟩, ⟨35, false, (641357/1000000)⟩, ⟨147, false, (105179/1000000)⟩, ⟨156, true, (265733/1000000)⟩, ⟨126, true, (122317/1000000)⟩, ⟨246, true, (214333/1000000)⟩, ⟨367, true, (75237/500000)⟩, ⟨479, true, (107651/1000000)⟩, ⟨247, true, (194403/1000000)⟩, ⟨149, true, (69931/500000)⟩, ⟨139, true, (37649/200000)⟩, ⟨129, true, (18101/125000)⟩, ⟨157, true, (155249/1000000)⟩, ⟨157, false, (2707/8000)⟩, ⟨57, true, (201513/1000000)⟩, ⟨457, true, (95017/1000000)⟩, ⟨347, true, (172693/1000000)⟩, ⟨137, true, (329551/1000000)⟩, ⟨138, true, (137241/1000000)⟩, ⟨234, true, (26921/200000)⟩, ⟨29, true, (18203/125000)⟩, ⟨469, true, (389867/1000000)⟩, ⟨134, true, (579563/1000000)⟩, ⟨279, true, (407421/1000000)⟩, ⟨259, true, (197033/500000)⟩, ⟨239, true, (10579/31250)⟩, ⟨123, true, (12937/40000)⟩, ⟨78, true, (161891/500000)⟩, ⟨168, false, (4844/15625)⟩, ⟨48, true, (370451/1000000)⟩, ⟨13, true, (161897/500000)⟩, ⟨27, true, (60167/200000)⟩, ⟨249, true, (142937/200000)⟩, ⟨179, true, (13953/125000)⟩, ⟨267, true, (22967/200000)⟩, ⟨16, true, (68897/500000)⟩, ⟨579, true, (119247/1000000)⟩, ⟨236, true, (126117/1000000)⟩, ⟨178, false, (431659/1000000)⟩, ⟨279, false, (247991/500000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨79, false, (406779/1000000)⟩, ⟨248, true, (129767/1000000)⟩, ⟨146, true, (203851/500000)⟩, ⟨245, true, (403599/1000000)⟩, ⟨14, true, (493347/1000000)⟩, ⟨17, false, (35481/100000)⟩, ⟨469, false, (27344947063/50000000000)⟩, ⟨349, false, (776828500469/1000000000000)⟩, ⟨345, false, (221664835133/500000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨245, false, (320516308343/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (283548271843/500000000000)⟩, ⟨34, true, (106169363531/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 26, 27, 28, 30, 31, 33, 34, 35, 36, 37, 38, 40, 41, 42, 45, 47, 50, 51, 54, 55, 57, 58, 59, 68, 69, 70, 71, 76, 77, 78, 79, 81, 82, 83, 85, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 100, 101, 102, 103, 104, 105, 106, 108, 109, 110, 111, 112, 113] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 18, [71, 21, 30, 63, 70, 20, 58], ⟨678, true, (38901/250000)⟩⟩, ⟨.polynomial 76, [37, 76, 2, 64, 73, 10, 50], ⟨369, true, (145631/1000000)⟩⟩, ⟨.polynomial 77, [36, 14, 28, 50, 25, 63, 56], ⟨79, true, (147803/500000)⟩⟩, ⟨.polynomial 22, [25, 42, 38, 67, 31, 21, 54], ⟨257, true, (147629/1000000)⟩⟩, ⟨.polynomial 78, [11, 43, 4, 31, 41, 63, 47], ⟨569, true, (22269/100000)⟩⟩, ⟨.polynomial 79, [71, 12, 50, 68, 74, 51, 36], ⟨234, true, (7917/40000)⟩⟩, ⟨.polynomial 80, [0, 6, 31, 43, 35, 66, 60], ⟨367, true, (10501/62500)⟩⟩, ⟨.polynomial 81, [1, 2, 9, 74, 54, 5, 57], ⟨235, true, (130071/500000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (130071/500000)⟩, ⟨367, true, (10501/62500)⟩, ⟨234, true, (7917/40000)⟩, ⟨569, true, (22269/100000)⟩, ⟨257, true, (147629/1000000)⟩, ⟨79, true, (147803/500000)⟩, ⟨369, true, (145631/1000000)⟩, ⟨678, true, (38901/250000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 82, [26, 6, 72, 32, 27, 3, 60], ⟨679, true, (199743/1000000)⟩⟩, ⟨.polynomial 83, [87, 83, 17], ⟨24, true, (400333/1000000)⟩⟩, ⟨.polynomial 84, [85, 81, 3], ⟨37, true, (11063/31250)⟩⟩, ⟨.polynomial 23, [84, 28, 29], ⟨45, true, (38953/100000)⟩⟩, ⟨.polynomial 24, [85, 15, 73], ⟨14, true, (525231/1000000)⟩⟩, ⟨.polynomial 85, [0, 45, 69], ⟨148, true, (44359/125000)⟩⟩, ⟨.polynomial 86, [87, 11, 24], ⟨49, true, (496257/1000000)⟩⟩, ⟨.polynomial 28, [55, 22, 78], ⟨123, true, (170717/500000)⟩⟩]
def state15 : List Endpoint := [⟨123, true, (170717/500000)⟩, ⟨49, true, (496257/1000000)⟩, ⟨148, true, (44359/125000)⟩, ⟨14, true, (525231/1000000)⟩, ⟨45, true, (38953/100000)⟩, ⟨37, true, (11063/31250)⟩, ⟨24, true, (400333/1000000)⟩, ⟨679, true, (199743/1000000)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 29, [27, 12, 34], ⟨245, true, (437049/1000000)⟩⟩, ⟨.polynomial 87, [25, 24, 63], ⟨124, true, (23261/31250)⟩⟩, ⟨.polynomial 88, [86, 25, 24], ⟨125, true, (9621/20000)⟩⟩, ⟨.polynomial 89, [15, 62, 35], ⟨125, false, (148859/200000)⟩⟩, ⟨.polynomial 30, [88, 87, 15], ⟨259, true, (40869/100000)⟩⟩, ⟨.polynomial 31, [28, 58, 21], ⟨127, true, (485853/1000000)⟩⟩, ⟨.polynomial 90, [59, 89, 13], ⟨279, true, (203789/500000)⟩⟩, ⟨.polynomial 32, [42, 43, 84], ⟨134, true, (148811/250000)⟩⟩]
def state16 : List Endpoint := [⟨134, true, (148811/250000)⟩, ⟨279, true, (203789/500000)⟩, ⟨127, true, (485853/1000000)⟩, ⟨259, true, (40869/100000)⟩, ⟨125, false, (148859/200000)⟩, ⟨125, true, (9621/20000)⟩, ⟨124, true, (23261/31250)⟩, ⟨245, true, (437049/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def kept17 : List Endpoint := [⟨134, true, (148811/250000)⟩, ⟨279, true, (203789/500000)⟩, ⟨127, true, (485853/1000000)⟩, ⟨259, true, (40869/100000)⟩, ⟨125, false, (148859/200000)⟩, ⟨125, true, (9621/20000)⟩, ⟨124, true, (23261/31250)⟩, ⟨245, true, (437049/1000000)⟩, ⟨123, true, (170717/500000)⟩, ⟨49, true, (496257/1000000)⟩, ⟨148, true, (44359/125000)⟩, ⟨14, true, (525231/1000000)⟩, ⟨45, true, (38953/100000)⟩, ⟨37, true, (11063/31250)⟩, ⟨24, true, (400333/1000000)⟩, ⟨679, true, (199743/1000000)⟩, ⟨235, true, (130071/500000)⟩, ⟨234, true, (7917/40000)⟩, ⟨257, true, (147629/1000000)⟩, ⟨369, true, (145631/1000000)⟩, ⟨678, true, (38901/250000)⟩, ⟨167, true, (248701/1000000)⟩, ⟨345, true, (84773/200000)⟩, ⟨17, true, (339231/1000000)⟩, ⟨35, false, (641357/1000000)⟩, ⟨147, false, (105179/1000000)⟩, ⟨126, true, (122317/1000000)⟩, ⟨246, true, (214333/1000000)⟩, ⟨479, true, (107651/1000000)⟩, ⟨149, true, (69931/500000)⟩, ⟨139, true, (37649/200000)⟩, ⟨129, true, (18101/125000)⟩, ⟨157, true, (155249/1000000)⟩, ⟨57, true, (201513/1000000)⟩, ⟨13, true, (161897/500000)⟩, ⟨27, true, (60167/200000)⟩, ⟨267, true, (22967/200000)⟩, ⟨16, true, (68897/500000)⟩, ⟨178, false, (431659/1000000)⟩, ⟨279, false, (247991/500000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨79, false, (406779/1000000)⟩, ⟨17, false, (35481/100000)⟩, ⟨345, false, (221664835133/500000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨245, false, (320516308343/500000000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨14, false, (54081/100000)⟩, ⟨13, false, (47250191133/100000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (283548271843/500000000000)⟩, ⟨34, true, (106169363531/250000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked17 : references state16 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38, 39, 41, 57, 58, 61, 62, 65, 66, 67, 68, 73, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104] = some kept17 := by decide +kernel

def steps17 : List Step := [⟨.polynomial 33, [52, 51, 21], ⟨146, true, (434701/1000000)⟩⟩, ⟨.polynomial 91, [52, 29, 16], ⟨469, true, (200197/500000)⟩⟩, ⟨.polynomial 92, [50, 23, 22], ⟨48, true, (80579/200000)⟩⟩, ⟨.polynomial 93, [38, 42], ⟨29, true, (7749/50000)⟩⟩, ⟨.polynomial 36, [16, 52], ⟨145, true, (45901/250000)⟩⟩, ⟨.polynomial 94, [26, 43], ⟨168, true, (1797/12500)⟩⟩, ⟨.polynomial 40, [1], ⟨134, false, (204099/250000)⟩⟩, ⟨.polynomial 41, [29], ⟨135, false, (115227/200000)⟩⟩]
def state17 : List Endpoint := [⟨135, false, (115227/200000)⟩, ⟨134, false, (204099/250000)⟩, ⟨168, true, (1797/12500)⟩, ⟨145, true, (45901/250000)⟩, ⟨29, true, (7749/50000)⟩, ⟨48, true, (80579/200000)⟩, ⟨469, true, (200197/500000)⟩, ⟨146, true, (434701/1000000)⟩] ++ kept17
theorem checked17 : replayWithCorners facts clauses kept17 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [57, 62, 45, 74, 41, 63, 40], ⟨567, true, (12661/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [57, 61, 32, 73, 23, 15], ⟨247, true, (49211/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,9, false⟩, [58, 62, 33, 74, 6, 54, 41], ⟨279, false, (493757/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,4, false⟩, [59, 63, 34, 75, 79, 11], ⟨347, true, (17539/100000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 3,1, false⟩, [60, 64, 35, 76, 46, 5], ⟨137, false, (239967/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,5, false⟩, [61, 65, 36, 77, 25, 8], ⟨457, true, (49279/500000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,8, true⟩, [62, 66, 37, 78, 11, 24], ⟨478, true, (32577/250000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 4,9, false⟩, [63, 67, 38, 79, 24, 44], ⟨479, true, (109389/1000000)⟩⟩]
def state18 : List Endpoint := [⟨479, true, (109389/1000000)⟩, ⟨478, true, (32577/250000)⟩, ⟨457, true, (49279/500000)⟩, ⟨137, false, (239967/500000)⟩, ⟨347, true, (17539/100000)⟩, ⟨279, false, (493757/1000000)⟩, ⟨247, true, (49211/250000)⟩, ⟨567, true, (12661/100000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [63, 10, 77, 53, 87, 24, 76], ⟨236, true, (135721/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,5), 7, 1,9, true⟩, [63, 3, 35, 7, 48, 46, 67], ⟨179, true, (111757/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,1, false⟩, [63, 17, 44, 45, 23, 13], ⟨156, true, (266753/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 5,9, false⟩, [64, 18, 45, 46, 22, 72, 69], ⟨569, true, (6277/25000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 5,9, false⟩, [65, 72, 22, 10, 23, 73, 70], ⟨579, true, (126819/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 0,1, true⟩, [65, 19, 79, 48, 91, 32, 84], ⟨16, true, (70681/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [26, 3, 48, 81, 39, 44, 22], ⟨346, true, (284701/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 7,9, false⟩, [63, 44, 59, 49, 24, 5], ⟨679, true, (103151/500000)⟩⟩]
def state19 : List Endpoint := [⟨679, true, (103151/500000)⟩, ⟨346, true, (284701/1000000)⟩, ⟨16, true, (70681/500000)⟩, ⟨579, true, (126819/1000000)⟩, ⟨569, true, (6277/25000)⟩, ⟨156, true, (266753/1000000)⟩, ⟨179, true, (111757/1000000)⟩, ⟨236, true, (135721/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [13, 0, 82, 60, 26, 55], ⟨126, true, (125189/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [14, 1, 83, 61, 70, 50, 54], ⟨146, false, (489983/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 1,7, false⟩, [15, 2, 84, 62, 66, 8], ⟨167, false, (58911/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,5, true⟩, [70, 13, 82, 15, 94, 39], ⟨57, true, (207787/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,5, true⟩, [71, 14, 83, 16, 44, 35], ⟨257, true, (29903/200000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [72, 15, 84, 17, 12, 56, 88], ⟨267, true, (2559/20000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,4, true⟩, [73, 16, 85, 18, 73], ⟨347, false, (62943/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [74, 17, 86, 19, 61, 60, 81], ⟨179, true, (31001/250000)⟩⟩]
def state20 : List Endpoint := [⟨179, true, (31001/250000)⟩, ⟨347, false, (62943/250000)⟩, ⟨267, true, (2559/20000)⟩, ⟨257, true, (29903/200000)⟩, ⟨57, true, (207787/1000000)⟩, ⟨167, false, (58911/200000)⟩, ⟨146, false, (489983/1000000)⟩, ⟨126, true, (125189/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨179, true, (31001/250000)⟩, ⟨347, false, (62943/250000)⟩, ⟨267, true, (2559/20000)⟩, ⟨257, true, (29903/200000)⟩, ⟨57, true, (207787/1000000)⟩, ⟨167, false, (58911/200000)⟩, ⟨146, false, (489983/1000000)⟩, ⟨126, true, (125189/1000000)⟩, ⟨346, true, (284701/1000000)⟩, ⟨16, true, (70681/500000)⟩, ⟨579, true, (126819/1000000)⟩, ⟨569, true, (6277/25000)⟩, ⟨236, true, (135721/1000000)⟩, ⟨479, true, (109389/1000000)⟩, ⟨478, true, (32577/250000)⟩, ⟨457, true, (49279/500000)⟩, ⟨137, false, (239967/500000)⟩, ⟨347, true, (17539/100000)⟩, ⟨279, false, (493757/1000000)⟩, ⟨247, true, (49211/250000)⟩, ⟨567, true, (12661/100000)⟩, ⟨135, false, (115227/200000)⟩, ⟨134, false, (204099/250000)⟩, ⟨145, true, (45901/250000)⟩, ⟨469, true, (200197/500000)⟩, ⟨146, true, (434701/1000000)⟩, ⟨127, true, (485853/1000000)⟩, ⟨123, true, (170717/500000)⟩, ⟨14, true, (525231/1000000)⟩, ⟨37, true, (11063/31250)⟩, ⟨24, true, (400333/1000000)⟩, ⟨234, true, (7917/40000)⟩, ⟨369, true, (145631/1000000)⟩, ⟨167, true, (248701/1000000)⟩, ⟨345, true, (84773/200000)⟩, ⟨17, true, (339231/1000000)⟩, ⟨35, false, (641357/1000000)⟩, ⟨129, true, (18101/125000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨79, false, (406779/1000000)⟩, ⟨17, false, (35481/100000)⟩, ⟨345, false, (221664835133/500000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨18, false, (54081/100000)⟩, ⟨14, false, (54081/100000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (283548271843/500000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 30, 31, 34, 40, 43, 45, 46, 49, 51, 53, 54, 55, 56, 63, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 6,9, true⟩, [41, 15, 51, 17, 32, 24, 11], ⟨679, true, (240791/1000000)⟩⟩, ⟨.barycentric ⟨(4,1,6), 7, 2,3, false⟩, [7, 34, 48, 49, 32, 28, 13], ⟨237, true, (103169/500000)⟩⟩, ⟨.polynomial 44, [66, 60, 4], ⟨27, true, (6279/20000)⟩⟩, ⟨.polynomial 95, [65, 64, 11], ⟨34, true, (470701/1000000)⟩⟩, ⟨.polynomial 45, [66, 13, 54], ⟨13, true, (163681/500000)⟩⟩, ⟨.polynomial 46, [65, 9, 20], ⟨45, true, (79869/200000)⟩⟩, ⟨.polynomial 48, [50, 15, 63], ⟨168, false, (19153/62500)⟩⟩, ⟨.polynomial 50, [19, 14, 57], ⟨123, true, (35391/100000)⟩⟩]
def state21 : List Endpoint := [⟨123, true, (35391/100000)⟩, ⟨168, false, (19153/62500)⟩, ⟨45, true, (79869/200000)⟩, ⟨13, true, (163681/500000)⟩, ⟨34, true, (470701/1000000)⟩, ⟨27, true, (6279/20000)⟩, ⟨237, true, (103169/500000)⟩, ⟨679, true, (240791/1000000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 51, [20, 62, 40], ⟨239, true, (23397/62500)⟩⟩, ⟨.polynomial 96, [28, 35, 57], ⟨124, true, (775697/1000000)⟩⟩, ⟨.polynomial 52, [65, 64, 21], ⟨259, true, (10927/25000)⟩⟩, ⟨.polynomial 53, [18, 13, 44], ⟨127, true, (6273/12500)⟩⟩, ⟨.polynomial 54, [14, 66, 11], ⟨279, true, (461741/1000000)⟩⟩, ⟨.polynomial 54, [31, 15, 67], ⟨679, false, (272807/1000000)⟩⟩, ⟨.polynomial 57, [61, 27, 13], ⟨469, true, (22159/50000)⟩⟩, ⟨.polynomial 97, [18, 52, 4, 3, 33], ⟨125, true, (122021/250000)⟩⟩]
def state22 : List Endpoint := [⟨125, true, (122021/250000)⟩, ⟨469, true, (22159/50000)⟩, ⟨679, false, (272807/1000000)⟩, ⟨279, true, (461741/1000000)⟩, ⟨127, true, (6273/12500)⟩, ⟨259, true, (10927/25000)⟩, ⟨124, true, (775697/1000000)⟩, ⟨239, true, (23397/62500)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 60, [4, 70, 53, 18, 34], ⟨126, true, (132047/1000000)⟩⟩, ⟨.polynomial 98, [13, 69, 12, 51, 53], ⟨134, true, (624897/1000000)⟩⟩, ⟨.polynomial 99, [13, 69, 47, 70, 54], ⟨137, true, (354739/1000000)⟩⟩, ⟨.polynomial 61, [50, 71, 11, 53, 41], ⟨235, true, (19919/62500)⟩⟩, ⟨.polynomial 6, [50, 68, 80, 10, 65], ⟨247, true, (40447/200000)⟩⟩, ⟨.polynomial 7, [17, 69, 81, 3, 66], ⟨347, true, (188403/1000000)⟩⟩, ⟨.polynomial 63, [16, 70, 82, 45, 67], ⟨457, true, (50123/500000)⟩⟩, ⟨.polynomial 100, [54, 37, 2, 76, 24], ⟨248, true, (8857/50000)⟩⟩]
def state23 : List Endpoint := [⟨248, true, (8857/50000)⟩, ⟨457, true, (50123/500000)⟩, ⟨347, true, (188403/1000000)⟩, ⟨247, true, (40447/200000)⟩, ⟨235, true, (19919/62500)⟩, ⟨137, true, (354739/1000000)⟩, ⟨134, true, (624897/1000000)⟩, ⟨126, true, (132047/1000000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 8, [87, 1, 18, 75, 65], ⟨57, true, (42401/200000)⟩⟩, ⟨.polynomial 101, [5, 48, 9, 59, 46], ⟨245, true, (9213/20000)⟩⟩, ⟨.polynomial 66, [91, 26, 85, 14, 66], ⟨129, true, (164041/1000000)⟩⟩, ⟨.polynomial 102, [72, 48, 22, 50, 9], ⟨15, false, (201213/500000)⟩⟩, ⟨.polynomial 67, [23, 28, 87, 9, 68], ⟨139, true, (6481/31250)⟩⟩, ⟨.polynomial 103, [57, 75, 88, 52, 1], ⟨149, true, (16381/100000)⟩⟩, ⟨.polynomial 104, [39, 0, 89, 55, 75], ⟨169, true, (117571/1000000)⟩⟩, ⟨.polynomial 68, [13, 77, 2, 54, 52], ⟨149, true, (166963/1000000)⟩⟩]
def state24 : List Endpoint := [⟨149, true, (166963/1000000)⟩, ⟨169, true, (117571/1000000)⟩, ⟨149, true, (16381/100000)⟩, ⟨139, true, (6481/31250)⟩, ⟨15, false, (201213/500000)⟩, ⟨129, true, (164041/1000000)⟩, ⟨245, true, (9213/20000)⟩, ⟨57, true, (42401/200000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def kept25 : List Endpoint := [⟨149, true, (166963/1000000)⟩, ⟨169, true, (117571/1000000)⟩, ⟨139, true, (6481/31250)⟩, ⟨129, true, (164041/1000000)⟩, ⟨245, true, (9213/20000)⟩, ⟨57, true, (42401/200000)⟩, ⟨248, true, (8857/50000)⟩, ⟨347, true, (188403/1000000)⟩, ⟨235, true, (19919/62500)⟩, ⟨137, true, (354739/1000000)⟩, ⟨134, true, (624897/1000000)⟩, ⟨126, true, (132047/1000000)⟩, ⟨469, true, (22159/50000)⟩, ⟨679, false, (272807/1000000)⟩, ⟨279, true, (461741/1000000)⟩, ⟨127, true, (6273/12500)⟩, ⟨259, true, (10927/25000)⟩, ⟨124, true, (775697/1000000)⟩, ⟨239, true, (23397/62500)⟩, ⟨168, false, (19153/62500)⟩, ⟨27, true, (6279/20000)⟩, ⟨237, true, (103169/500000)⟩, ⟨179, true, (31001/250000)⟩, ⟨267, true, (2559/20000)⟩, ⟨167, false, (58911/200000)⟩, ⟨346, true, (284701/1000000)⟩, ⟨16, true, (70681/500000)⟩, ⟨579, true, (126819/1000000)⟩, ⟨569, true, (6277/25000)⟩, ⟨137, false, (239967/500000)⟩, ⟨279, false, (493757/1000000)⟩, ⟨567, true, (12661/100000)⟩, ⟨135, false, (115227/200000)⟩, ⟨146, true, (434701/1000000)⟩, ⟨14, true, (525231/1000000)⟩, ⟨37, true, (11063/31250)⟩, ⟨234, true, (7917/40000)⟩, ⟨167, true, (248701/1000000)⟩, ⟨345, true, (84773/200000)⟩, ⟨17, true, (339231/1000000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨79, false, (406779/1000000)⟩, ⟨17, false, (35481/100000)⟩, ⟨345, false, (221664835133/500000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (283548271843/500000000000)⟩]
theorem retainChecked25 : references state24 [0, 1, 3, 5, 6, 7, 8, 10, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 25, 29, 30, 32, 34, 37, 40, 41, 42, 43, 48, 50, 52, 53, 57, 60, 61, 63, 65, 66, 67, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95] = some kept25 := by decide +kernel

def steps25 : List Step := [⟨.polynomial 105, [26, 23, 58, 11, 24], ⟨26, true, (12887/125000)⟩⟩, ⟨.polynomial 106, [24, 13, 56, 49, 14], ⟨246, true, (5989/25000)⟩⟩, ⟨.polynomial 107, [25, 3, 57, 39, 15], ⟨126, true, (34981/250000)⟩⟩, ⟨.polynomial 69, [23, 52, 63, 18, 45], ⟨247, true, (53457/250000)⟩⟩, ⟨.polynomial 108, [24, 26, 43, 18, 44], ⟨79, true, (176649/500000)⟩⟩, ⟨.polynomial 109, [63, 19, 0, 28, 18], ⟨27, true, (80777/250000)⟩⟩, ⟨.polynomial 110, [11, 28, 45, 33, 47], ⟨157, true, (42597/250000)⟩⟩, ⟨.polynomial 111, [28, 0, 22, 59, 36], ⟨257, true, (170499/1000000)⟩⟩]
def state25 : List Endpoint := [⟨257, true, (170499/1000000)⟩, ⟨157, true, (42597/250000)⟩, ⟨27, true, (80777/250000)⟩, ⟨79, true, (176649/500000)⟩, ⟨247, true, (53457/250000)⟩, ⟨126, true, (34981/250000)⟩, ⟨246, true, (5989/25000)⟩, ⟨26, true, (12887/125000)⟩] ++ kept25
theorem checked25 : replayWithCorners facts clauses kept25 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 70, [4, 30, 22, 57, 48], ⟨479, true, (31369/250000)⟩⟩, ⟨.polynomial 112, [32, 0, 23, 57, 22], ⟨247, true, (216257/1000000)⟩⟩, ⟨.polynomial 113, [50, 23, 33, 32, 24], ⟨167, false, (18293/62500)⟩⟩, ⟨.polynomial 114, [59, 38, 2, 42, 24], ⟨457, true, (50733/500000)⟩⟩, ⟨.polynomial 115, [9, 72, 35, 46, 27, 73, 1], ⟨24, true, (108381/250000)⟩⟩, ⟨.polynomial 116, [35, 0, 27, 47, 16, 73, 53], ⟨49, true, (140699/250000)⟩⟩, ⟨.polynomial 117, [37, 0, 28, 75, 69, 74, 27], ⟨24, true, (453069/1000000)⟩⟩, ⟨.polynomial 118, [37, 14, 29, 41, 18, 73, 55], ⟨69, true, (168571/1000000)⟩⟩]
def state26 : List Endpoint := [⟨69, true, (168571/1000000)⟩, ⟨24, true, (453069/1000000)⟩, ⟨49, true, (140699/250000)⟩, ⟨24, true, (108381/250000)⟩, ⟨457, true, (50733/500000)⟩, ⟨167, false, (18293/62500)⟩, ⟨247, true, (216257/1000000)⟩, ⟨479, true, (31369/250000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 119, [17, 21, 44, 55, 63, 74, 57], ⟨156, true, (72981/250000)⟩⟩, ⟨.polynomial 120, [70, 15, 0, 53, 68, 21, 62], ⟨356, true, (269523/1000000)⟩⟩, ⟨.polynomial 14, [52, 41, 67, 17, 78, 15, 60], ⟨246, true, (15819/62500)⟩⟩, ⟨.polynomial 73, [53, 33, 19, 13, 78, 9, 59], ⟨49, true, (571909/1000000)⟩⟩, ⟨.polynomial 121, [67, 10, 20, 12, 70, 35, 50], ⟨145, true, (48227/250000)⟩⟩, ⟨.polynomial 122, [54, 35, 22, 11, 21, 44, 61], ⟨469, true, (55891/125000)⟩⟩, ⟨.polynomial 123, [54, 66, 60, 25, 1, 40, 38], ⟨134, false, (96413/125000)⟩⟩, ⟨.polynomial 15, [65, 66, 57, 75, 83, 76, 86], ⟨147, false, (1999/20000)⟩⟩]
def state27 : List Endpoint := [⟨147, false, (1999/20000)⟩, ⟨134, false, (96413/125000)⟩, ⟨469, true, (55891/125000)⟩, ⟨145, true, (48227/250000)⟩, ⟨49, true, (571909/1000000)⟩, ⟨246, true, (15819/62500)⟩, ⟨356, true, (269523/1000000)⟩, ⟨156, true, (72981/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨147, false, (1999/20000)⟩, ⟨134, false, (96413/125000)⟩, ⟨469, true, (55891/125000)⟩, ⟨145, true, (48227/250000)⟩, ⟨49, true, (571909/1000000)⟩, ⟨246, true, (15819/62500)⟩, ⟨356, true, (269523/1000000)⟩, ⟨69, true, (168571/1000000)⟩, ⟨24, true, (453069/1000000)⟩, ⟨457, true, (50733/500000)⟩, ⟨247, true, (216257/1000000)⟩, ⟨479, true, (31369/250000)⟩, ⟨27, true, (80777/250000)⟩, ⟨126, true, (34981/250000)⟩, ⟨149, true, (166963/1000000)⟩, ⟨139, true, (6481/31250)⟩, ⟨248, true, (8857/50000)⟩, ⟨347, true, (188403/1000000)⟩, ⟨235, true, (19919/62500)⟩, ⟨137, true, (354739/1000000)⟩, ⟨134, true, (624897/1000000)⟩, ⟨679, false, (272807/1000000)⟩, ⟨279, true, (461741/1000000)⟩, ⟨259, true, (10927/25000)⟩, ⟨124, true, (775697/1000000)⟩, ⟨168, false, (19153/62500)⟩, ⟨237, true, (103169/500000)⟩, ⟨179, true, (31001/250000)⟩, ⟨267, true, (2559/20000)⟩, ⟨346, true, (284701/1000000)⟩, ⟨579, true, (126819/1000000)⟩, ⟨135, false, (115227/200000)⟩, ⟨146, true, (434701/1000000)⟩, ⟨14, true, (525231/1000000)⟩, ⟨37, true, (11063/31250)⟩, ⟨127, false, (553549/1000000)⟩, ⟨17, false, (35481/100000)⟩, ⟨345, false, (221664835133/500000000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (283548271843/500000000000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 8, 9, 12, 14, 15, 18, 21, 24, 26, 30, 31, 32, 33, 34, 37, 38, 40, 41, 43, 45, 46, 47, 49, 51, 56, 57, 58, 59, 64, 66, 67, 68, 69, 70, 71, 72, 73, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 15, [36, 37, 33, 45, 53, 46, 43], ⟨35, false, (609473/1000000)⟩⟩, ⟨.polynomial 15, [34, 46, 44, 56, 54, 47, 38], ⟨17, true, (1081/3125)⟩⟩, ⟨.polynomial 16, [34, 47, 44, 48, 45, 8, 39], ⟨167, true, (52901/200000)⟩⟩, ⟨.polynomial 124, [31, 18, 25, 47, 51, 22, 24], ⟨123, true, (375607/1000000)⟩⟩, ⟨.polynomial 125, [18, 58, 56, 33, 8, 48, 44], ⟨369, true, (176017/1000000)⟩⟩, ⟨.polynomial 126, [60, 48, 50, 38, 39, 8, 6], ⟨57, true, (220249/1000000)⟩⟩, ⟨.polynomial 127, [24, 49, 51, 30, 32, 9, 7], ⟨257, true, (183563/1000000)⟩⟩, ⟨.polynomial 128, [56, 50, 35, 10, 0, 39, 46], ⟨567, true, (130313/1000000)⟩⟩]
def state28 : List Endpoint := [⟨567, true, (130313/1000000)⟩, ⟨257, true, (183563/1000000)⟩, ⟨57, true, (220249/1000000)⟩, ⟨369, true, (176017/1000000)⟩, ⟨123, true, (375607/1000000)⟩, ⟨167, true, (52901/200000)⟩, ⟨17, true, (1081/3125)⟩, ⟨35, false, (609473/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 78, [21, 38, 5, 31, 36, 49, 43], ⟨569, true, (52481/200000)⟩⟩, ⟨.polynomial 79, [56, 22, 25, 53, 59, 41, 34], ⟨234, true, (228143/1000000)⟩⟩, ⟨.polynomial 80, [0, 7, 30, 38, 6, 52, 49], ⟨367, true, (100927/500000)⟩⟩, ⟨.polynomial 129, [42, 32, 52, 0, 26, 3, 8], ⟨359, false, (421071/1000000)⟩⟩, ⟨.polynomial 130, [11, 33, 57, 19, 6, 7, 3], ⟨37, false, (8523/20000)⟩⟩, ⟨.polynomial 82, [22, 8, 58, 15, 30, 4, 50], ⟨679, true, (245597/1000000)⟩⟩, ⟨.polynomial 131, [26, 12, 49], ⟨12, true, (115479/1000000)⟩⟩, ⟨.polynomial 84, [69, 2, 66], ⟨367, false, (4803/20000)⟩⟩]
def state29 : List Endpoint := [⟨367, false, (4803/20000)⟩, ⟨12, true, (115479/1000000)⟩, ⟨679, true, (245597/1000000)⟩, ⟨37, false, (8523/20000)⟩, ⟨359, false, (421071/1000000)⟩, ⟨367, true, (100927/500000)⟩, ⟨234, true, (228143/1000000)⟩, ⟨569, true, (52481/200000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def kept30 : List Endpoint := [⟨367, false, (4803/20000)⟩, ⟨12, true, (115479/1000000)⟩, ⟨679, true, (245597/1000000)⟩, ⟨359, false, (421071/1000000)⟩, ⟨167, true, (52901/200000)⟩, ⟨17, true, (1081/3125)⟩, ⟨147, false, (1999/20000)⟩, ⟨246, true, (15819/62500)⟩, ⟨24, true, (453069/1000000)⟩, ⟨247, true, (216257/1000000)⟩, ⟨479, true, (31369/250000)⟩, ⟨126, true, (34981/250000)⟩, ⟨149, true, (166963/1000000)⟩, ⟨279, true, (461741/1000000)⟩, ⟨179, true, (31001/250000)⟩, ⟨267, true, (2559/20000)⟩, ⟨146, true, (434701/1000000)⟩, ⟨127, false, (553549/1000000)⟩, ⟨249, false, (831173/1000000)⟩, ⟨124, false, (868109/1000000)⟩, ⟨14, false, (54081/100000)⟩, ⟨159, true, (93/1000)⟩, ⟨467, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨135, true, (278335164867/500000000000)⟩, ⟨269, true, (93/1000)⟩, ⟨47, true, (93/1000)⟩]
theorem retainChecked30 : references state29 [0, 1, 2, 4, 13, 14, 16, 21, 24, 26, 27, 29, 30, 38, 43, 44, 48, 51, 54, 55, 56, 57, 58, 59, 60, 62, 64, 69] = some kept30 := by decide +kernel

def steps30 : List Step := [⟨.polynomial 87, [7, 11, 16], ⟨124, true, (827729/1000000)⟩⟩, ⟨.polynomial 132, [10, 19, 11], ⟨279, false, (3059/6250)⟩⟩, ⟨.polynomial 132, [11, 15, 12], ⟨249, true, (401737/500000)⟩⟩, ⟨.polynomial 31, [14, 18, 7], ⟨127, true, (532379/1000000)⟩⟩, ⟨.polynomial 31, [15, 21, 19], ⟨167, false, (11427/40000)⟩⟩, ⟨.polynomial 133, [1, 3, 19], ⟨129, true, (166943/1000000)⟩⟩, ⟨.polynomial 90, [21, 32, 8], ⟨279, true, (466547/1000000)⟩⟩, ⟨.polynomial 134, [32, 10, 28], ⟨139, true, (228599/1000000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (228599/1000000)⟩, ⟨279, true, (466547/1000000)⟩, ⟨129, true, (166943/1000000)⟩, ⟨167, false, (11427/40000)⟩, ⟨127, true, (532379/1000000)⟩, ⟨249, true, (401737/500000)⟩, ⟨279, false, (3059/6250)⟩, ⟨124, true, (827729/1000000)⟩] ++ kept30
theorem checked30 : replayWithCorners facts clauses kept30 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 135, [32, 8, 3], ⟨137, false, (17313/40000)⟩⟩, ⟨.polynomial 33, [32, 31, 13], ⟨146, true, (90101/200000)⟩⟩, ⟨.polynomial 136, [2, 1], ⟨179, true, (3297/25000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,4, false⟩, [31, 34, 16, 38, 19, 10], ⟨247, true, (220251/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,1), 7, 2,1, false⟩, [32, 35, 17, 39, 13, 31], ⟨127, false, (137421/250000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 4,9, false⟩, [32, 3, 24, 20, 10, 25], ⟨469, true, (232821/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 7, 4,9, false⟩, [33, 37, 10, 2, 11, 26], ⟨479, true, (32109/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [33, 1, 41, 22, 14, 9], ⟨126, true, (143451/1000000)⟩⟩]
def state31 : List Endpoint := [⟨126, true, (143451/1000000)⟩, ⟨479, true, (32109/250000)⟩, ⟨469, true, (232821/500000)⟩, ⟨127, false, (137421/250000)⟩, ⟨247, true, (220251/1000000)⟩, ⟨179, true, (3297/25000)⟩, ⟨146, true, (90101/200000)⟩, ⟨137, false, (17313/40000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 2,9, false⟩, [34, 1, 9, 4, 34], ⟨279, false, (241243/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 7,9, false⟩, [4, 21, 32, 1, 10, 6], ⟨679, true, (255197/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [1, 0, 44, 33, 37, 24, 30], ⟨146, false, (111389/250000)⟩⟩]
def state32 : List Endpoint := [⟨146, false, (111389/250000)⟩, ⟨679, true, (255197/1000000)⟩, ⟨279, false, (241243/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRppmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ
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
  have hkept28 := retain_endpoints hstate27 retainChecked28
  have hstate28 := replayWithCorners_sound hs hx hr hkept28 checked28
  have hstate29 := replayWithCorners_sound hs hx hr hstate28 checked29
  have hkept30 := retain_endpoints hstate29 retainChecked30
  have hstate30 := replayWithCorners_sound hs hx hr hkept30 checked30
  have hstate31 := replayWithCorners_sound hs hx hr hstate30 checked31
  have hstate32 := replayWithCorners_sound hs hx hr hstate31 checked32
  exact false_of_endpoints (index := areaIndex (4,1,6))
    (l := 9) (u := 0) (low := (90101/200000)) (high := (111389/250000))
    hstate32 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds true (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRppmmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rppmmpm
