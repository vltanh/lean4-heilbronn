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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFlowyBoundsRmpmmp

/-! The scalar contradiction of the AB/EF route Rmpmmppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmmppm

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

def facts : List SFact := [Bracket.fact (3,9,7) false, Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,5) true, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-9933693933/31250000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((-2942926977/50000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-5417309471/40000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((1627634696667/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-157578340113/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-103519364167/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-2220673113269/62750000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((2809063887/245117187500))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-1502877409/10000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 6 9 true
            [(1,[6, 13]), (-1,[2, 13]), (-1,[7, 12]), (1,[2, 7])] ((15999850063/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-28042046687/250000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-188021724821/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-48181041889/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,6,8) true) := by
    apply Bracket.fact_intro (1,6,8) true
    have hl := p.domain.abs_clearance (a := 1) (b := 6) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 1 6 8 false
            [(-1,[6, 11]), (1,[5, 6]), (1,[7, 10]), (-1,[5, 10])] ((41050032669/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,6,8) true) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((8979314431/500000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb15 := (Bracket.fact (1,7,8) false) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  have hf15 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((-10081256033/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb16 := (Bracket.fact (6,8,9) true) :: tb15
  have ht16 : AllHold (SFact.Holds W) tb16 :=
    List.forall_mem_cons.mpr ⟨hf15,ht15⟩
  let tb18 := (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,0,4) true) :: tb16
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩]) ht16 (by rfl)
  have hf18 : SFact.Holds W (Bracket.fact (0,4,6) false) := by
    have hout : ¬ InTriangle (W 6) (V 0) (V 4) (V 5) := by
      intro hfar
      have hnear := hc.triangle_at_exit hQ (by simp) (by change V 5 ∈ _; simp) hfar
      have hc := p.two_triangle_cost (i := 0) (j := 4) (k := 5) (by decide) (by decide) (by decide) hfar hnear
      have hcap := p.long_triangle_caps.1
      exact (hcap.trans (by norm_num : (69/100:ℝ) < 347/500)).not_ge hc
    have h := negative_of_triangle_outside hout
      (p.actual_noncollinear 0 4 6 (by decide) (by decide) (by decide))
      (Bracket.read_sound (b := (4,5,6)) (sg := true) ht18 (by decide)) (Bracket.read_sound (b := (5,0,6)) (sg := true) ht18 (by decide))
    apply Bracket.fact_intro (0,4,6) false
    exact h
  let tb19 := (Bracket.fact (0,4,6) false) :: tb18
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
  have hf21 : SFact.Holds W (Bracket.fact (3,9,7) false) := by
    apply Bracket.fact_intro (3,9,7) false
    change sarea (W 3) (W 9) (W 7) < 0
    by_contra! hn
    have hne := p.actual_noncollinear 3 9 7 (by decide) (by decide) (by decide)
    have hp : OrientHolds true (Bracket.eval W (3,9,7)) :=
      lt_of_le_of_ne hn hne.symm
    let ts := (Bracket.fact (3,9,7) true) :: tb21
    have hts : AllHold (SFact.Holds W) ts :=
      List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,9,7) true hp,ht21⟩
    have hl := p.domain.triangle_checked (t := (2,3,9)) (sg := true) (ps := [6, 7]) hts (by decide +kernel)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 9 true
          [(1,[2, 13]), (-1,[1, 13])] ((168801/250000))
          (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
          (by decide +kernel) (by decide +kernel) hbox
    norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,sgArea,quadArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hl hu
    nlinarith only [hl,hu]
  let tb22 := (Bracket.fact (3,9,7) false) :: tb21
  have ht22 : AllHold (SFact.Holds W) tb22 :=
    List.forall_mem_cons.mpr ⟨hf21,ht21⟩
  exact ht22

def seeds : List Endpoint := [⟨469, false, (525168023571/1000000000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨139, false, (309065478599/500000000000)⟩, ⟨135, false, (13246/15625)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨69, false, (9250494231/31250000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨14, false, (32827/62500)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨39, false, (734533762457/1000000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨34, false, (2220585827/3125000000)⟩, ⟨26, false, (26469152841/125000000000)⟩, ⟨25, false, (159456947917/250000000000)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨349, true, (296366907577/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (109828093643/500000000000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨345, true, (2379/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5479118621/12500000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (904414173/3125000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨29, true, (28874569/195312500)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (7589674003/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,6,9) false (525168023571/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 6 9 false
              [(-1,[6, 13]), (1,[3, 6]), (1,[13]), (1,[7, 12]), (-1,[7]), (-1,[3, 12])] ((525168023571/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,1,9) false (413304891207/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((413304891207/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (3525908547/8000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((3525908547/8000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (1863315779/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((1863315779/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (309065478599/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((309065478599/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (13246/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((13246/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,5,8) false (604883799/781250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 8 false
              [(-1,[4, 11]), (1,[1, 11]), (1,[10]), (-1,[1])] ((604883799/781250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (41373/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((41373/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (21065094193/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((21065094193/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (3177056343/5000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((3177056343/5000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (168801/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((168801/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (145572463191/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((145572463191/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (168801/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((168801/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (126214026909/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((126214026909/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,8,9) true (765369047321/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 8 9 true
              [(1,[10, 13]), (-1,[0, 10]), (-1,[11, 12]), (1,[0, 12])] ((765369047321/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,6,9) true (9250494231/31250000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 6 9 true
              [(1,[6, 13]), (-1,[0, 6]), (-1,[7, 12]), (1,[0, 12])] ((9250494231/31250000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,1,8) false (32827/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 1 8 false
              [(1,[5, 10]), (-1,[0, 10])] ((32827/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (13009574323/15625000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((13009574323/15625000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (15894038429/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((15894038429/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (610813/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((610813/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (32827/62500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((32827/62500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (14368994147/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((14368994147/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (734533762457/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((734533762457/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (217413221/488281250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((217413221/488281250))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (13246/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((13246/15625))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (2220585827/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((2220585827/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,6) true (26469152841/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 6 true
              [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6])] ((26469152841/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (159456947917/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((159456947917/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (15185591293/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((15185591293/25000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (564919067529/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-564919067529/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,9) true (296366907577/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 9 false
              [(-1,[13]), (1,[2, 13]), (1,[3, 12]), (-1,[2, 3])] ((-296366907577/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,6) true (109828093643/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-109828093643/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (2042934221/3906250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-2042934221/3906250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (2379/15625) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-2379/15625))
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
    floor_seed hs (2,5,1) true (5479118621/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-5479118621/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (150817046687/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-150817046687/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (904414173/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-904414173/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (214729549773/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-214729549773/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,9) true (28874569/195312500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 9 false
              [(-1,[1, 13]), (1,[0, 1]), (-1,[0, 12])] ((-28874569/195312500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,2,8) true (177611776567/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 8 false
              [(-1,[1, 11]), (1,[0, 1]), (-1,[0, 10])] ((-177611776567/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,2,5) true (7589674003/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 2 5 false
              [(-1,[1]), (1,[0, 1]), (-1,[0, 4])] ((-7589674003/25000000000))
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
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(1,[457, 179]), (-1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.six 0 6 2 4 1 9
def clause : Clause := [[(1,[124, 69]), (-1,[149, 26]), (-1,[129, 46]), (-1,[249, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [[(-1,[123, 68]), (-1,[136, 28]), (-1,[126, 38]), (1,[236, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 6 4 1 7 9
def clause : Clause := [[(-1,[147, 269]), (1,[179, 246]), (-1,[479, 126]), (-1,[149, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(-1,[567, 149]), (1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,6,9)
def clause : Clause := [[(1,[26]), (1,[69]), (-1,[29]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.affine (0,4,7,9)
def clause : Clause := [[(-1,[47]), (-1,[79]), (1,[49]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (3,4,7,9)
def clause : Clause := [[(-1,[347]), (-1,[379]), (1,[349]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C46

namespace C47
def rel : Relation := Relation.supportPent (9,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,4,8,3,2) false
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C49

namespace C50
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C50

namespace C51
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C51

namespace C52
def terms : SignedPoly := [((-10137/20000),[]), (1,[(9,2,4)]), (1,[(2,6,7)]), (1,[(4,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.fan (0,4,9) 7
def clause : Clause := [[(1,[49]), (-1,[47]), (-1,[479]), (-1,[79])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,3,4,1,9⟩
def clause : Clause := [[(-1,[34, 19]), (-1,[13, 49]), (1,[39, 14])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨2,0,6,7,9⟩
def clause : Clause := [[(1,[26, 279]), (-1,[27, 269]), (-1,[29, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨2,4,6,7,9⟩
def clause : Clause := [[(1,[246, 279]), (-1,[247, 269]), (-1,[249, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨4,0,1,7,9⟩
def clause : Clause := [[(-1,[14, 479]), (1,[47, 149]), (-1,[49, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(1,[246, 569]), (-1,[256, 469]), (-1,[269, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.plucker ⟨7,2,3,4,5⟩
def clause : Clause := [[(1,[237, 457]), (-1,[247, 357]), (-1,[257, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (-1,[479, 25]), (1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(-1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 9 0 5 6 7
def clause : Clause := [[(1,[56, 279]), (-1,[567, 29]), (-1,[67, 259]), (-1,[57, 269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 4 6 0 3 1 9
def clause : Clause := [[(-1,[13, 469]), (-1,[139, 46]), (-1,[19, 346]), (1,[39, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 4 7 0 2 1 9
def clause : Clause := [[(-1,[12, 479]), (1,[129, 47]), (-1,[19, 247]), (-1,[29, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.six 5 7 3 1 6 9
def clause : Clause := [[(-1,[136, 579]), (-1,[169, 357]), (1,[369, 157]), (-1,[139, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(-1,[25]), (1,[57]), (1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (0,2,6,7)
def clause : Clause := [[(-1,[26]), (-1,[67]), (1,[27]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨0,4,1,8,9⟩
def clause : Clause := [[(1,[14, 89]), (-1,[48, 19]), (-1,[49, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨6,0,2,7,9⟩
def clause : Clause := [[(1,[26, 679]), (-1,[67, 269]), (-1,[69, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨6,0,4,1,9⟩
def clause : Clause := [[(-1,[46, 169]), (-1,[16, 469]), (1,[69, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨6,0,5,7,9⟩
def clause : Clause := [[(1,[56, 679]), (-1,[67, 569]), (-1,[69, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨6,2,3,7,9⟩
def clause : Clause := [[(1,[236, 679]), (-1,[267, 369]), (-1,[269, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.plucker ⟨6,2,4,7,9⟩
def clause : Clause := [[(1,[246, 679]), (-1,[267, 469]), (-1,[269, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.plucker ⟨6,3,5,1,9⟩
def clause : Clause := [[(-1,[356, 169]), (-1,[136, 569]), (1,[369, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(1,[457, 679]), (-1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 2 9 3 4 1 7
def clause : Clause := [[(-1,[134, 279]), (-1,[147, 239]), (1,[137, 249]), (-1,[347, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 5 6 4 1 7 9
def clause : Clause := [[(-1,[147, 569]), (1,[179, 456]), (-1,[479, 156]), (-1,[149, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 6 7 0 4 1 9
def clause : Clause := [[(-1,[14, 679]), (-1,[149, 67]), (-1,[19, 467]), (1,[49, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 7 9 0 2 4 1
def clause : Clause := [[(-1,[24, 179]), (1,[124, 79]), (-1,[14, 279]), (-1,[12, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.affine (4,6,8,9)
def clause : Clause := [[(-1,[468]), (1,[489]), (-1,[469]), (1,[689])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.supportQuad (9,2,7,5) [6] true 0
def clause : Clause := [(rel.index facts true).getD []]
end C122

namespace C123
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C123

namespace C124
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C124

namespace C125
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.fan (2,4,9) 6
def clause : Clause := [[(1,[249]), (-1,[246]), (-1,[469]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨4,0,1,8,9⟩
def clause : Clause := [[(-1,[14, 489]), (-1,[48, 149]), (1,[49, 148])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨6,0,2,5,7⟩
def clause : Clause := [[(-1,[26, 567]), (1,[56, 267]), (-1,[67, 256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨6,4,5,7,9⟩
def clause : Clause := [[(1,[456, 679]), (-1,[467, 569]), (-1,[469, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨7,0,2,4,9⟩
def clause : Clause := [[(-1,[27, 479]), (-1,[47, 279]), (1,[79, 247])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨7,0,5,6,9⟩
def clause : Clause := [[(1,[57, 679]), (-1,[67, 579]), (-1,[79, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 0 4 5 6 7 9
def clause : Clause := [[(-1,[567, 49]), (1,[679, 45]), (-1,[579, 46]), (-1,[569, 47])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 2 5 0 4 1 9
def clause : Clause := [[(-1,[14, 259]), (-1,[149, 25]), (-1,[19, 245]), (1,[49, 125])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 2 9 4 5 6 7
def clause : Clause := [[(1,[456, 279]), (-1,[567, 249]), (-1,[467, 259]), (-1,[457, 269])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 3 6 0 1 7 9
def clause : Clause := [[(1,[17, 369]), (-1,[179, 36]), (-1,[79, 136]), (-1,[19, 367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 5 6 0 4 1 9
def clause : Clause := [[(-1,[14, 569]), (-1,[149, 56]), (-1,[19, 456]), (1,[49, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.six 5 7 3 4 1 8
def clause : Clause := [[(1,[134, 578]), (-1,[148, 357]), (-1,[138, 457]), (-1,[348, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.six 1 7 0 4 5 6
def clause : Clause := [[(1,[45, 167]), (-1,[456, 17]), (-1,[56, 147]), (-1,[46, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.affine (2,5,7,9)
def clause : Clause := [[(-1,[257]), (1,[279]), (-1,[259]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.affine (4,5,6,9)
def clause : Clause := [[(-1,[456]), (1,[469]), (1,[459]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(1,[457]), (-1,[479]), (-1,[459]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.fan (2,1,7) 6
def clause : Clause := [[(1,[127]), (-1,[126]), (-1,[167]), (-1,[267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨2,1,6,7,9⟩
def clause : Clause := [[(1,[126, 279]), (-1,[127, 269]), (-1,[129, 267])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨4,0,1,6,9⟩
def clause : Clause := [[(-1,[14, 469]), (-1,[46, 149]), (1,[49, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨4,1,6,7,9⟩
def clause : Clause := [[(-1,[146, 479]), (-1,[147, 469]), (1,[149, 467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨6,2,3,4,1⟩
def clause : Clause := [[(1,[236, 146]), (-1,[246, 136]), (-1,[126, 346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨6,2,3,5,7⟩
def clause : Clause := [[(-1,[236, 567]), (-1,[256, 367]), (1,[267, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨6,2,4,5,7⟩
def clause : Clause := [[(-1,[246, 567]), (-1,[256, 467]), (1,[267, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨6,3,4,5,8⟩
def clause : Clause := [[(1,[346, 568]), (-1,[356, 468]), (-1,[368, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨6,3,4,1,9⟩
def clause : Clause := [[(-1,[346, 169]), (-1,[136, 469]), (1,[369, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨6,3,4,8,9⟩
def clause : Clause := [[(1,[346, 689]), (-1,[368, 469]), (-1,[369, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨6,3,5,7,9⟩
def clause : Clause := [[(1,[356, 679]), (-1,[367, 569]), (-1,[369, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨6,3,1,8,9⟩
def clause : Clause := [[(-1,[136, 689]), (-1,[368, 169]), (1,[369, 168])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨6,4,1,8,9⟩
def clause : Clause := [[(1,[146, 689]), (-1,[468, 169]), (-1,[469, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.plucker ⟨6,4,7,8,9⟩
def clause : Clause := [[(-1,[467, 689]), (-1,[468, 679]), (1,[469, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.plucker ⟨6,5,7,8,9⟩
def clause : Clause := [[(-1,[567, 689]), (1,[568, 679]), (-1,[569, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(1,[47, 179]), (-1,[17, 479]), (-1,[79, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.plucker ⟨7,3,5,6,8⟩
def clause : Clause := [[(-1,[357, 678]), (1,[367, 578]), (-1,[378, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel false (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel true (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel true (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (9,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,4,8,3,2) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C49.terms (by
      have h := p.upper_area.2
      norm_num [C49.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C50.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C50.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C51.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C51.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C52.terms (by
      have hS := p.triangle_spread (i := 6) (j := 1) (k := 4) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 9) (b := 2) (c := 4) (x := 7) hs (by decide +kernel)) (Or.inl ⟨Bracket.read_sound (b := (6,7,9)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 2)|+|sarea (W 6) (W 7) (W 4)| ≤ sarea (W 9) (W 2) (W 4) at hS
      have hb : sarea (W 6) (W 7) (W 2) < 0 := Bracket.read_sound (b := (6,7,2)) (sg := false) hs (by decide +kernel)
      have hc : sarea (W 6) (W 7) (W 4) < 0 := Bracket.read_sound (b := (6,7,4)) (sg := false) hs (by decide +kernel)
      rw [abs_of_neg hb,abs_of_neg hc] at hS
      norm_num [C52.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 2) (W 6) (W 7),sarea_cycle (W 4) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel true (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel true (by decide) (by decide +kernel)),
    (by rw [← C60.index_eq]; exact equation_clause hs C60.rel true (by decide) (by decide +kernel)),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel true (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel true (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel true (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel false (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel true (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel false (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel false (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel false (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel false (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel false (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (9,2,7,5) [6] true 0 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C124.terms (by
      have h := p.upper_area.1
      norm_num [C124.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel false (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel false (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel true (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel true (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel false (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel false (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel true (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel true (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel true (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel false (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel true (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel false (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel true (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [12, 54, 42], ⟨237, false, (122301/250000)⟩⟩, ⟨.polynomial 1, [4, 38, 35], ⟨157, false, (291009/1000000)⟩⟩, ⟨.polynomial 2, [3, 36, 34], ⟨179, false, (45461/200000)⟩⟩, ⟨.polynomial 3, [71, 64, 70, 68, 22], ⟨56, true, (14973/100000)⟩⟩, ⟨.polynomial 4, [82, 45, 75, 63, 16], ⟨38, true, (54199/500000)⟩⟩, ⟨.polynomial 5, [76, 51, 0, 54, 30], ⟨358, true, (22811/200000)⟩⟩, ⟨.polynomial 6, [66, 52, 65, 54, 19], ⟨138, true, (29547/200000)⟩⟩, ⟨.polynomial 7, [65, 39, 64, 41, 8], ⟨247, true, (58381/200000)⟩⟩]
def state0 : List Endpoint := [⟨247, true, (58381/200000)⟩, ⟨138, true, (29547/200000)⟩, ⟨358, true, (22811/200000)⟩, ⟨38, true, (54199/500000)⟩, ⟨56, true, (14973/100000)⟩, ⟨179, false, (45461/200000)⟩, ⟨157, false, (291009/1000000)⟩, ⟨237, false, (122301/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [56, 40, 53, 42, 9], ⟨347, true, (11523/62500)⟩⟩, ⟨.polynomial 9, [86, 51, 80, 63, 21], ⟨57, true, (137403/1000000)⟩⟩, ⟨.polynomial 10, [66, 52, 64, 54, 8], ⟨235, true, (64123/200000)⟩⟩, ⟨.polynomial 10, [67, 53, 65, 55, 23], ⟨157, true, (138183/1000000)⟩⟩, ⟨.polynomial 11, [82, 45, 75, 60, 32], ⟨139, true, (120403/500000)⟩⟩, ⟨.polynomial 12, [83, 44, 76, 57, 17], ⟨15, true, (12697/100000)⟩⟩, ⟨.polynomial 13, [48, 43, 46, 2, 11], ⟨457, true, (47293/500000)⟩⟩, ⟨.polynomial 14, [89, 9, 80, 74, 21], ⟨38, true, (27381/250000)⟩⟩]
def state1 : List Endpoint := [⟨38, true, (27381/250000)⟩, ⟨457, true, (47293/500000)⟩, ⟨15, true, (12697/100000)⟩, ⟨139, true, (120403/500000)⟩, ⟨157, true, (138183/1000000)⟩, ⟨235, true, (64123/200000)⟩, ⟨57, true, (137403/1000000)⟩, ⟨347, true, (11523/62500)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [0, 52, 81, 62, 35], ⟨358, true, (122341/1000000)⟩⟩, ⟨.polynomial 16, [90, 50, 80, 74, 35], ⟨129, true, (41599/250000)⟩⟩, ⟨.polynomial 17, [58, 83, 57, 4, 11, 14, 42], ⟨168, true, (29039/250000)⟩⟩, ⟨.polynomial 18, [52, 94, 1, 86, 76, 83, 27], ⟨69, true, (125757/1000000)⟩⟩, ⟨.polynomial 19, [80, 81, 60, 94, 72, 4, 36], ⟨236, true, (50121/500000)⟩⟩, ⟨.polynomial 20, [55, 74, 53, 77, 54, 75, 30], ⟨179, true, (4557/31250)⟩⟩, ⟨.polynomial 21, [56, 72, 54, 74, 55, 73, 19], ⟨246, true, (761/4000)⟩⟩, ⟨.polynomial 22, [71, 73, 63, 80, 70, 5, 33], ⟨146, true, (44351/200000)⟩⟩]
def state2 : List Endpoint := [⟨146, true, (44351/200000)⟩, ⟨246, true, (761/4000)⟩, ⟨179, true, (4557/31250)⟩, ⟨236, true, (50121/500000)⟩, ⟨69, true, (125757/1000000)⟩, ⟨168, true, (29039/250000)⟩, ⟨129, true, (41599/250000)⟩, ⟨358, true, (122341/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [91, 17, 85, 72, 90, 64, 47], ⟨468, true, (39673/200000)⟩⟩, ⟨.polynomial 24, [80, 12, 75, 69, 78, 65, 36], ⟨569, true, (86623/500000)⟩⟩, ⟨.polynomial 25, [59, 5, 8, 73, 83, 66, 34], ⟨369, true, (153167/1000000)⟩⟩, ⟨.polynomial 26, [16, 61, 69, 85, 81, 75, 30], ⟨237, true, (282089/1000000)⟩⟩, ⟨.polynomial 27, [71, 62, 58, 76, 70, 4, 31], ⟨367, true, (99797/500000)⟩⟩, ⟨.polynomial 28, [59, 62, 58, 5, 3, 63, 32], ⟨679, true, (65703/500000)⟩⟩, ⟨.polynomial 29, [101, 64, 16, 21, 100, 15, 35], ⟨47, true, (33719/250000)⟩⟩, ⟨.polynomial 30, [102, 9, 17, 69, 101, 60, 36], ⟨79, true, (163913/1000000)⟩⟩]
def state3 : List Endpoint := [⟨79, true, (163913/1000000)⟩, ⟨47, true, (33719/250000)⟩, ⟨679, true, (65703/500000)⟩, ⟨367, true, (99797/500000)⟩, ⟨237, true, (282089/1000000)⟩, ⟨369, true, (153167/1000000)⟩, ⟨569, true, (86623/500000)⟩, ⟨468, true, (39673/200000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [107, 99, 9], ⟨24, true, (301/800)⟩⟩, ⟨.polynomial 32, [59, 48, 83], ⟨29, false, (41477/100000)⟩⟩, ⟨.polynomial 33, [103, 96, 5], ⟨37, true, (192797/500000)⟩⟩, ⟨.polynomial 34, [4, 25, 20], ⟨45, true, (73373/200000)⟩⟩, ⟨.polynomial 35, [103, 97, 11], ⟨48, true, (76873/200000)⟩⟩, ⟨.polynomial 36, [6, 5, 69], ⟨49, true, (391789/1000000)⟩⟩, ⟨.polynomial 37, [102, 99, 19], ⟨18, true, (75539/250000)⟩⟩, ⟨.polynomial 38, [11, 93, 81], ⟨235, true, (468089/1000000)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (468089/1000000)⟩, ⟨18, true, (75539/250000)⟩, ⟨49, true, (391789/1000000)⟩, ⟨48, true, (76873/200000)⟩, ⟨45, true, (73373/200000)⟩, ⟨37, true, (192797/500000)⟩, ⟨29, false, (41477/100000)⟩, ⟨24, true, (301/800)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [32, 94, 25], ⟨245, true, (479491/1000000)⟩⟩, ⟨.polynomial 40, [33, 48, 73], ⟨279, false, (88511/200000)⟩⟩, ⟨.polynomial 41, [97, 92, 16], ⟨259, true, (179623/500000)⟩⟩, ⟨.polynomial 42, [94, 93, 13], ⟨279, true, (158703/500000)⟩⟩, ⟨.polynomial 43, [35, 82, 76], ⟨349, true, (5787/15625)⟩⟩, ⟨.polynomial 44, [87, 16, 75], ⟨356, true, (192797/500000)⟩⟩, ⟨.polynomial 45, [80, 78, 24], ⟨149, true, (20739/62500)⟩⟩, ⟨.polynomial 46, [4, 74], ⟨59, true, (6763/50000)⟩⟩]
def state5 : List Endpoint := [⟨59, true, (6763/50000)⟩, ⟨149, true, (20739/62500)⟩, ⟨356, true, (192797/500000)⟩, ⟨349, true, (5787/15625)⟩, ⟨279, true, (158703/500000)⟩, ⟨259, true, (179623/500000)⟩, ⟨279, false, (88511/200000)⟩, ⟨245, true, (479491/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨59, true, (6763/50000)⟩, ⟨149, true, (20739/62500)⟩, ⟨356, true, (192797/500000)⟩, ⟨349, true, (5787/15625)⟩, ⟨279, true, (158703/500000)⟩, ⟨259, true, (179623/500000)⟩, ⟨279, false, (88511/200000)⟩, ⟨245, true, (479491/1000000)⟩, ⟨235, true, (468089/1000000)⟩, ⟨18, true, (75539/250000)⟩, ⟨49, true, (391789/1000000)⟩, ⟨48, true, (76873/200000)⟩, ⟨45, true, (73373/200000)⟩, ⟨37, true, (192797/500000)⟩, ⟨29, false, (41477/100000)⟩, ⟨24, true, (301/800)⟩, ⟨47, true, (33719/250000)⟩, ⟨367, true, (99797/500000)⟩, ⟨237, true, (282089/1000000)⟩, ⟨369, true, (153167/1000000)⟩, ⟨246, true, (761/4000)⟩, ⟨69, true, (125757/1000000)⟩, ⟨168, true, (29039/250000)⟩, ⟨129, true, (41599/250000)⟩, ⟨358, true, (122341/1000000)⟩, ⟨38, true, (27381/250000)⟩, ⟨457, true, (47293/500000)⟩, ⟨15, true, (12697/100000)⟩, ⟨157, true, (138183/1000000)⟩, ⟨57, true, (137403/1000000)⟩, ⟨347, true, (11523/62500)⟩, ⟨247, true, (58381/200000)⟩, ⟨56, true, (14973/100000)⟩, ⟨179, false, (45461/200000)⟩, ⟨237, false, (122301/250000)⟩, ⟨469, false, (525168023571/1000000000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨139, false, (309065478599/500000000000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨14, false, (32827/62500)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨39, false, (734533762457/1000000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5479118621/12500000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 25, 28, 29, 30, 31, 32, 33, 34, 36, 38, 39, 40, 44, 45, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 69, 70, 71, 72, 76, 77, 78, 79, 80, 82, 83, 84, 86, 88, 90, 92, 94, 96, 98, 99, 100, 102, 103, 104, 105, 106, 107, 109, 111, 113, 115, 117, 118, 119, 120, 122, 123, 124, 126] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [1, 35], ⟨169, true, (80739/500000)⟩⟩, ⟨.polynomial 48, [8, 47], ⟨345, true, (32603/200000)⟩⟩, ⟨.polynomial 49, [0], ⟨135, false, (167397/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [59, 5, 35, 87, 14, 72, 67], ⟨468, true, (112763/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [60, 6, 36, 88, 86, 28], ⟨568, true, (42159/125000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [61, 72, 34, 18, 87, 29], ⟨578, true, (47981/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [59, 32, 35, 22, 87, 7, 66], ⟨179, true, (150093/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [58, 3, 87, 90, 19, 89], ⟨56, true, (161523/1000000)⟩⟩]
def state6 : List Endpoint := [⟨56, true, (161523/1000000)⟩, ⟨179, true, (150093/1000000)⟩, ⟨578, true, (47981/500000)⟩, ⟨568, true, (42159/125000)⟩, ⟨468, true, (112763/500000)⟩, ⟨135, false, (167397/200000)⟩, ⟨345, true, (32603/200000)⟩, ⟨169, true, (80739/500000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [59, 4, 88, 91, 64, 6, 32], ⟨356, false, (546149/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [60, 5, 89, 92, 58, 73], ⟨568, false, (564913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [59, 5, 90, 2, 96, 35], ⟨36, true, (24691/250000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [60, 6, 91, 3, 102, 19, 90], ⟨236, true, (8431/62500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [58, 79, 86, 30, 91, 52], ⟨278, false, (274079/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [58, 79, 86, 1, 44, 43, 75], ⟨467, true, (871/6250)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [59, 80, 87, 2, 91, 17, 15], ⟨469, true, (24739/62500)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [60, 81, 88, 3, 19, 80, 8], ⟨679, true, (142067/1000000)⟩⟩]
def state7 : List Endpoint := [⟨679, true, (142067/1000000)⟩, ⟨469, true, (24739/62500)⟩, ⟨467, true, (871/6250)⟩, ⟨278, false, (274079/500000)⟩, ⟨236, true, (8431/62500)⟩, ⟨36, true, (24691/250000)⟩, ⟨568, false, (564913/1000000)⟩, ⟨356, false, (546149/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [60, 35, 87, 4, 106, 101, 97], ⟨16, true, (59309/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [58, 2, 88, 37, 58], ⟨246, false, (84659/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [59, 3, 89, 38, 96, 41], ⟨126, true, (5303/50000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [60, 4, 90, 39, 24, 82], ⟨569, true, (182301/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [61, 81, 24, 51, 77, 34], ⟨27, false, (58899/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [62, 82, 25, 52, 36, 71], ⟨47, false, (69537/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [28, 6, 93, 94, 53, 99], ⟨246, true, (207181/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [29, 7, 94, 95, 67, 88], ⟨369, false, (185941/500000)⟩⟩]
def state8 : List Endpoint := [⟨369, false, (185941/500000)⟩, ⟨246, true, (207181/1000000)⟩, ⟨47, false, (69537/250000)⟩, ⟨27, false, (58899/125000)⟩, ⟨569, true, (182301/1000000)⟩, ⟨126, true, (5303/50000)⟩, ⟨246, false, (84659/250000)⟩, ⟨16, true, (59309/500000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [30, 8, 95, 96, 66, 86, 25], ⟨146, false, (79839/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [16, 84, 42, 92, 111, 17], ⟨57, true, (145681/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 54, 88, 52, 109, 18, 9], ⟨67, true, (111439/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [65, 55, 89, 53, 23, 22, 49], ⟨678, true, (47737/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [65, 87, 14, 54, 38, 28, 49], ⟨79, true, (184897/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [66, 88, 15, 55, 30, 89, 28], ⟨179, true, (15809/100000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [66, 0, 91, 92, 83, 57, 30], ⟨57, false, (51419/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [67, 1, 92, 93, 72, 54], ⟨279, false, (104409/250000)⟩⟩]
def state9 : List Endpoint := [⟨279, false, (104409/250000)⟩, ⟨57, false, (51419/200000)⟩, ⟨179, true, (15809/100000)⟩, ⟨79, true, (184897/1000000)⟩, ⟨678, true, (47737/250000)⟩, ⟨67, true, (111439/1000000)⟩, ⟨57, true, (145681/1000000)⟩, ⟨146, false, (79839/200000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [68, 2, 93, 94, 102, 35], ⟨347, true, (201019/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [69, 3, 94, 95, 71, 93], ⟨157, false, (120707/500000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [24, 6, 28, 93, 61, 17, 43], ⟨17, true, (18957/125000)⟩⟩, ⟨.polynomial 50, [8, 94], ⟨35, true, (711289/1000000)⟩⟩, ⟨.polynomial 51, [9, 95], ⟨58, true, (711289/1000000)⟩⟩, ⟨.polynomial 52, [109, 23], ⟨249, true, (73921/100000)⟩⟩, ⟨.polynomial 53, [127, 121, 15], ⟨24, true, (393181/1000000)⟩⟩, ⟨.polynomial 54, [128, 31, 114], ⟨25, true, (347523/1000000)⟩⟩]
def state10 : List Endpoint := [⟨25, true, (347523/1000000)⟩, ⟨24, true, (393181/1000000)⟩, ⟨249, true, (73921/100000)⟩, ⟨58, true, (711289/1000000)⟩, ⟨35, true, (711289/1000000)⟩, ⟨17, true, (18957/125000)⟩, ⟨157, false, (120707/500000)⟩, ⟨347, true, (201019/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨25, true, (347523/1000000)⟩, ⟨24, true, (393181/1000000)⟩, ⟨249, true, (73921/100000)⟩, ⟨58, true, (711289/1000000)⟩, ⟨35, true, (711289/1000000)⟩, ⟨17, true, (18957/125000)⟩, ⟨157, false, (120707/500000)⟩, ⟨347, true, (201019/1000000)⟩, ⟨279, false, (104409/250000)⟩, ⟨57, false, (51419/200000)⟩, ⟨179, true, (15809/100000)⟩, ⟨79, true, (184897/1000000)⟩, ⟨678, true, (47737/250000)⟩, ⟨67, true, (111439/1000000)⟩, ⟨57, true, (145681/1000000)⟩, ⟨146, false, (79839/200000)⟩, ⟨369, false, (185941/500000)⟩, ⟨47, false, (69537/250000)⟩, ⟨27, false, (58899/125000)⟩, ⟨569, true, (182301/1000000)⟩, ⟨126, true, (5303/50000)⟩, ⟨246, false, (84659/250000)⟩, ⟨16, true, (59309/500000)⟩, ⟨469, true, (24739/62500)⟩, ⟨467, true, (871/6250)⟩, ⟨278, false, (274079/500000)⟩, ⟨236, true, (8431/62500)⟩, ⟨36, true, (24691/250000)⟩, ⟨356, false, (546149/1000000)⟩, ⟨56, true, (161523/1000000)⟩, ⟨468, true, (112763/500000)⟩, ⟨135, false, (167397/200000)⟩, ⟨345, true, (32603/200000)⟩, ⟨169, true, (80739/500000)⟩, ⟨59, true, (6763/50000)⟩, ⟨356, true, (192797/500000)⟩, ⟨235, true, (468089/1000000)⟩, ⟨29, false, (41477/100000)⟩, ⟨47, true, (33719/250000)⟩, ⟨237, true, (282089/1000000)⟩, ⟨369, true, (153167/1000000)⟩, ⟨129, true, (41599/250000)⟩, ⟨358, true, (122341/1000000)⟩, ⟨38, true, (27381/250000)⟩, ⟨457, true, (47293/500000)⟩, ⟨247, true, (58381/200000)⟩, ⟨179, false, (45461/200000)⟩, ⟨237, false, (122301/250000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨139, false, (309065478599/500000000000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨14, false, (32827/62500)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨39, false, (734533762457/1000000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5479118621/12500000000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 31, 32, 36, 37, 38, 39, 40, 42, 48, 54, 56, 58, 59, 63, 64, 65, 66, 71, 73, 74, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 118, 119, 120, 121, 123, 127, 128, 129, 130, 131] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.polynomial 55, [94, 13, 83], ⟨27, true, (297439/1000000)⟩⟩, ⟨.polynomial 56, [28, 23, 78], ⟨13, true, (155191/500000)⟩⟩, ⟨.polynomial 57, [40, 16, 46], ⟨45, true, (375143/1000000)⟩⟩, ⟨.polynomial 58, [94, 92, 33], ⟨48, true, (205763/500000)⟩⟩, ⟨.polynomial 59, [42, 15, 76], ⟨49, true, (412773/1000000)⟩⟩, ⟨.polynomial 60, [31, 25, 82], ⟨123, true, (83489/250000)⟩⟩, ⟨.polynomial 61, [32, 88, 46], ⟨239, true, (381063/1000000)⟩⟩, ⟨.polynomial 62, [92, 89, 26], ⟨259, true, (368301/1000000)⟩⟩]
def state11 : List Endpoint := [⟨259, true, (368301/1000000)⟩, ⟨239, true, (381063/1000000)⟩, ⟨123, true, (83489/250000)⟩, ⟨49, true, (412773/1000000)⟩, ⟨48, true, (205763/500000)⟩, ⟨45, true, (375143/1000000)⟩, ⟨13, true, (155191/500000)⟩, ⟨27, true, (297439/1000000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 63, [15, 84, 80], ⟨349, true, (387019/1000000)⟩⟩, ⟨.polynomial 64, [53, 33, 79], ⟨456, true, (163473/500000)⟩⟩, ⟨.polynomial 2, [83, 82, 20], ⟨149, true, (34409/100000)⟩⟩, ⟨.polynomial 65, [103, 101, 9, 6, 76], ⟨14, true, (114397/500000)⟩⟩, ⟨.polynomial 66, [16, 101, 55, 41, 72], ⟨36, true, (20139/200000)⟩⟩, ⟨.polynomial 3, [10, 102, 104, 16, 75], ⟨56, true, (33083/200000)⟩⟩, ⟨.polynomial 67, [15, 55, 109, 16, 67], ⟨29, true, (2488/15625)⟩⟩, ⟨.polynomial 68, [14, 97, 0, 98, 23], ⟨26, true, (25423/250000)⟩⟩]
def state12 : List Endpoint := [⟨26, true, (25423/250000)⟩, ⟨29, true, (2488/15625)⟩, ⟨56, true, (33083/200000)⟩, ⟨36, true, (20139/200000)⟩, ⟨14, true, (114397/500000)⟩, ⟨149, true, (34409/100000)⟩, ⟨456, true, (163473/500000)⟩, ⟨349, true, (387019/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 69, [55, 98, 9, 99, 24], ⟨236, true, (147671/1000000)⟩⟩, ⟨.polynomial 70, [62, 99, 19, 100, 25], ⟨246, true, (22961/100000)⟩⟩, ⟨.polynomial 4, [114, 60, 22, 106, 75], ⟨38, true, (5741/50000)⟩⟩, ⟨.polynomial 6, [13, 99, 107, 100, 77], ⟨138, true, (157859/1000000)⟩⟩, ⟨.polynomial 71, [8, 92, 15, 93, 68], ⟨47, true, (72181/500000)⟩⟩, ⟨.polynomial 7, [108, 93, 23, 94, 69], ⟨247, true, (151039/500000)⟩⟩, ⟨.polynomial 8, [103, 94, 13, 95, 70], ⟨347, true, (102383/500000)⟩⟩, ⟨.polynomial 72, [27, 93, 9, 101, 51], ⟨57, true, (149287/1000000)⟩⟩]
def state13 : List Endpoint := [⟨57, true, (149287/1000000)⟩, ⟨347, true, (102383/500000)⟩, ⟨247, true, (151039/500000)⟩, ⟨47, true, (72181/500000)⟩, ⟨138, true, (157859/1000000)⟩, ⟨38, true, (5741/50000)⟩, ⟨246, true, (22961/100000)⟩, ⟨236, true, (147671/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 73, [0, 66, 27, 102, 91], ⟨578, true, (49787/500000)⟩⟩, ⟨.polynomial 11, [23, 14, 115, 106, 76], ⟨14, true, (251463/1000000)⟩⟩, ⟨.polynomial 11, [24, 15, 116, 107, 89], ⟨139, true, (14797/50000)⟩⟩, ⟨.polynomial 74, [112, 50, 109, 17, 48], ⟨569, true, (39699/200000)⟩⟩, ⟨.polynomial 75, [6, 106, 112, 5, 75], ⟨457, true, (96353/1000000)⟩⟩, ⟨.polynomial 15, [10, 104, 32, 109, 91], ⟨358, true, (6289/50000)⟩⟩, ⟨.polynomial 16, [15, 19, 120, 32, 91], ⟨129, true, (24289/125000)⟩⟩, ⟨.polynomial 18, [20, 15, 0, 122, 33, 53, 84], ⟨69, true, (41759/250000)⟩⟩]
def state14 : List Endpoint := [⟨69, true, (41759/250000)⟩, ⟨129, true, (24289/125000)⟩, ⟨358, true, (6289/50000)⟩, ⟨457, true, (96353/1000000)⟩, ⟨569, true, (39699/200000)⟩, ⟨139, true, (14797/50000)⟩, ⟨14, true, (251463/1000000)⟩, ⟨578, true, (49787/500000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨69, true, (41759/250000)⟩, ⟨129, true, (24289/125000)⟩, ⟨358, true, (6289/50000)⟩, ⟨457, true, (96353/1000000)⟩, ⟨569, true, (39699/200000)⟩, ⟨139, true, (14797/50000)⟩, ⟨14, true, (251463/1000000)⟩, ⟨578, true, (49787/500000)⟩, ⟨57, true, (149287/1000000)⟩, ⟨347, true, (102383/500000)⟩, ⟨247, true, (151039/500000)⟩, ⟨47, true, (72181/500000)⟩, ⟨138, true, (157859/1000000)⟩, ⟨38, true, (5741/50000)⟩, ⟨246, true, (22961/100000)⟩, ⟨236, true, (147671/1000000)⟩, ⟨26, true, (25423/250000)⟩, ⟨29, true, (2488/15625)⟩, ⟨36, true, (20139/200000)⟩, ⟨149, true, (34409/100000)⟩, ⟨456, true, (163473/500000)⟩, ⟨259, true, (368301/1000000)⟩, ⟨49, true, (412773/1000000)⟩, ⟨48, true, (205763/500000)⟩, ⟨13, true, (155191/500000)⟩, ⟨25, true, (347523/1000000)⟩, ⟨249, true, (73921/100000)⟩, ⟨58, true, (711289/1000000)⟩, ⟨35, true, (711289/1000000)⟩, ⟨17, true, (18957/125000)⟩, ⟨157, false, (120707/500000)⟩, ⟨279, false, (104409/250000)⟩, ⟨57, false, (51419/200000)⟩, ⟨678, true, (47737/250000)⟩, ⟨67, true, (111439/1000000)⟩, ⟨146, false, (79839/200000)⟩, ⟨369, false, (185941/500000)⟩, ⟨47, false, (69537/250000)⟩, ⟨27, false, (58899/125000)⟩, ⟨16, true, (59309/500000)⟩, ⟨469, true, (24739/62500)⟩, ⟨278, false, (274079/500000)⟩, ⟨135, false, (167397/200000)⟩, ⟨345, true, (32603/200000)⟩, ⟨169, true, (80739/500000)⟩, ⟨59, true, (6763/50000)⟩, ⟨356, true, (192797/500000)⟩, ⟨235, true, (468089/1000000)⟩, ⟨29, false, (41477/100000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5479118621/12500000000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 24, 27, 28, 30, 32, 34, 35, 36, 37, 38, 40, 41, 44, 45, 47, 48, 49, 50, 54, 55, 57, 63, 64, 65, 66, 67, 68, 69, 78, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 96, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 127, 128] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 76, [43, 88, 20, 13, 46, 23, 61], ⟨346, true, (126939/500000)⟩⟩, ⟨.polynomial 77, [12, 22, 72, 26, 23, 84, 56], ⟨79, true, (97477/500000)⟩⟩, ⟨.polynomial 20, [74, 23, 73, 87, 21, 85, 57], ⟨179, true, (168421/1000000)⟩⟩, ⟨.polynomial 78, [9, 84, 22, 19, 92, 17, 65], ⟨126, true, (12541/100000)⟩⟩, ⟨.polynomial 21, [76, 85, 75, 0, 23, 86, 53], ⟨246, true, (115071/500000)⟩⟩, ⟨.polynomial 79, [74, 22, 39, 26, 13, 86, 36], ⟨56, true, (2609/15625)⟩⟩, ⟨.polynomial 22, [86, 87, 82, 32, 5, 7, 62], ⟨146, true, (3858/15625)⟩⟩, ⟨.polynomial 80, [85, 88, 83, 28, 53, 8, 63], ⟨156, true, (47901/200000)⟩⟩]
def state15 : List Endpoint := [⟨156, true, (47901/200000)⟩, ⟨146, true, (3858/15625)⟩, ⟨56, true, (2609/15625)⟩, ⟨246, true, (115071/500000)⟩, ⟨126, true, (12541/100000)⟩, ⟨179, true, (168421/1000000)⟩, ⟨79, true, (97477/500000)⟩, ⟨346, true, (126939/500000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 23, [98, 20, 96, 88, 31, 84, 73], ⟨468, true, (228159/1000000)⟩⟩, ⟨.polynomial 81, [28, 27, 98, 8, 31, 85, 45], ⟨14, true, (51977/200000)⟩⟩, ⟨.polynomial 82, [80, 28, 99, 56, 55, 86, 46], ⟨15, true, (38859/250000)⟩⟩, ⟨.polynomial 26, [58, 83, 88, 97, 94, 91, 63], ⟨237, true, (155421/500000)⟩⟩, ⟨.polynomial 27, [58, 84, 81, 92, 89, 5, 64], ⟨367, true, (225281/1000000)⟩⟩, ⟨.polynomial 28, [82, 32, 81, 6, 17, 85, 65], ⟨679, true, (38481/250000)⟩⟩, ⟨.polynomial 83, [106, 54, 15, 104, 103, 9, 49], ⟨29, true, (191099/1000000)⟩⟩, ⟨.polynomial 84, [39, 55, 20, 105, 104, 14, 50], ⟨39, true, (435851/1000000)⟩⟩]
def state16 : List Endpoint := [⟨39, true, (435851/1000000)⟩, ⟨29, true, (191099/1000000)⟩, ⟨679, true, (38481/250000)⟩, ⟨367, true, (225281/1000000)⟩, ⟨237, true, (155421/500000)⟩, ⟨15, true, (38859/250000)⟩, ⟨14, true, (51977/200000)⟩, ⟨468, true, (228159/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 85, [108, 87, 105, 26, 1, 88, 53], ⟨129, true, (19599/100000)⟩⟩, ⟨.polynomial 29, [45, 89, 6, 26, 41, 20, 59], ⟨47, true, (152791/1000000)⟩⟩, ⟨.polynomial 86, [42, 89, 107, 27, 2, 90, 55], ⟨139, true, (31797/100000)⟩⟩, ⟨.polynomial 87, [95, 87, 63, 96, 0, 88, 49], ⟨369, true, (55131/250000)⟩⟩, ⟨.polynomial 87, [96, 88, 64, 97, 1, 89, 56], ⟨157, true, (143157/1000000)⟩⟩, ⟨.polynomial 88, [23, 60, 48, 97, 34, 13, 87], ⟨168, true, (32017/250000)⟩⟩, ⟨.polynomial 89, [100, 56, 11, 9, 46, 91, 88], ⟨167, true, (9351/62500)⟩⟩, ⟨.polynomial 31, [39, 113, 18], ⟨24, true, (212417/500000)⟩⟩]
def state17 : List Endpoint := [⟨24, true, (212417/500000)⟩, ⟨167, true, (9351/62500)⟩, ⟨168, true, (32017/250000)⟩, ⟨157, true, (143157/1000000)⟩, ⟨369, true, (55131/250000)⟩, ⟨139, true, (31797/100000)⟩, ⟨47, true, (152791/1000000)⟩, ⟨129, true, (19599/100000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def kept18 : List Endpoint := [⟨24, true, (212417/500000)⟩, ⟨167, true, (9351/62500)⟩, ⟨168, true, (32017/250000)⟩, ⟨157, true, (143157/1000000)⟩, ⟨369, true, (55131/250000)⟩, ⟨47, true, (152791/1000000)⟩, ⟨129, true, (19599/100000)⟩, ⟨29, true, (191099/1000000)⟩, ⟨679, true, (38481/250000)⟩, ⟨367, true, (225281/1000000)⟩, ⟨237, true, (155421/500000)⟩, ⟨15, true, (38859/250000)⟩, ⟨14, true, (51977/200000)⟩, ⟨468, true, (228159/1000000)⟩, ⟨146, true, (3858/15625)⟩, ⟨56, true, (2609/15625)⟩, ⟨246, true, (115071/500000)⟩, ⟨126, true, (12541/100000)⟩, ⟨179, true, (168421/1000000)⟩, ⟨79, true, (97477/500000)⟩, ⟨69, true, (41759/250000)⟩, ⟨358, true, (6289/50000)⟩, ⟨457, true, (96353/1000000)⟩, ⟨569, true, (39699/200000)⟩, ⟨578, true, (49787/500000)⟩, ⟨57, true, (149287/1000000)⟩, ⟨347, true, (102383/500000)⟩, ⟨247, true, (151039/500000)⟩, ⟨138, true, (157859/1000000)⟩, ⟨38, true, (5741/50000)⟩, ⟨236, true, (147671/1000000)⟩, ⟨26, true, (25423/250000)⟩, ⟨36, true, (20139/200000)⟩, ⟨249, true, (73921/100000)⟩, ⟨58, true, (711289/1000000)⟩, ⟨35, true, (711289/1000000)⟩, ⟨17, true, (18957/125000)⟩, ⟨157, false, (120707/500000)⟩, ⟨279, false, (104409/250000)⟩, ⟨57, false, (51419/200000)⟩, ⟨678, true, (47737/250000)⟩, ⟨67, true, (111439/1000000)⟩, ⟨27, false, (58899/125000)⟩, ⟨16, true, (59309/500000)⟩, ⟨278, false, (274079/500000)⟩, ⟨29, false, (41477/100000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked18 : references state17 [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 24, 26, 27, 28, 31, 32, 33, 34, 36, 37, 39, 40, 42, 50, 51, 52, 53, 54, 55, 56, 57, 58, 62, 63, 65, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 111, 112, 113, 114, 115, 116, 117] = some kept18 := by decide +kernel

def steps18 : List Step := [⟨.polynomial 90, [42, 39, 77], ⟨25, false, (635287/1000000)⟩⟩, ⟨.polynomial 91, [32, 42, 77], ⟨27, true, (306131/1000000)⟩⟩, ⟨.polynomial 92, [34, 45, 73], ⟨13, true, (312313/1000000)⟩⟩, ⟨.polynomial 34, [8, 28, 25], ⟨45, true, (398431/1000000)⟩⟩, ⟨.polynomial 35, [86, 84, 17], ⟨48, true, (414159/1000000)⟩⟩, ⟨.polynomial 36, [10, 24, 71], ⟨49, true, (88149/200000)⟩⟩, ⟨.polynomial 38, [16, 83, 78], ⟨235, true, (248421/500000)⟩⟩, ⟨.polynomial 93, [37, 82, 11], ⟨239, true, (92239/200000)⟩⟩]
def state18 : List Endpoint := [⟨239, true, (92239/200000)⟩, ⟨235, true, (248421/500000)⟩, ⟨49, true, (88149/200000)⟩, ⟨48, true, (414159/1000000)⟩, ⟨45, true, (398431/1000000)⟩, ⟨13, true, (312313/1000000)⟩, ⟨27, true, (306131/1000000)⟩, ⟨25, false, (635287/1000000)⟩] ++ kept18
theorem checked18 : replayWithCorners facts clauses kept18 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 39, [35, 85, 30], ⟨245, true, (491431/1000000)⟩⟩, ⟨.polynomial 94, [25, 59, 84], ⟨469, false, (252159/500000)⟩⟩, ⟨.polynomial 41, [88, 85, 33], ⟨259, true, (76899/200000)⟩⟩, ⟨.polynomial 95, [28, 87, 12], ⟨127, true, (184013/500000)⟩⟩, ⟨.polynomial 42, [88, 87, 20], ⟨279, true, (84981/250000)⟩⟩, ⟨.polynomial 43, [39, 83, 79], ⟨349, true, (195383/500000)⟩⟩, ⟨.polynomial 44, [86, 23, 79], ⟨356, true, (411281/1000000)⟩⟩, ⟨.polynomial 45, [82, 62, 33], ⟨479, false, (37971/250000)⟩⟩]
def state19 : List Endpoint := [⟨479, false, (37971/250000)⟩, ⟨356, true, (411281/1000000)⟩, ⟨349, true, (195383/500000)⟩, ⟨279, true, (84981/250000)⟩, ⟨127, true, (184013/500000)⟩, ⟨259, true, (76899/200000)⟩, ⟨469, false, (252159/500000)⟩, ⟨245, true, (491431/1000000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 45, [83, 82, 34], ⟨149, true, (354421/1000000)⟩⟩, ⟨.polynomial 96, [82, 41, 57], ⟨568, true, (191761/500000)⟩⟩, ⟨.polynomial 46, [7, 17], ⟨59, true, (72861/500000)⟩⟩, ⟨.polynomial 47, [2, 9], ⟨169, true, (89849/500000)⟩⟩, ⟨.polynomial 48, [11, 75], ⟨345, true, (6683/40000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [84, 37, 103, 52, 57, 9, 88], ⟨167, true, (157331/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [84, 7, 37, 54, 17, 95, 91], ⟨468, true, (248809/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [83, 0, 103, 105, 19, 57], ⟨56, true, (168961/1000000)⟩⟩]
def state20 : List Endpoint := [⟨56, true, (168961/1000000)⟩, ⟨468, true, (248809/1000000)⟩, ⟨167, true, (157331/1000000)⟩, ⟨345, true, (6683/40000)⟩, ⟨169, true, (89849/500000)⟩, ⟨59, true, (72861/500000)⟩, ⟨568, true, (191761/500000)⟩, ⟨149, true, (354421/1000000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [84, 1, 104, 106, 86, 3, 45], ⟨356, false, (545007/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [83, 7, 105, 1, 60, 54], ⟨36, true, (25687/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [81, 98, 103, 36, 109, 55, 84], ⟨78, false, (562973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [81, 98, 44, 57, 54, 53, 94], ⟨467, true, (2351/15625)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [82, 99, 45, 58, 61, 14, 11], ⟨469, true, (84741/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [82, 33, 104, 59, 113, 26, 110], ⟨16, true, (123207/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [81, 44, 47, 46, 109, 103, 58], ⟨368, true, (22143/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [81, 2, 106, 47, 81], ⟨246, false, (62151/200000)⟩⟩]
def state21 : List Endpoint := [⟨246, false, (62151/200000)⟩, ⟨368, true, (22143/200000)⟩, ⟨16, true, (123207/1000000)⟩, ⟨469, true, (84741/200000)⟩, ⟨467, true, (2351/15625)⟩, ⟨78, false, (562973/1000000)⟩, ⟨36, true, (25687/250000)⟩, ⟨356, false, (545007/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [82, 3, 107, 48, 21, 100], ⟨569, true, (41467/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [83, 99, 20, 60, 96, 78], ⟨27, false, (468823/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [84, 100, 21, 61, 34, 93], ⟨47, false, (127693/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,2, false⟩, [73, 43, 110, 111, 33, 42], ⟨26, true, (27681/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [74, 44, 111, 112, 46, 28], ⟨236, true, (85959/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [75, 45, 112, 113, 64, 70], ⟨246, true, (57969/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [76, 46, 113, 114, 26, 44], ⟨126, true, (31399/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [77, 47, 114, 115, 92, 109], ⟨369, false, (44223/125000)⟩⟩]
def state22 : List Endpoint := [⟨369, false, (44223/125000)⟩, ⟨126, true, (31399/250000)⟩, ⟨246, true, (57969/250000)⟩, ⟨236, true, (85959/500000)⟩, ⟨26, true, (27681/250000)⟩, ⟨47, false, (127693/500000)⟩, ⟨27, false, (468823/1000000)⟩, ⟨569, true, (41467/200000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨369, false, (44223/125000)⟩, ⟨126, true, (31399/250000)⟩, ⟨246, true, (57969/250000)⟩, ⟨236, true, (85959/500000)⟩, ⟨26, true, (27681/250000)⟩, ⟨47, false, (127693/500000)⟩, ⟨27, false, (468823/1000000)⟩, ⟨569, true, (41467/200000)⟩, ⟨246, false, (62151/200000)⟩, ⟨368, true, (22143/200000)⟩, ⟨16, true, (123207/1000000)⟩, ⟨469, true, (84741/200000)⟩, ⟨467, true, (2351/15625)⟩, ⟨78, false, (562973/1000000)⟩, ⟨36, true, (25687/250000)⟩, ⟨356, false, (545007/1000000)⟩, ⟨56, true, (168961/1000000)⟩, ⟨468, true, (248809/1000000)⟩, ⟨167, true, (157331/1000000)⟩, ⟨345, true, (6683/40000)⟩, ⟨169, true, (89849/500000)⟩, ⟨59, true, (72861/500000)⟩, ⟨568, true, (191761/500000)⟩, ⟨149, true, (354421/1000000)⟩, ⟨479, false, (37971/250000)⟩, ⟨356, true, (411281/1000000)⟩, ⟨349, true, (195383/500000)⟩, ⟨235, true, (248421/500000)⟩, ⟨49, true, (88149/200000)⟩, ⟨168, true, (32017/250000)⟩, ⟨157, true, (143157/1000000)⟩, ⟨369, true, (55131/250000)⟩, ⟨129, true, (19599/100000)⟩, ⟨29, true, (191099/1000000)⟩, ⟨679, true, (38481/250000)⟩, ⟨367, true, (225281/1000000)⟩, ⟨15, true, (38859/250000)⟩, ⟨14, true, (51977/200000)⟩, ⟨146, true, (3858/15625)⟩, ⟨179, true, (168421/1000000)⟩, ⟨69, true, (41759/250000)⟩, ⟨358, true, (6289/50000)⟩, ⟨457, true, (96353/1000000)⟩, ⟨38, true, (5741/50000)⟩, ⟨35, true, (711289/1000000)⟩, ⟨157, false, (120707/500000)⟩, ⟨279, false, (104409/250000)⟩, ⟨278, false, (274079/500000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 33, 34, 42, 43, 44, 46, 47, 48, 49, 51, 52, 54, 58, 60, 61, 62, 69, 75, 77, 78, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 124, 125] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [46, 34, 76, 77, 53, 68, 23], ⟨146, false, (183853/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [47, 35, 77, 78, 53, 25], ⟨469, false, (246381/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [17, 68, 37, 75, 46, 18], ⟨57, true, (30041/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [54, 33, 71, 45, 20, 25, 32], ⟨678, true, (53527/250000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [54, 70, 16, 46, 32, 25, 44], ⟨79, true, (106317/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 6,9, true⟩, [55, 71, 17, 47, 16, 12], ⟨679, true, (160187/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [55, 45, 73, 74, 43, 34], ⟨47, true, (39413/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,5, false⟩, [56, 46, 74, 75, 70, 43, 28], ⟨57, false, (49667/200000)⟩⟩]
def state23 : List Endpoint := [⟨57, false, (49667/200000)⟩, ⟨47, true, (39413/250000)⟩, ⟨679, true, (160187/1000000)⟩, ⟨79, true, (106317/500000)⟩, ⟨678, true, (53527/250000)⟩, ⟨57, true, (30041/200000)⟩, ⟨469, false, (246381/500000)⟩, ⟨146, false, (183853/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [57, 47, 75, 76, 91, 18, 48], ⟨67, true, (14557/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [58, 48, 76, 77, 61, 41], ⟨279, false, (410977/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [59, 49, 77, 78, 85, 36], ⟨347, true, (205609/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [60, 50, 78, 79, 49, 22], ⟨467, true, (150899/1000000)⟩⟩, ⟨.polynomial 50, [3, 78], ⟨35, true, (358153/500000)⟩⟩, ⟨.polynomial 51, [4, 79], ⟨58, true, (358153/500000)⟩⟩, ⟨.polynomial 52, [91, 2], ⟨249, true, (750749/1000000)⟩⟩, ⟨.polynomial 53, [19, 98, 17], ⟨24, true, (1089/2500)⟩⟩]
def state24 : List Endpoint := [⟨24, true, (1089/2500)⟩, ⟨249, true, (750749/1000000)⟩, ⟨58, true, (358153/500000)⟩, ⟨35, true, (358153/500000)⟩, ⟨467, true, (150899/1000000)⟩, ⟨347, true, (205609/1000000)⟩, ⟨279, false, (410977/1000000)⟩, ⟨67, true, (14557/125000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 56, [30, 26, 88], ⟨13, true, (63791/200000)⟩⟩, ⟨.polynomial 58, [100, 98, 34], ⟨48, true, (434809/1000000)⟩⟩, ⟨.polynomial 59, [11, 13, 85], ⟨49, true, (231643/500000)⟩⟩, ⟨.polynomial 97, [29, 100, 48], ⟨18, true, (13771/40000)⟩⟩, ⟨.polynomial 60, [23, 21, 92], ⟨123, true, (195257/500000)⟩⟩, ⟨.polynomial 61, [24, 97, 52], ⟨239, true, (242721/500000)⟩⟩, ⟨.polynomial 98, [24, 23, 60], ⟨124, true, (18887/31250)⟩⟩, ⟨.polynomial 62, [102, 99, 30], ⟨259, true, (78667/200000)⟩⟩]
def state25 : List Endpoint := [⟨259, true, (78667/200000)⟩, ⟨124, true, (18887/31250)⟩, ⟨239, true, (242721/500000)⟩, ⟨123, true, (195257/500000)⟩, ⟨18, true, (13771/40000)⟩, ⟨49, true, (231643/500000)⟩, ⟨48, true, (434809/1000000)⟩, ⟨13, true, (63791/200000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 99, [101, 100, 18], ⟨279, true, (346187/1000000)⟩⟩, ⟨.polynomial 99, [15, 102, 101], ⟨679, false, (224977/1000000)⟩⟩, ⟨.polynomial 63, [15, 97, 93], ⟨349, true, (391609/1000000)⟩⟩, ⟨.polynomial 64, [69, 15, 93], ⟨456, true, (85063/250000)⟩⟩, ⟨.polynomial 66, [15, 109, 71, 44, 88], ⟨36, true, (103309/1000000)⟩⟩, ⟨.polynomial 100, [11, 111, 10, 9, 88], ⟨14, true, (130613/500000)⟩⟩, ⟨.polynomial 101, [27, 111, 16, 21, 43], ⟨56, true, (172987/1000000)⟩⟩, ⟨.polynomial 4, [116, 72, 18, 111, 88], ⟨38, true, (23197/200000)⟩⟩]
def state26 : List Endpoint := [⟨38, true, (23197/200000)⟩, ⟨56, true, (172987/1000000)⟩, ⟨14, true, (130613/500000)⟩, ⟨36, true, (103309/1000000)⟩, ⟨456, true, (85063/250000)⟩, ⟨349, true, (391609/1000000)⟩, ⟨679, false, (224977/1000000)⟩, ⟨279, true, (346187/1000000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 6, [11, 106, 112, 107, 90], ⟨138, true, (168277/1000000)⟩⟩, ⟨.polynomial 102, [113, 6, 11, 107, 91], ⟨389, true, (80781/500000)⟩⟩, ⟨.polynomial 71, [4, 101, 15, 102, 83], ⟨47, true, (81513/500000)⟩⟩, ⟨.polynomial 7, [12, 102, 20, 103, 84], ⟨247, true, (12197/40000)⟩⟩, ⟨.polynomial 8, [111, 103, 9, 104, 85], ⟨347, true, (205799/1000000)⟩⟩, ⟨.polynomial 72, [24, 103, 6, 110, 52], ⟨57, true, (37937/250000)⟩⟩, ⟨.polynomial 73, [0, 79, 24, 111, 102], ⟨578, true, (20219/200000)⟩⟩, ⟨.polynomial 103, [114, 59, 111, 62, 38], ⟨139, true, (13809/40000)⟩⟩]
def state27 : List Endpoint := [⟨139, true, (13809/40000)⟩, ⟨578, true, (20219/200000)⟩, ⟨57, true, (37937/250000)⟩, ⟨347, true, (205799/1000000)⟩, ⟨247, true, (12197/40000)⟩, ⟨47, true, (81513/500000)⟩, ⟨389, true, (80781/500000)⟩, ⟨138, true, (168277/1000000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨139, true, (13809/40000)⟩, ⟨578, true, (20219/200000)⟩, ⟨57, true, (37937/250000)⟩, ⟨347, true, (205799/1000000)⟩, ⟨247, true, (12197/40000)⟩, ⟨47, true, (81513/500000)⟩, ⟨389, true, (80781/500000)⟩, ⟨138, true, (168277/1000000)⟩, ⟨38, true, (23197/200000)⟩, ⟨36, true, (103309/1000000)⟩, ⟨456, true, (85063/250000)⟩, ⟨679, false, (224977/1000000)⟩, ⟨279, true, (346187/1000000)⟩, ⟨259, true, (78667/200000)⟩, ⟨124, true, (18887/31250)⟩, ⟨49, true, (231643/500000)⟩, ⟨48, true, (434809/1000000)⟩, ⟨13, true, (63791/200000)⟩, ⟨24, true, (1089/2500)⟩, ⟨249, true, (750749/1000000)⟩, ⟨58, true, (358153/500000)⟩, ⟨35, true, (358153/500000)⟩, ⟨467, true, (150899/1000000)⟩, ⟨279, false, (410977/1000000)⟩, ⟨67, true, (14557/125000)⟩, ⟨57, false, (49667/200000)⟩, ⟨678, true, (53527/250000)⟩, ⟨469, false, (246381/500000)⟩, ⟨146, false, (183853/500000)⟩, ⟨369, false, (44223/125000)⟩, ⟨47, false, (127693/500000)⟩, ⟨27, false, (468823/1000000)⟩, ⟨569, true, (41467/200000)⟩, ⟨246, false, (62151/200000)⟩, ⟨368, true, (22143/200000)⟩, ⟨16, true, (123207/1000000)⟩, ⟨469, true, (84741/200000)⟩, ⟨468, true, (248809/1000000)⟩, ⟨167, true, (157331/1000000)⟩, ⟨345, true, (6683/40000)⟩, ⟨169, true, (89849/500000)⟩, ⟨149, true, (354421/1000000)⟩, ⟨356, true, (411281/1000000)⟩, ⟨235, true, (248421/500000)⟩, ⟨369, true, (55131/250000)⟩, ⟨29, true, (191099/1000000)⟩, ⟨367, true, (225281/1000000)⟩, ⟨15, true, (38859/250000)⟩, ⟨69, true, (41759/250000)⟩, ⟨157, false, (120707/500000)⟩, ⟨278, false, (274079/500000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 14, 15, 16, 17, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 36, 38, 39, 40, 45, 46, 47, 48, 49, 50, 51, 57, 58, 59, 60, 63, 65, 67, 71, 73, 75, 76, 80, 85, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 104, [24, 79, 48, 80, 11], ⟨26, true, (29297/250000)⟩⟩, ⟨.polynomial 105, [87, 41, 36, 37, 29], ⟨69, true, (187419/1000000)⟩⟩, ⟨.polynomial 106, [26, 34, 0, 71, 13], ⟨56, true, (92399/500000)⟩⟩, ⟨.polynomial 107, [83, 47, 82, 49, 14], ⟨236, true, (46071/250000)⟩⟩, ⟨.polynomial 74, [86, 40, 83, 14, 37], ⟨569, true, (22863/100000)⟩⟩, ⟨.polynomial 108, [85, 41, 84, 27, 38], ⟨679, true, (85981/500000)⟩⟩, ⟨.polynomial 109, [86, 46, 85, 44, 17], ⟨126, true, (139319/1000000)⟩⟩, ⟨.polynomial 110, [49, 47, 82, 2, 36], ⟨156, true, (269003/1000000)⟩⟩]
def state28 : List Endpoint := [⟨156, true, (269003/1000000)⟩, ⟨126, true, (139319/1000000)⟩, ⟨679, true, (85981/500000)⟩, ⟨569, true, (22863/100000)⟩, ⟨236, true, (46071/250000)⟩, ⟨56, true, (92399/500000)⟩, ⟨69, true, (187419/1000000)⟩, ⟨26, true, (29297/250000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 111, [30, 76, 78, 77, 19], ⟨457, true, (100821/1000000)⟩⟩, ⟨.polynomial 16, [54, 50, 94, 28, 73], ⟨129, true, (216353/1000000)⟩⟩, ⟨.polynomial 17, [85, 30, 44, 57, 17, 7, 77], ⟨168, true, (135563/1000000)⟩⟩, ⟨.polynomial 76, [50, 95, 21, 19, 53, 27, 74], ⟨346, true, (280839/1000000)⟩⟩, ⟨.polynomial 21, [83, 91, 82, 5, 53, 92, 63], ⟨246, true, (240059/1000000)⟩⟩, ⟨.polynomial 79, [82, 58, 37, 26, 15, 92, 36], ⟨56, true, (189039/1000000)⟩⟩, ⟨.polynomial 22, [92, 93, 89, 33, 2, 4, 72], ⟨146, true, (66357/250000)⟩⟩, ⟨.polynomial 22, [93, 94, 90, 34, 3, 5, 43], ⟨239, true, (97479/200000)⟩⟩]
def state29 : List Endpoint := [⟨239, true, (97479/200000)⟩, ⟨146, true, (66357/250000)⟩, ⟨56, true, (189039/1000000)⟩, ⟨246, true, (240059/1000000)⟩, ⟨346, true, (280839/1000000)⟩, ⟨168, true, (135563/1000000)⟩, ⟨129, true, (216353/1000000)⟩, ⟨457, true, (100821/1000000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 112, [94, 28, 87, 0, 19, 6, 71], ⟨137, true, (163697/500000)⟩⟩, ⟨.polynomial 81, [58, 26, 102, 5, 32, 92, 46], ⟨14, true, (9347/31250)⟩⟩, ⟨.polynomial 26, [61, 89, 94, 32, 99, 96, 72], ⟨237, true, (63333/200000)⟩⟩, ⟨.polynomial 27, [61, 90, 88, 97, 95, 4, 73], ⟨367, true, (233899/1000000)⟩⟩, ⟨.polynomial 83, [107, 56, 10, 106, 105, 7, 48], ⟨29, true, (111299/500000)⟩⟩, ⟨.polynomial 84, [38, 57, 21, 107, 106, 9, 49], ⟨39, true, (525873/1000000)⟩⟩, ⟨.polynomial 85, [109, 92, 107, 26, 1, 93, 52], ⟨129, true, (112983/500000)⟩⟩, ⟨.polynomial 86, [40, 93, 108, 26, 1, 94, 53], ⟨139, true, (38259/100000)⟩⟩]
def state30 : List Endpoint := [⟨139, true, (38259/100000)⟩, ⟨129, true, (112983/500000)⟩, ⟨39, true, (525873/1000000)⟩, ⟨29, true, (111299/500000)⟩, ⟨367, true, (233899/1000000)⟩, ⟨237, true, (63333/200000)⟩, ⟨14, true, (9347/31250)⟩, ⟨137, true, (163697/500000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.polynomial 113, [95, 19, 94, 16, 65, 93, 77], ⟨179, true, (179791/1000000)⟩⟩, ⟨.polynomial 87, [100, 93, 65, 101, 1, 94, 74], ⟨369, true, (63109/250000)⟩⟩, ⟨.polynomial 87, [101, 94, 66, 102, 2, 95, 55], ⟨157, true, (172257/1000000)⟩⟩, ⟨.polynomial 114, [9, 21, 68, 51, 112, 49, 91], ⟨167, true, (167897/1000000)⟩⟩, ⟨.polynomial 115, [46, 3, 10, 40, 115, 98, 84], ⟨79, true, (226099/1000000)⟩⟩, ⟨.polynomial 31, [28, 115, 16], ⟨24, true, (450247/1000000)⟩⟩, ⟨.polynomial 90, [61, 55, 111], ⟨25, false, (312079/500000)⟩⟩, ⟨.polynomial 91, [30, 55, 111], ⟨27, true, (81661/250000)⟩⟩]
def state31 : List Endpoint := [⟨27, true, (81661/250000)⟩, ⟨25, false, (312079/500000)⟩, ⟨24, true, (450247/1000000)⟩, ⟨79, true, (226099/1000000)⟩, ⟨167, true, (167897/1000000)⟩, ⟨157, true, (172257/1000000)⟩, ⟨369, true, (63109/250000)⟩, ⟨179, true, (179791/1000000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def kept32 : List Endpoint := [⟨27, true, (81661/250000)⟩, ⟨25, false, (312079/500000)⟩, ⟨24, true, (450247/1000000)⟩, ⟨79, true, (226099/1000000)⟩, ⟨167, true, (167897/1000000)⟩, ⟨157, true, (172257/1000000)⟩, ⟨369, true, (63109/250000)⟩, ⟨179, true, (179791/1000000)⟩, ⟨139, true, (38259/100000)⟩, ⟨129, true, (112983/500000)⟩, ⟨29, true, (111299/500000)⟩, ⟨367, true, (233899/1000000)⟩, ⟨237, true, (63333/200000)⟩, ⟨14, true, (9347/31250)⟩, ⟨137, true, (163697/500000)⟩, ⟨146, true, (66357/250000)⟩, ⟨56, true, (189039/1000000)⟩, ⟨246, true, (240059/1000000)⟩, ⟨168, true, (135563/1000000)⟩, ⟨457, true, (100821/1000000)⟩, ⟨126, true, (139319/1000000)⟩, ⟨679, true, (85981/500000)⟩, ⟨569, true, (22863/100000)⟩, ⟨236, true, (46071/250000)⟩, ⟨69, true, (187419/1000000)⟩, ⟨578, true, (20219/200000)⟩, ⟨347, true, (205799/1000000)⟩, ⟨247, true, (12197/40000)⟩, ⟨47, true, (81513/500000)⟩, ⟨389, true, (80781/500000)⟩, ⟨138, true, (168277/1000000)⟩, ⟨38, true, (23197/200000)⟩, ⟨36, true, (103309/1000000)⟩, ⟨48, true, (434809/1000000)⟩, ⟨58, true, (358153/500000)⟩, ⟨35, true, (358153/500000)⟩, ⟨279, false, (410977/1000000)⟩, ⟨678, true, (53527/250000)⟩, ⟨469, false, (246381/500000)⟩, ⟨16, true, (123207/1000000)⟩, ⟨469, true, (84741/200000)⟩, ⟨468, true, (248809/1000000)⟩, ⟨157, false, (120707/500000)⟩, ⟨278, false, (274079/500000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked32 : references state31 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23, 25, 26, 27, 28, 30, 33, 35, 36, 37, 38, 39, 40, 41, 48, 52, 53, 55, 58, 59, 67, 68, 69, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept32 := by decide +kernel

def steps32 : List Step := [⟨.polynomial 92, [32, 39, 67], ⟨13, true, (79879/250000)⟩⟩, ⟨.polynomial 36, [29, 4, 63], ⟨49, true, (3857/8000)⟩⟩, ⟨.polynomial 116, [18, 58, 78], ⟨568, false, (275287/500000)⟩⟩, ⟨.polynomial 37, [42, 79, 21], ⟨18, true, (35177/100000)⟩⟩, ⟨.polynomial 117, [80, 28, 59], ⟨689, false, (484951/1000000)⟩⟩, ⟨.polynomial 93, [28, 76, 11], ⟨239, true, (13243/25000)⟩⟩, ⟨.polynomial 39, [33, 79, 25], ⟨245, true, (249373/500000)⟩⟩, ⟨.polynomial 118, [24, 27, 22], ⟨124, true, (322403/500000)⟩⟩]
def state32 : List Endpoint := [⟨124, true, (322403/500000)⟩, ⟨245, true, (249373/500000)⟩, ⟨239, true, (13243/25000)⟩, ⟨689, false, (484951/1000000)⟩, ⟨18, true, (35177/100000)⟩, ⟨568, false, (275287/500000)⟩, ⟨49, true, (3857/8000)⟩, ⟨13, true, (79879/250000)⟩] ++ kept32
theorem checked32 : replayWithCorners facts clauses kept32 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 94, [25, 79, 48], ⟨249, true, (189191/250000)⟩⟩, ⟨.polynomial 41, [83, 80, 31], ⟨259, true, (41463/100000)⟩⟩, ⟨.polynomial 95, [30, 82, 14], ⟨127, true, (50027/125000)⟩⟩, ⟨.polynomial 42, [83, 82, 32], ⟨279, true, (178981/500000)⟩⟩, ⟨.polynomial 43, [38, 78, 74], ⟨349, true, (391799/1000000)⟩⟩, ⟨.polynomial 119, [81, 27, 18], ⟨135, true, (592651/1000000)⟩⟩, ⟨.polynomial 44, [82, 25, 75], ⟨356, true, (419899/1000000)⟩⟩, ⟨.polynomial 120, [34, 78, 20], ⟨145, true, (183039/500000)⟩⟩]
def state33 : List Endpoint := [⟨145, true, (183039/500000)⟩, ⟨356, true, (419899/1000000)⟩, ⟨135, true, (592651/1000000)⟩, ⟨349, true, (391799/1000000)⟩, ⟨279, true, (178981/500000)⟩, ⟨127, true, (50027/125000)⟩, ⟨259, true, (41463/100000)⟩, ⟨249, true, (189191/250000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 45, [79, 78, 23], ⟨149, true, (365791/1000000)⟩⟩, ⟨.polynomial 121, [58, 57, 12], ⟨489, true, (187563/1000000)⟩⟩, ⟨.polynomial 96, [79, 43, 55], ⟨568, true, (408203/1000000)⟩⟩, ⟨.polynomial 122, [9, 55], ⟨579, true, (98717/1000000)⟩⟩, ⟨.polynomial 123, [22, 78], ⟨28, true, (181413/1000000)⟩⟩, ⟨.polynomial 46, [11, 22], ⟨59, true, (161653/1000000)⟩⟩, ⟨.polynomial 47, [5, 60], ⟨169, true, (37919/200000)⟩⟩, ⟨.polynomial 48, [16, 76], ⟨345, true, (169561/1000000)⟩⟩]
def state34 : List Endpoint := [⟨345, true, (169561/1000000)⟩, ⟨169, true, (37919/200000)⟩, ⟨59, true, (161653/1000000)⟩, ⟨28, true, (181413/1000000)⟩, ⟨579, true, (98717/1000000)⟩, ⟨568, true, (408203/1000000)⟩, ⟨489, true, (187563/1000000)⟩, ⟨149, true, (365791/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 124, [8], ⟨134, false, (316961/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [85, 10, 41, 57, 58, 94, 90], ⟨468, true, (131151/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [82, 7, 102, 42, 61, 57], ⟨36, true, (53171/500000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [79, 94, 47, 50, 54, 53, 90], ⟨467, true, (30767/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [80, 95, 48, 51, 19, 15, 11], ⟨469, true, (434457/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [80, 35, 100, 52, 108, 28, 106], ⟨16, true, (124199/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [79, 45, 50, 47, 105, 99, 60], ⟨368, true, (57223/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [79, 2, 102, 48, 79], ⟨246, false, (300003/1000000)⟩⟩]
def state35 : List Endpoint := [⟨246, false, (300003/1000000)⟩, ⟨368, true, (57223/500000)⟩, ⟨16, true, (124199/1000000)⟩, ⟨469, true, (434457/1000000)⟩, ⟨467, true, (30767/200000)⟩, ⟨36, true, (53171/500000)⟩, ⟨468, true, (131151/500000)⟩, ⟨134, false, (316961/500000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.barycentric ⟨(2,4,9), 7, 0,4, true⟩, [80, 94, 20, 59, 34, 89], ⟨47, false, (238671/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [81, 95, 21, 60, 81], ⟨247, false, (188249/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [82, 96, 22, 61, 43, 17], ⟨179, true, (183639/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 0,2, false⟩, [71, 56, 106, 107, 35, 45], ⟨26, true, (124287/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [72, 57, 107, 108, 48, 30], ⟨236, true, (23941/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [73, 58, 108, 109, 64, 28], ⟨246, true, (240249/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [74, 59, 109, 110, 27, 47], ⟨126, true, (70849/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [75, 60, 110, 111, 90, 105], ⟨369, false, (10893/31250)⟩⟩]
def state36 : List Endpoint := [⟨369, false, (10893/31250)⟩, ⟨126, true, (70849/500000)⟩, ⟨246, true, (240249/1000000)⟩, ⟨236, true, (23941/125000)⟩, ⟨26, true, (124287/1000000)⟩, ⟨179, true, (183639/1000000)⟩, ⟨247, false, (188249/500000)⟩, ⟨47, false, (238671/1000000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def kept37 : List Endpoint := [⟨369, false, (10893/31250)⟩, ⟨126, true, (70849/500000)⟩, ⟨246, true, (240249/1000000)⟩, ⟨236, true, (23941/125000)⟩, ⟨26, true, (124287/1000000)⟩, ⟨179, true, (183639/1000000)⟩, ⟨247, false, (188249/500000)⟩, ⟨47, false, (238671/1000000)⟩, ⟨246, false, (300003/1000000)⟩, ⟨368, true, (57223/500000)⟩, ⟨16, true, (124199/1000000)⟩, ⟨469, true, (434457/1000000)⟩, ⟨467, true, (30767/200000)⟩, ⟨36, true, (53171/500000)⟩, ⟨468, true, (131151/500000)⟩, ⟨134, false, (316961/500000)⟩, ⟨345, true, (169561/1000000)⟩, ⟨169, true, (37919/200000)⟩, ⟨59, true, (161653/1000000)⟩, ⟨28, true, (181413/1000000)⟩, ⟨579, true, (98717/1000000)⟩, ⟨568, true, (408203/1000000)⟩, ⟨489, true, (187563/1000000)⟩, ⟨149, true, (365791/1000000)⟩, ⟨145, true, (183039/500000)⟩, ⟨356, true, (419899/1000000)⟩, ⟨135, true, (592651/1000000)⟩, ⟨349, true, (391799/1000000)⟩, ⟨279, true, (178981/500000)⟩, ⟨259, true, (41463/100000)⟩, ⟨249, true, (189191/250000)⟩, ⟨124, true, (322403/500000)⟩, ⟨18, true, (35177/100000)⟩, ⟨568, false, (275287/500000)⟩, ⟨49, true, (3857/8000)⟩, ⟨157, true, (172257/1000000)⟩, ⟨369, true, (63109/250000)⟩, ⟨139, true, (38259/100000)⟩, ⟨129, true, (112983/500000)⟩, ⟨29, true, (111299/500000)⟩, ⟨367, true, (233899/1000000)⟩, ⟨14, true, (9347/31250)⟩, ⟨146, true, (66357/250000)⟩, ⟨56, true, (189039/1000000)⟩, ⟨168, true, (135563/1000000)⟩, ⟨457, true, (100821/1000000)⟩, ⟨679, true, (85981/500000)⟩, ⟨69, true, (187419/1000000)⟩, ⟨389, true, (80781/500000)⟩, ⟨138, true, (168277/1000000)⟩, ⟨48, true, (434809/1000000)⟩, ⟨58, true, (358153/500000)⟩, ⟨279, false, (410977/1000000)⟩, ⟨157, false, (120707/500000)⟩, ⟨278, false, (274079/500000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked37 : references state36 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 31, 32, 36, 37, 38, 45, 46, 48, 49, 50, 51, 53, 55, 56, 58, 59, 61, 64, 69, 70, 73, 74, 76, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 96, 97, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept37 := by decide +kernel

def steps37 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [52, 46, 79, 80, 60, 71, 23], ⟨146, false, (357439/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [59, 36, 72, 46, 51, 52, 33], ⟨78, true, (113207/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [60, 37, 73, 47, 16, 23, 46], ⟨678, true, (117243/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [60, 72, 15, 48, 37, 21, 50], ⟨79, true, (235169/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [60, 9, 74, 75, 45, 38], ⟨47, true, (43947/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [61, 10, 75, 76, 91, 15, 52], ⟨67, true, (24253/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [62, 11, 76, 77, 37, 36], ⟨247, true, (157687/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,6, false⟩, [63, 12, 77, 78, 15, 8, 86], ⟨267, false, (56091/500000)⟩⟩]
def state37 : List Endpoint := [⟨267, false, (56091/500000)⟩, ⟨247, true, (157687/500000)⟩, ⟨67, true, (24253/200000)⟩, ⟨47, true, (43947/250000)⟩, ⟨79, true, (235169/1000000)⟩, ⟨678, true, (117243/500000)⟩, ⟨78, true, (113207/250000)⟩, ⟨146, false, (357439/1000000)⟩] ++ kept37
theorem checked37 : replayWithCorners facts clauses kept37 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [64, 13, 78, 79, 67, 46], ⟨279, false, (50529/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [65, 14, 79, 80, 87, 36], ⟨347, true, (205841/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [66, 15, 80, 81, 87, 59, 58], ⟨378, true, (62683/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,5, false⟩, [67, 16, 81, 82, 35, 83], ⟨457, true, (103299/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [68, 17, 82, 83, 54, 23], ⟨467, true, (39371/250000)⟩⟩, ⟨.polynomial 53, [17, 99, 15], ⟨24, true, (7149/15625)⟩⟩, ⟨.polynomial 54, [18, 57, 96], ⟨25, true, (203163/500000)⟩⟩, ⟨.polynomial 55, [19, 9, 95], ⟨27, true, (42319/125000)⟩⟩]
def state38 : List Endpoint := [⟨27, true, (42319/125000)⟩, ⟨25, true, (203163/500000)⟩, ⟨24, true, (7149/15625)⟩, ⟨467, true, (39371/250000)⟩, ⟨457, true, (103299/1000000)⟩, ⟨378, true, (62683/500000)⟩, ⟨347, true, (205841/1000000)⟩, ⟨279, false, (50529/125000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 56, [29, 26, 91], ⟨13, true, (323541/1000000)⟩⟩, ⟨.polynomial 58, [103, 101, 31], ⟨48, true, (224151/500000)⟩⟩, ⟨.polynomial 59, [13, 14, 88], ⟨49, true, (503957/1000000)⟩⟩, ⟨.polynomial 60, [22, 20, 94], ⟨123, true, (213113/500000)⟩⟩, ⟨.polynomial 61, [23, 99, 56], ⟨239, true, (134241/250000)⟩⟩, ⟨.polynomial 125, [14, 102, 9], ⟨245, true, (511673/1000000)⟩⟩, ⟨.polynomial 98, [24, 23, 64], ⟨124, true, (5179/8000)⟩⟩, ⟨.polynomial 126, [25, 102, 34], ⟨249, true, (383853/500000)⟩⟩]
def state39 : List Endpoint := [⟨249, true, (383853/500000)⟩, ⟨124, true, (5179/8000)⟩, ⟨245, true, (511673/1000000)⟩, ⟨239, true, (134241/250000)⟩, ⟨123, true, (213113/500000)⟩, ⟨49, true, (503957/1000000)⟩, ⟨48, true, (224151/500000)⟩, ⟨13, true, (323541/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 99, [15, 104, 103], ⟨679, false, (27279/125000)⟩⟩, ⟨.polynomial 63, [15, 99, 95], ⟨349, true, (391841/1000000)⟩⟩, ⟨.polynomial 64, [14, 13, 95], ⟨456, true, (353783/1000000)⟩⟩, ⟨.polynomial 64, [84, 14, 96], ⟨457, false, (38051/200000)⟩⟩, ⟨.polynomial 2, [99, 98, 33], ⟨149, true, (369639/1000000)⟩⟩, ⟨.polynomial 68, [13, 108, 68, 109, 20], ⟨26, true, (129101/1000000)⟩⟩, ⟨.polynomial 6, [10, 107, 113, 108, 94], ⟨138, true, (21857/125000)⟩⟩, ⟨.polynomial 102, [114, 5, 10, 108, 95], ⟨389, true, (21387/125000)⟩⟩]
def state40 : List Endpoint := [⟨389, true, (21387/125000)⟩, ⟨138, true, (21857/125000)⟩, ⟨26, true, (129101/1000000)⟩, ⟨149, true, (369639/1000000)⟩, ⟨457, false, (38051/200000)⟩, ⟨456, true, (353783/1000000)⟩, ⟨349, true, (391841/1000000)⟩, ⟨679, false, (27279/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨389, true, (21387/125000)⟩, ⟨138, true, (21857/125000)⟩, ⟨26, true, (129101/1000000)⟩, ⟨149, true, (369639/1000000)⟩, ⟨457, false, (38051/200000)⟩, ⟨456, true, (353783/1000000)⟩, ⟨349, true, (391841/1000000)⟩, ⟨679, false, (27279/125000)⟩, ⟨249, true, (383853/500000)⟩, ⟨124, true, (5179/8000)⟩, ⟨245, true, (511673/1000000)⟩, ⟨49, true, (503957/1000000)⟩, ⟨48, true, (224151/500000)⟩, ⟨13, true, (323541/1000000)⟩, ⟨27, true, (42319/125000)⟩, ⟨25, true, (203163/500000)⟩, ⟨24, true, (7149/15625)⟩, ⟨467, true, (39371/250000)⟩, ⟨378, true, (62683/500000)⟩, ⟨279, false, (50529/125000)⟩, ⟨267, false, (56091/500000)⟩, ⟨67, true, (24253/200000)⟩, ⟨678, true, (117243/500000)⟩, ⟨78, true, (113207/250000)⟩, ⟨146, false, (357439/1000000)⟩, ⟨369, false, (10893/31250)⟩, ⟨247, false, (188249/500000)⟩, ⟨47, false, (238671/1000000)⟩, ⟨246, false, (300003/1000000)⟩, ⟨368, true, (57223/500000)⟩, ⟨16, true, (124199/1000000)⟩, ⟨469, true, (434457/1000000)⟩, ⟨468, true, (131151/500000)⟩, ⟨134, false, (316961/500000)⟩, ⟨345, true, (169561/1000000)⟩, ⟨169, true, (37919/200000)⟩, ⟨28, true, (181413/1000000)⟩, ⟨579, true, (98717/1000000)⟩, ⟨489, true, (187563/1000000)⟩, ⟨356, true, (419899/1000000)⟩, ⟨135, true, (592651/1000000)⟩, ⟨279, true, (178981/500000)⟩, ⟨259, true, (41463/100000)⟩, ⟨568, false, (275287/500000)⟩, ⟨157, true, (172257/1000000)⟩, ⟨369, true, (63109/250000)⟩, ⟨139, true, (38259/100000)⟩, ⟨29, true, (111299/500000)⟩, ⟨367, true, (233899/1000000)⟩, ⟨14, true, (9347/31250)⟩, ⟨69, true, (187419/1000000)⟩, ⟨157, false, (120707/500000)⟩, ⟨278, false, (274079/500000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 21, 23, 24, 26, 29, 30, 31, 32, 38, 39, 40, 41, 42, 43, 46, 47, 48, 49, 51, 52, 54, 57, 58, 60, 61, 65, 67, 68, 69, 71, 72, 73, 79, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 127, [34, 1, 73, 40, 33], ⟨358, true, (26743/200000)⟩⟩, ⟨.polynomial 71, [50, 68, 12, 69, 55], ⟨47, true, (180701/1000000)⟩⟩, ⟨.polynomial 128, [51, 40, 14, 5, 65], ⟨148, true, (348889/1000000)⟩⟩, ⟨.polynomial 7, [12, 70, 11, 71, 57], ⟨247, true, (63683/200000)⟩⟩, ⟨.polynomial 8, [78, 71, 10, 72, 58], ⟨347, true, (205851/1000000)⟩⟩, ⟨.polynomial 129, [7, 71, 26, 83, 25], ⟨56, true, (41511/200000)⟩⟩, ⟨.polynomial 104, [27, 81, 56, 82, 13], ⟨26, true, (65773/500000)⟩⟩, ⟨.polynomial 130, [1, 36, 87, 46, 50], ⟨36, true, (11407/100000)⟩⟩]
def state41 : List Endpoint := [⟨36, true, (11407/100000)⟩, ⟨26, true, (65773/500000)⟩, ⟨56, true, (41511/200000)⟩, ⟨347, true, (205851/1000000)⟩, ⟨247, true, (63683/200000)⟩, ⟨148, true, (348889/1000000)⟩, ⟨47, true, (180701/1000000)⟩, ⟨358, true, (26743/200000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.polynomial 105, [90, 43, 38, 39, 32], ⟨69, true, (20029/100000)⟩⟩, ⟨.polynomial 107, [85, 54, 84, 57, 16], ⟨236, true, (51813/250000)⟩⟩, ⟨.polynomial 74, [88, 41, 85, 15, 38], ⟨569, true, (244351/1000000)⟩⟩, ⟨.polynomial 108, [87, 42, 86, 28, 18], ⟨246, true, (7883/31250)⟩⟩, ⟨.polynomial 108, [88, 43, 87, 29, 40], ⟨679, true, (183499/1000000)⟩⟩, ⟨.polynomial 131, [30, 2, 44, 79, 20], ⟨456, true, (361477/1000000)⟩⟩, ⟨.polynomial 132, [28, 81, 12, 55, 40], ⟨79, true, (255431/1000000)⟩⟩, ⟨.polynomial 133, [36, 52, 0, 81, 22], ⟨57, true, (81853/500000)⟩⟩]
def state42 : List Endpoint := [⟨57, true, (81853/500000)⟩, ⟨79, true, (255431/1000000)⟩, ⟨456, true, (361477/1000000)⟩, ⟨679, true, (183499/1000000)⟩, ⟨246, true, (7883/31250)⟩, ⟨569, true, (244351/1000000)⟩, ⟨236, true, (51813/250000)⟩, ⟨69, true, (20029/100000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 111, [33, 53, 83, 82, 23], ⟨457, true, (110869/1000000)⟩⟩, ⟨.polynomial 134, [53, 35, 40, 96, 69], ⟨38, true, (29579/250000)⟩⟩, ⟨.polynomial 16, [65, 21, 99, 26, 81], ⟨129, true, (120861/500000)⟩⟩, ⟨.polynomial 135, [85, 30, 56, 101, 8, 17, 26], ⟨45, true, (229579/500000)⟩⟩, ⟨.polynomial 76, [54, 100, 6, 2, 59, 32, 82], ⟨346, true, (296391/1000000)⟩⟩, ⟨.polynomial 136, [70, 63, 24, 36, 102, 31, 84], ⟨125, true, (506159/1000000)⟩⟩, ⟨.polynomial 20, [90, 64, 89, 0, 25, 99, 75], ⟨245, true, (16499/31250)⟩⟩, ⟨.polynomial 78, [72, 98, 26, 16, 104, 11, 86], ⟨126, true, (31427/200000)⟩⟩]
def state43 : List Endpoint := [⟨126, true, (31427/200000)⟩, ⟨245, true, (16499/31250)⟩, ⟨125, true, (506159/1000000)⟩, ⟨346, true, (296391/1000000)⟩, ⟨45, true, (229579/500000)⟩, ⟨129, true, (120861/500000)⟩, ⟨38, true, (29579/250000)⟩, ⟨457, true, (110869/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 21, [92, 99, 91, 0, 27, 100, 52], ⟨179, true, (3002/15625)⟩⟩, ⟨.polynomial 21, [93, 100, 92, 1, 28, 101, 78], ⟨246, true, (10143/40000)⟩⟩, ⟨.polynomial 79, [92, 73, 47, 68, 10, 101, 45], ⟨56, true, (213259/1000000)⟩⟩, ⟨.polynomial 22, [101, 102, 98, 35, 6, 8, 87], ⟨146, true, (283883/1000000)⟩⟩, ⟨.polynomial 137, [94, 36, 45, 70, 11, 103, 47], ⟨456, true, (72733/200000)⟩⟩, ⟨.polynomial 138, [9, 58, 98, 21, 41, 68, 91], ⟨346, true, (301939/1000000)⟩⟩, ⟨.polynomial 81, [33, 22, 111, 0, 41, 101, 55], ⟨14, true, (13439/40000)⟩⟩, ⟨.polynomial 139, [6, 23, 16, 102, 112, 79, 56], ⟨17, true, (96713/500000)⟩⟩]
def state44 : List Endpoint := [⟨17, true, (96713/500000)⟩, ⟨14, true, (13439/40000)⟩, ⟨346, true, (301939/1000000)⟩, ⟨456, true, (72733/200000)⟩, ⟨146, true, (283883/1000000)⟩, ⟨56, true, (213259/1000000)⟩, ⟨246, true, (10143/40000)⟩, ⟨179, true, (3002/15625)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def kept45 : List Endpoint := [⟨17, true, (96713/500000)⟩, ⟨14, true, (13439/40000)⟩, ⟨346, true, (301939/1000000)⟩, ⟨456, true, (72733/200000)⟩, ⟨146, true, (283883/1000000)⟩, ⟨56, true, (213259/1000000)⟩, ⟨246, true, (10143/40000)⟩, ⟨126, true, (31427/200000)⟩, ⟨245, true, (16499/31250)⟩, ⟨129, true, (120861/500000)⟩, ⟨457, true, (110869/1000000)⟩, ⟨679, true, (183499/1000000)⟩, ⟨569, true, (244351/1000000)⟩, ⟨236, true, (51813/250000)⟩, ⟨69, true, (20029/100000)⟩, ⟨36, true, (11407/100000)⟩, ⟨26, true, (65773/500000)⟩, ⟨347, true, (205851/1000000)⟩, ⟨247, true, (63683/200000)⟩, ⟨148, true, (348889/1000000)⟩, ⟨47, true, (180701/1000000)⟩, ⟨358, true, (26743/200000)⟩, ⟨389, true, (21387/125000)⟩, ⟨138, true, (21857/125000)⟩, ⟨149, true, (369639/1000000)⟩, ⟨457, false, (38051/200000)⟩, ⟨679, false, (27279/125000)⟩, ⟨48, true, (224151/500000)⟩, ⟨13, true, (323541/1000000)⟩, ⟨24, true, (7149/15625)⟩, ⟨378, true, (62683/500000)⟩, ⟨279, false, (50529/125000)⟩, ⟨67, true, (24253/200000)⟩, ⟨678, true, (117243/500000)⟩, ⟨146, false, (357439/1000000)⟩, ⟨369, false, (10893/31250)⟩, ⟨47, false, (238671/1000000)⟩, ⟨16, true, (124199/1000000)⟩, ⟨469, true, (434457/1000000)⟩, ⟨468, true, (131151/500000)⟩, ⟨134, false, (316961/500000)⟩, ⟨169, true, (37919/200000)⟩, ⟨579, true, (98717/1000000)⟩, ⟨356, true, (419899/1000000)⟩, ⟨279, true, (178981/500000)⟩, ⟨157, true, (172257/1000000)⟩, ⟨139, true, (38259/100000)⟩, ⟨157, false, (120707/500000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked45 : references state44 [0, 1, 2, 3, 4, 5, 6, 8, 9, 13, 15, 19, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35, 36, 39, 44, 45, 48, 50, 51, 53, 54, 56, 57, 59, 62, 63, 64, 65, 67, 69, 71, 73, 76, 78, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept45 := by decide +kernel

def steps45 : List Step := [⟨.polynomial 27, [43, 63, 61, 68, 66, 4, 51], ⟨367, true, (239177/1000000)⟩⟩, ⟨.polynomial 28, [27, 52, 62, 25, 13, 64, 5], ⟨579, false, (165553/1000000)⟩⟩, ⟨.polynomial 83, [79, 40, 11, 78, 77, 8, 36], ⟨29, true, (241907/1000000)⟩⟩, ⟨.polynomial 84, [31, 41, 49, 79, 78, 5, 37], ⟨39, true, (285679/500000)⟩⟩, ⟨.polynomial 85, [81, 66, 79, 22, 1, 67, 40], ⟨129, true, (254571/1000000)⟩⟩, ⟨.polynomial 86, [33, 67, 80, 22, 1, 68, 41], ⟨139, true, (85783/200000)⟩⟩, ⟨.polynomial 140, [7, 18, 30, 11, 81, 9, 64], ⟨156, true, (153159/500000)⟩⟩, ⟨.polynomial 113, [70, 19, 69, 0, 31, 68, 57], ⟨179, true, (194193/1000000)⟩⟩]
def state45 : List Endpoint := [⟨179, true, (194193/1000000)⟩, ⟨156, true, (153159/500000)⟩, ⟨139, true, (85783/200000)⟩, ⟨129, true, (254571/1000000)⟩, ⟨39, true, (285679/500000)⟩, ⟨29, true, (241907/1000000)⟩, ⟨579, false, (165553/1000000)⟩, ⟨367, true, (239177/1000000)⟩] ++ kept45
theorem checked45 : replayWithCorners facts clauses kept45 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 113, [71, 20, 70, 1, 32, 69, 56], ⟨456, true, (47067/125000)⟩⟩, ⟨.polynomial 141, [28, 75, 32, 19, 76, 54, 49], ⟨578, true, (26759/250000)⟩⟩, ⟨.polynomial 87, [75, 52, 51, 76, 4, 71, 57], ⟨369, true, (276297/1000000)⟩⟩, ⟨.polynomial 87, [76, 53, 52, 77, 5, 72, 46], ⟨157, true, (47839/250000)⟩⟩, ⟨.polynomial 142, [3, 12, 17, 75, 88, 0, 71], ⟨167, true, (96093/500000)⟩⟩, ⟨.polynomial 115, [42, 5, 14, 57, 90, 75, 66], ⟨79, true, (258443/1000000)⟩⟩, ⟨.polynomial 91, [30, 46, 84], ⟨27, true, (345811/1000000)⟩⟩, ⟨.polynomial 92, [30, 52, 80], ⟨13, true, (331269/1000000)⟩⟩]
def state46 : List Endpoint := [⟨13, true, (331269/1000000)⟩, ⟨27, true, (345811/1000000)⟩, ⟨79, true, (258443/1000000)⟩, ⟨167, true, (96093/500000)⟩, ⟨157, true, (47839/250000)⟩, ⟨369, true, (276297/1000000)⟩, ⟨578, true, (26759/250000)⟩, ⟨456, true, (47067/125000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 36, [36, 2, 78], ⟨49, true, (33259/62500)⟩⟩, ⟨.polynomial 116, [22, 74, 91], ⟨568, false, (263177/500000)⟩⟩, ⟨.polynomial 118, [24, 25, 22], ⟨124, true, (694593/1000000)⟩⟩, ⟨.polynomial 94, [25, 88, 57], ⟨249, true, (97629/125000)⟩⟩, ⟨.polynomial 94, [26, 72, 89], ⟨469, false, (96177/200000)⟩⟩, ⟨.polynomial 41, [93, 90, 33], ⟨259, true, (430351/1000000)⟩⟩, ⟨.polynomial 143, [93, 53, 20], ⟨259, false, (95357/200000)⟩⟩, ⟨.polynomial 95, [30, 93, 10], ⟨127, true, (442321/1000000)⟩⟩]
def state47 : List Endpoint := [⟨127, true, (442321/1000000)⟩, ⟨259, false, (95357/200000)⟩, ⟨259, true, (430351/1000000)⟩, ⟨469, false, (96177/200000)⟩, ⟨249, true, (97629/125000)⟩, ⟨124, true, (694593/1000000)⟩, ⟨568, false, (263177/500000)⟩, ⟨49, true, (33259/62500)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨127, true, (442321/1000000)⟩, ⟨259, false, (95357/200000)⟩, ⟨259, true, (430351/1000000)⟩, ⟨469, false, (96177/200000)⟩, ⟨249, true, (97629/125000)⟩, ⟨124, true, (694593/1000000)⟩, ⟨568, false, (263177/500000)⟩, ⟨49, true, (33259/62500)⟩, ⟨13, true, (331269/1000000)⟩, ⟨27, true, (345811/1000000)⟩, ⟨167, true, (96093/500000)⟩, ⟨157, true, (47839/250000)⟩, ⟨369, true, (276297/1000000)⟩, ⟨578, true, (26759/250000)⟩, ⟨456, true, (47067/125000)⟩, ⟨179, true, (194193/1000000)⟩, ⟨129, true, (254571/1000000)⟩, ⟨29, true, (241907/1000000)⟩, ⟨579, false, (165553/1000000)⟩, ⟨367, true, (239177/1000000)⟩, ⟨14, true, (13439/40000)⟩, ⟨346, true, (301939/1000000)⟩, ⟨146, true, (283883/1000000)⟩, ⟨56, true, (213259/1000000)⟩, ⟨246, true, (10143/40000)⟩, ⟨126, true, (31427/200000)⟩, ⟨245, true, (16499/31250)⟩, ⟨679, true, (183499/1000000)⟩, ⟨569, true, (244351/1000000)⟩, ⟨236, true, (51813/250000)⟩, ⟨69, true, (20029/100000)⟩, ⟨36, true, (11407/100000)⟩, ⟨347, true, (205851/1000000)⟩, ⟨247, true, (63683/200000)⟩, ⟨358, true, (26743/200000)⟩, ⟨389, true, (21387/125000)⟩, ⟨138, true, (21857/125000)⟩, ⟨457, false, (38051/200000)⟩, ⟨48, true, (224151/500000)⟩, ⟨378, true, (62683/500000)⟩, ⟨279, false, (50529/125000)⟩, ⟨678, true, (117243/500000)⟩, ⟨468, true, (131151/500000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 19, 21, 22, 23, 25, 26, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 41, 42, 45, 46, 47, 49, 51, 54, 55, 57, 63, 72, 73, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 93, 94, 96, 97, 98, 99, 100, 101] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 42, [62, 61, 27], ⟨279, true, (369499/1000000)⟩⟩, ⟨.polynomial 43, [33, 58, 56], ⟨349, true, (391851/1000000)⟩⟩, ⟨.polynomial 44, [61, 21, 56], ⟨356, true, (425177/1000000)⟩⟩, ⟨.polynomial 144, [17, 45, 9], ⟨458, true, (28121/250000)⟩⟩, ⟨.polynomial 145, [18, 7, 32], ⟨459, true, (70001/500000)⟩⟩, ⟨.polynomial 146, [42, 60, 23], ⟨459, false, (32851/125000)⟩⟩, ⟨.polynomial 45, [62, 50, 21], ⟨479, false, (3941/31250)⟩⟩, ⟨.polynomial 45, [63, 62, 22], ⟨149, true, (380193/1000000)⟩⟩]
def state48 : List Endpoint := [⟨149, true, (380193/1000000)⟩, ⟨479, false, (3941/31250)⟩, ⟨459, false, (32851/125000)⟩, ⟨459, true, (70001/500000)⟩, ⟨458, true, (28121/250000)⟩, ⟨356, true, (425177/1000000)⟩, ⟨349, true, (391851/1000000)⟩, ⟨279, true, (369499/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 96, [62, 21, 49], ⟨568, true, (217261/500000)⟩⟩, ⟨.polynomial 47, [1, 12], ⟨169, true, (100737/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [63, 7, 33, 41, 48, 70, 6], ⟨468, true, (273819/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [61, 2, 76, 34, 64, 45], ⟨356, false, (501671/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [61, 70, 37, 41, 45, 44, 68], ⟨467, true, (31891/200000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [62, 71, 38, 42, 17, 11, 5], ⟨469, true, (223679/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [62, 26, 75, 43, 82, 22, 80], ⟨16, true, (62909/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [61, 1, 76, 39, 61], ⟨246, false, (143551/500000)⟩⟩]
def state49 : List Endpoint := [⟨246, false, (143551/500000)⟩, ⟨16, true, (62909/500000)⟩, ⟨469, true, (223679/500000)⟩, ⟨467, true, (31891/200000)⟩, ⟨356, false, (501671/1000000)⟩, ⟨468, true, (273819/1000000)⟩, ⟨169, true, (100737/500000)⟩, ⟨568, true, (217261/500000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [62, 2, 77, 40, 18, 11], ⟨569, true, (621/2500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,1, true⟩, [63, 72, 16, 50, 85, 37, 83], ⟨17, true, (201499/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,9, true⟩, [64, 73, 17, 51, 35, 25], ⟨79, true, (52963/200000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,4, true⟩, [65, 74, 18, 52, 65], ⟨247, false, (364961/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 4,5, false⟩, [66, 75, 19, 53, 46, 15], ⟨457, true, (113213/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 1,9, true⟩, [67, 76, 20, 54, 37, 13], ⟨179, true, (39677/200000)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 2,4, false⟩, [23, 5, 83, 85, 48, 26], ⟨246, true, (7979/31250)⟩⟩, ⟨.barycentric ⟨(2,5,9), 6, 4,5, true⟩, [24, 6, 84, 86, 70, 17], ⟨456, false, (54849/125000)⟩⟩]
def state50 : List Endpoint := [⟨456, false, (54849/125000)⟩, ⟨246, true, (7979/31250)⟩, ⟨179, true, (39677/200000)⟩, ⟨457, true, (113213/1000000)⟩, ⟨247, false, (364961/1000000)⟩, ⟨79, true, (52963/200000)⟩, ⟨17, true, (201499/1000000)⟩, ⟨569, true, (621/2500)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def kept51 : List Endpoint := [⟨456, false, (54849/125000)⟩, ⟨246, true, (7979/31250)⟩, ⟨179, true, (39677/200000)⟩, ⟨457, true, (113213/1000000)⟩, ⟨247, false, (364961/1000000)⟩, ⟨79, true, (52963/200000)⟩, ⟨17, true, (201499/1000000)⟩, ⟨569, true, (621/2500)⟩, ⟨246, false, (143551/500000)⟩, ⟨16, true, (62909/500000)⟩, ⟨469, true, (223679/500000)⟩, ⟨467, true, (31891/200000)⟩, ⟨356, false, (501671/1000000)⟩, ⟨468, true, (273819/1000000)⟩, ⟨169, true, (100737/500000)⟩, ⟨479, false, (3941/31250)⟩, ⟨356, true, (425177/1000000)⟩, ⟨127, true, (442321/1000000)⟩, ⟨249, true, (97629/125000)⟩, ⟨124, true, (694593/1000000)⟩, ⟨568, false, (263177/500000)⟩, ⟨49, true, (33259/62500)⟩, ⟨27, true, (345811/1000000)⟩, ⟨167, true, (96093/500000)⟩, ⟨157, true, (47839/250000)⟩, ⟨129, true, (254571/1000000)⟩, ⟨29, true, (241907/1000000)⟩, ⟨14, true, (13439/40000)⟩, ⟨346, true, (301939/1000000)⟩, ⟨146, true, (283883/1000000)⟩, ⟨679, true, (183499/1000000)⟩, ⟨69, true, (20029/100000)⟩, ⟨389, true, (21387/125000)⟩, ⟨138, true, (21857/125000)⟩, ⟨378, true, (62683/500000)⟩, ⟨279, false, (50529/125000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨239, false, (168801/250000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked51 : references state50 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 21, 24, 28, 29, 30, 31, 33, 34, 35, 40, 41, 44, 45, 46, 51, 54, 59, 60, 63, 64, 67, 68, 69, 70, 72, 75, 76, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91] = some kept51 := by decide +kernel

def steps51 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 0,2, false⟩, [35, 30, 50, 51, 22, 26], ⟨26, true, (135213/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [36, 31, 51, 52, 18, 26], ⟨126, true, (160331/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [37, 32, 52, 53, 55, 36, 34], ⟨368, true, (118413/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [38, 33, 53, 54, 43, 49], ⟨369, false, (171563/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,7, true⟩, [39, 34, 54, 55, 8, 48], ⟨467, false, (35127/200000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [40, 35, 55, 56, 44, 20], ⟨469, false, (237867/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,6, true⟩, [44, 30, 51, 9, 34, 22, 53], ⟨367, true, (12079/50000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 6,9, true⟩, [7, 50, 18, 10, 17, 14], ⟨679, true, (92541/500000)⟩⟩]
def state51 : List Endpoint := [⟨679, true, (92541/500000)⟩, ⟨367, true, (12079/50000)⟩, ⟨469, false, (237867/500000)⟩, ⟨467, false, (35127/200000)⟩, ⟨369, false, (171563/500000)⟩, ⟨368, true, (118413/1000000)⟩, ⟨126, true, (160331/1000000)⟩, ⟨26, true, (135213/1000000)⟩] ++ kept51
theorem checked51 : replayWithCorners facts clauses kept51 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [45, 10, 52, 53, 35, 29], ⟨47, true, (9767/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [46, 11, 53, 54, 64, 18, 40], ⟨67, true, (62263/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [47, 12, 54, 55, 29, 28], ⟨247, true, (166019/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [48, 13, 55, 56, 50, 36], ⟨279, false, (79559/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [49, 14, 56, 57, 61, 45, 44], ⟨378, true, (128991/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [50, 15, 57, 58, 42, 23], ⟨467, true, (8227/50000)⟩⟩, ⟨.barycentric ⟨(4,9,6), 7, 2,6, false⟩, [8, 6, 58, 0, 22, 64], ⟨267, false, (99513/1000000)⟩⟩, ⟨.polynomial 55, [14, 5, 66], ⟨27, true, (352739/1000000)⟩⟩]
def state52 : List Endpoint := [⟨27, true, (352739/1000000)⟩, ⟨267, false, (99513/1000000)⟩, ⟨467, true, (8227/50000)⟩, ⟨378, true, (128991/1000000)⟩, ⟨279, false, (79559/200000)⟩, ⟨247, true, (166019/500000)⟩, ⟨67, true, (62263/500000)⟩, ⟨47, true, (9767/50000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.polynomial 58, [71, 70, 29], ⟨48, true, (459819/1000000)⟩⟩, ⟨.polynomial 59, [8, 22, 61], ⟨49, true, (110631/200000)⟩⟩, ⟨.polynomial 126, [19, 68, 28], ⟨249, true, (397843/500000)⟩⟩, ⟨.polynomial 147, [17, 70, 42], ⟨127, true, (445517/1000000)⟩⟩, ⟨.polynomial 99, [71, 70, 12], ⟨279, true, (185541/500000)⟩⟩, ⟨.polynomial 99, [9, 72, 71], ⟨679, false, (42359/200000)⟩⟩, ⟨.polynomial 2, [67, 66, 24], ⟨149, true, (76877/200000)⟩⟩, ⟨.polynomial 70, [12, 73, 4, 74, 11], ⟨246, true, (263649/1000000)⟩⟩]
def state53 : List Endpoint := [⟨246, true, (263649/1000000)⟩, ⟨149, true, (76877/200000)⟩, ⟨679, false, (42359/200000)⟩, ⟨279, true, (185541/500000)⟩, ⟨127, true, (445517/1000000)⟩, ⟨249, true, (397843/500000)⟩, ⟨49, true, (110631/200000)⟩, ⟨48, true, (459819/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨246, true, (263649/1000000)⟩, ⟨149, true, (76877/200000)⟩, ⟨679, false, (42359/200000)⟩, ⟨279, true, (185541/500000)⟩, ⟨127, true, (445517/1000000)⟩, ⟨49, true, (110631/200000)⟩, ⟨48, true, (459819/1000000)⟩, ⟨27, true, (352739/1000000)⟩, ⟨267, false, (99513/1000000)⟩, ⟨378, true, (128991/1000000)⟩, ⟨279, false, (79559/200000)⟩, ⟨367, true, (12079/50000)⟩, ⟨469, false, (237867/500000)⟩, ⟨467, false, (35127/200000)⟩, ⟨369, false, (171563/500000)⟩, ⟨368, true, (118413/1000000)⟩, ⟨456, false, (54849/125000)⟩, ⟨247, false, (364961/1000000)⟩, ⟨17, true, (201499/1000000)⟩, ⟨246, false, (143551/500000)⟩, ⟨469, true, (223679/500000)⟩, ⟨356, false, (501671/1000000)⟩, ⟨468, true, (273819/1000000)⟩, ⟨169, true, (100737/500000)⟩, ⟨568, false, (263177/500000)⟩, ⟨129, true, (254571/1000000)⟩, ⟨14, true, (13439/40000)⟩, ⟨346, true, (301939/1000000)⟩, ⟨179, false, (45461/200000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 6, 7, 8, 9, 11, 12, 17, 18, 19, 20, 21, 24, 28, 30, 32, 34, 36, 37, 38, 44, 49, 51, 52, 60, 61, 65, 66, 67, 68, 69, 71, 72, 74, 75, 76, 79] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.polynomial 148, [4, 37, 25, 38, 10], ⟨126, true, (20459/125000)⟩⟩, ⟨.polynomial 149, [27, 21, 41, 2, 31], ⟨146, true, (292639/1000000)⟩⟩, ⟨.polynomial 71, [28, 35, 7, 36, 31], ⟨47, true, (50017/250000)⟩⟩, ⟨.polynomial 150, [1, 36, 37, 23, 32], ⟨467, true, (16651/100000)⟩⟩, ⟨.polynomial 150, [33, 17, 38, 24, 37], ⟨146, false, (333189/1000000)⟩⟩, ⟨.polynomial 151, [5, 40, 4, 32, 0], ⟨236, true, (221911/1000000)⟩⟩, ⟨.polynomial 152, [0, 38, 45, 17, 14], ⟨356, true, (108289/250000)⟩⟩, ⟨.polynomial 153, [7, 39, 46, 3, 15], ⟨456, true, (80401/200000)⟩⟩]
def state54 : List Endpoint := [⟨456, true, (80401/200000)⟩, ⟨356, true, (108289/250000)⟩, ⟨236, true, (221911/1000000)⟩, ⟨146, false, (333189/1000000)⟩, ⟨467, true, (16651/100000)⟩, ⟨47, true, (50017/250000)⟩, ⟨146, true, (292639/1000000)⟩, ⟨126, true, (20459/125000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.polynomial 74, [47, 28, 45, 0, 27], ⟨569, true, (275131/1000000)⟩⟩, ⟨.polynomial 154, [2, 31, 24, 1, 33], ⟨346, true, (157887/500000)⟩⟩, ⟨.polynomial 155, [0, 33, 45, 30, 5], ⟨369, true, (31581/100000)⟩⟩, ⟨.polynomial 155, [25, 6, 46, 31, 34], ⟨346, false, (90237/250000)⟩⟩, ⟨.polynomial 156, [27, 32, 1, 34, 0], ⟨689, true, (386337/1000000)⟩⟩, ⟨.polynomial 157, [34, 15, 2, 45, 4], ⟨367, false, (55887/200000)⟩⟩, ⟨.polynomial 158, [49, 1, 29, 37, 28], ⟨168, true, (1089/6250)⟩⟩, ⟨.polynomial 131, [11, 6, 35, 47, 31], ⟨679, true, (9961/50000)⟩⟩]
def state55 : List Endpoint := [⟨679, true, (9961/50000)⟩, ⟨168, true, (1089/6250)⟩, ⟨367, false, (55887/200000)⟩, ⟨689, true, (386337/1000000)⟩, ⟨346, false, (90237/250000)⟩, ⟨369, true, (31581/100000)⟩, ⟨346, true, (157887/500000)⟩, ⟨569, true, (275131/1000000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def steps56 : List Step := [⟨.polynomial 159, [38, 39, 36, 1, 11], ⟨689, true, (199759/500000)⟩⟩, ⟨.polynomial 160, [13, 0, 39, 1, 29], ⟨678, true, (254499/1000000)⟩⟩, ⟨.polynomial 161, [50, 1, 9, 0, 20], ⟨568, true, (101207/200000)⟩⟩, ⟨.polynomial 161, [43, 21, 51, 2, 10], ⟨678, false, (270141/1000000)⟩⟩, ⟨.polynomial 132, [27, 53, 17, 23, 37], ⟨79, true, (293309/1000000)⟩⟩, ⟨.polynomial 162, [39, 54, 0, 55, 49], ⟨47, true, (101223/500000)⟩⟩, ⟨.polynomial 163, [58, 4, 31, 54, 8], ⟨578, true, (127631/1000000)⟩⟩, ⟨.polynomial 164, [3, 54, 0, 63, 4, 1, 29], ⟨567, false, (89061/1000000)⟩⟩]
def state56 : List Endpoint := [⟨567, false, (89061/1000000)⟩, ⟨578, true, (127631/1000000)⟩, ⟨47, true, (101223/500000)⟩, ⟨79, true, (293309/1000000)⟩, ⟨678, false, (270141/1000000)⟩, ⟨568, true, (101207/200000)⟩, ⟨678, true, (254499/1000000)⟩, ⟨689, true, (199759/500000)⟩] ++ state55
theorem checked56 : replayWithCorners facts clauses state55 steps56 = some state56 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS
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
  have hstate10 := replayWithCorners_sound hs hx hr hstate9 checked10
  have hkept11 := retain_endpoints hstate10 retainChecked11
  have hstate11 := replayWithCorners_sound hs hx hr hkept11 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hstate14 := replayWithCorners_sound hs hx hr hstate13 checked14
  have hkept15 := retain_endpoints hstate14 retainChecked15
  have hstate15 := replayWithCorners_sound hs hx hr hkept15 checked15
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
  have hstate47 := replayWithCorners_sound hs hx hr hstate46 checked47
  have hkept48 := retain_endpoints hstate47 retainChecked48
  have hstate48 := replayWithCorners_sound hs hx hr hkept48 checked48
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
  exact false_of_endpoints (index := areaIndex (5,6,7))
    (l := 56) (u := 0) (low := (93/1000)) (high := (89061/1000000))
    hstate56 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmmppm
