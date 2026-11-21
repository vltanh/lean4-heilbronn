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

/-! The scalar contradiction of the AB/EF route Rmpmmpm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmmpm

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (0,4,6) false, Bracket.fact (7,9,3) true, Bracket.fact (7,2,5) false, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) false hCFQ, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩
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
  let tb19 := (Bracket.fact (7,9,3) true) :: (Bracket.fact (7,2,5) false) :: (Bracket.fact (7,0,4) true) :: tb16
  have ht19 : AllHold (SFact.Holds W) tb19 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨5, .central true, .hull 4, .hull 5, false, false⟩, ⟨2, .hull 4, .central true, .hull 3, false, true⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨569, false, (111888223641/250000000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨139, false, (309065478599/500000000000)⟩, ⟨358, false, (422664652333/1000000000000)⟩, ⟨348, false, (251593263887/1000000000000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨128, false, (19567377977/25000000000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨125, false, (197379307153/250000000000)⟩, ⟨249, false, (41373/50000)⟩, ⟨248, false, (25271166249/50000000000)⟩, ⟨124, false, (21065094193/25000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨15, false, (217413221/488281250)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨14, false, (32827/62500)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨39, false, (734533762457/1000000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨34, false, (2220585827/3125000000)⟩, ⟨25, false, (159456947917/250000000000)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (109828093643/500000000000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨345, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨49, true, (22811032573/100000000000)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (904414173/3125000000)⟩, ⟨39, true, (294502983693/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (574555690981/1000000000000)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,6,9) false (111888223641/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 6 9 false
              [(-1,[6, 13]), (1,[6]), (1,[4, 13]), (1,[7, 12]), (-1,[4, 7]), (-1,[12])] ((111888223641/250000000000))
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
    cap_seed hs (4,5,8) true (323769596013/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 5 8 true
              [(1,[4, 11]), (-1,[3, 4]), (-1,[11]), (-1,[10]), (1,[]), (1,[3, 10])] ((323769596013/1000000000000))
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
    cap_seed hs (3,5,8) false (422664652333/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 8 false
              [(-1,[4, 11]), (1,[2, 11]), (1,[10]), (-1,[2])] ((422664652333/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,8) false (251593263887/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 8 false
              [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3])] ((251593263887/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,4,5) true (431998165629/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 4 5 true
              [(1,[]), (-1,[2]), (-1,[3, 4]), (1,[2, 3])] ((431998165629/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,8,9) true (41373/50000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 8 9 true
              [(1,[10, 13]), (-1,[1, 13]), (-1,[11, 12]), (1,[1, 11])] ((41373/50000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,8) false (19567377977/25000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 8 false
              [(1,[1, 11]), (1,[5, 10]), (-1,[1, 5])] ((19567377977/25000000000))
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
    cap_seed hs (2,5,1) true (197379307153/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 5 1 true
              [(1,[4, 5]), (-1,[1, 5]), (1,[1])] ((197379307153/250000000000))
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
    cap_seed hs (2,4,8) false (25271166249/50000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 8 false
              [(-1,[11]), (1,[1, 11]), (1,[3, 10]), (-1,[1, 3])] ((25271166249/50000000000))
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
    cap_seed hs (0,5,1) true (217413221/488281250) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 1 true
              [(1,[4, 5]), (-1,[0, 4])] ((217413221/488281250))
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
    cost_seed p.domain hs (1,6,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,1,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (3,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,5,1) true (564919067529/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-564919067529/1000000000000))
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
    cost_seed p.domain hs (3,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (18304565629/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-18304565629/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (150817046687/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-150817046687/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,9) true (22811032573/100000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 9 false
              [(-1,[13]), (1,[0]), (1,[3, 12]), (-1,[0, 12])] ((-22811032573/100000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,5) true (904414173/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 5 false
              [(-1,[]), (1,[0]), (1,[3, 4]), (-1,[0, 4])] ((-904414173/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,9) true (294502983693/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 9 false
              [(-1,[2, 13]), (1,[0, 2]), (-1,[0, 12])] ((-294502983693/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,5) true (574555690981/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 5 false
              [(-1,[2]), (1,[0, 2]), (-1,[0, 4])] ((-574555690981/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (0,3,4) true (214729549773/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-214729549773/500000000000))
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
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (3,4,5) 7
def clause : Clause := [[(1,[345]), (-1,[347]), (-1,[457]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨3,0,2,4,8⟩
def clause : Clause := [[(-1,[23, 348]), (-1,[34, 238]), (1,[38, 234])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.plucker ⟨3,2,4,1,8⟩
def clause : Clause := [[(1,[234, 138]), (-1,[123, 348]), (-1,[238, 134])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨4,2,5,1,7⟩
def clause : Clause := [[(-1,[245, 147]), (-1,[124, 457]), (1,[247, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C5

namespace C6
def rel : Relation := Relation.plucker ⟨5,0,3,4,7⟩
def clause : Clause := [[(-1,[35, 457]), (-1,[45, 357]), (1,[57, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C6

namespace C7
def rel : Relation := Relation.plucker ⟨5,3,4,1,7⟩
def clause : Clause := [[(1,[345, 157]), (-1,[135, 457]), (-1,[357, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.six 0 8 2 3 1 6
def clause : Clause := [[(-1,[123, 68]), (-1,[136, 28]), (-1,[126, 38]), (1,[236, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.six 3 6 0 4 1 9
def clause : Clause := [[(1,[14, 369]), (-1,[149, 36]), (-1,[19, 346]), (-1,[49, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.affine (3,4,5,7)
def clause : Clause := [[(1,[345]), (-1,[357]), (-1,[347]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.affine (3,4,1,7)
def clause : Clause := [[(-1,[134]), (1,[137]), (1,[347]), (-1,[147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.supportQuad (5,4,8,3) [7] false 0
def clause : Clause := [(rel.index facts true).getD []]
end C20

namespace C21
def rel : Relation := Relation.supportPent (4,8,3,2,0) false
def clause : Clause := [(rel.index facts true).getD []]
end C21

namespace C22
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C22

namespace C23
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C23

namespace C24
def terms : SignedPoly := [(1,[]),(-1,[(1,3,5)]),(-1,[(3,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C24

namespace C25
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.plucker ⟨2,3,4,1,8⟩
def clause : Clause := [[(1,[234, 128]), (-1,[123, 248]), (-1,[238, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.plucker ⟨3,2,4,5,1⟩
def clause : Clause := [[(-1,[234, 135]), (1,[235, 134]), (-1,[123, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.plucker ⟨3,2,4,5,8⟩
def clause : Clause := [[(1,[234, 358]), (-1,[235, 348]), (-1,[238, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.plucker ⟨4,2,3,5,1⟩
def clause : Clause := [[(-1,[234, 145]), (1,[245, 134]), (-1,[124, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.plucker ⟨5,2,3,4,9⟩
def clause : Clause := [[(-1,[235, 459]), (1,[245, 359]), (-1,[259, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.plucker ⟨1,0,3,4,5⟩
def clause : Clause := [[(-1,[13, 145]), (1,[14, 135]), (-1,[15, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.plucker ⟨1,0,4,5,9⟩
def clause : Clause := [[(-1,[14, 159]), (1,[15, 149]), (-1,[19, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.plucker ⟨1,3,4,5,9⟩
def clause : Clause := [[(-1,[134, 159]), (1,[135, 149]), (-1,[139, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.plucker ⟨8,0,2,3,4⟩
def clause : Clause := [[(-1,[28, 348]), (1,[38, 248]), (-1,[48, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 0 1 3 4 5 7
def clause : Clause := [[(1,[345, 17]), (-1,[457, 13]), (-1,[357, 14]), (-1,[347, 15])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 0 8 3 4 5 1
def clause : Clause := [[(-1,[345, 18]), (-1,[145, 38]), (-1,[135, 48]), (1,[134, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 0 9 3 4 5 1
def clause : Clause := [[(-1,[345, 19]), (-1,[145, 39]), (1,[135, 49]), (-1,[134, 59])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 2 6 3 4 5 1
def clause : Clause := [[(-1,[345, 126]), (-1,[145, 236]), (1,[135, 246]), (-1,[134, 256])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 3 7 0 4 5 1
def clause : Clause := [[(1,[45, 137]), (-1,[145, 37]), (-1,[15, 347]), (-1,[14, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 5 7 0 3 4 1
def clause : Clause := [[(-1,[34, 157]), (1,[134, 57]), (-1,[14, 357]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 5 7 2 3 4 1
def clause : Clause := [[(-1,[234, 157]), (1,[134, 257]), (-1,[124, 357]), (-1,[123, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 1 6 0 3 5 8
def clause : Clause := [[(1,[35, 168]), (-1,[358, 16]), (-1,[58, 136]), (-1,[38, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.six 6 8 3 4 5 1
def clause : Clause := [[(-1,[345, 168]), (-1,[145, 368]), (-1,[135, 468]), (1,[134, 568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.six 6 9 3 4 5 1
def clause : Clause := [[(-1,[345, 169]), (-1,[145, 369]), (1,[135, 469]), (-1,[134, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,2,5,6)
def clause : Clause := [[(1,[25]), (-1,[56]), (-1,[26]), (-1,[256])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (0,5,6,8)
def clause : Clause := [[(-1,[56]), (-1,[68]), (1,[58]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (3,1,7,8)
def clause : Clause := [[(1,[137]), (1,[378]), (-1,[138]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.supportPent (6,0,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C60

namespace C61
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.plucker ⟨3,0,4,5,1⟩
def clause : Clause := [[(-1,[34, 135]), (1,[35, 134]), (-1,[13, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.plucker ⟨4,0,3,5,1⟩
def clause : Clause := [[(-1,[34, 145]), (1,[45, 134]), (-1,[14, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨4,0,5,1,8⟩
def clause : Clause := [[(1,[45, 148]), (-1,[14, 458]), (-1,[48, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨4,2,3,1,8⟩
def clause : Clause := [[(-1,[234, 148]), (-1,[124, 348]), (1,[248, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨5,0,3,4,1⟩
def clause : Clause := [[(-1,[35, 145]), (1,[45, 135]), (-1,[15, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨5,0,3,1,9⟩
def clause : Clause := [[(-1,[35, 159]), (-1,[15, 359]), (1,[59, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.plucker ⟨5,0,4,1,6⟩
def clause : Clause := [[(1,[45, 156]), (-1,[15, 456]), (-1,[56, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.plucker ⟨5,0,4,1,8⟩
def clause : Clause := [[(1,[45, 158]), (-1,[15, 458]), (-1,[58, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.plucker ⟨1,3,4,5,6⟩
def clause : Clause := [[(-1,[134, 156]), (1,[135, 146]), (-1,[136, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.six 0 6 3 5 1 9
def clause : Clause := [[(1,[135, 69]), (-1,[159, 36]), (-1,[139, 56]), (-1,[359, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(-1,[136, 78]), (1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.six 0 8 3 4 1 6
def clause : Clause := [[(-1,[134, 68]), (-1,[146, 38]), (-1,[136, 48]), (1,[346, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.six 0 8 3 5 1 6
def clause : Clause := [[(-1,[135, 68]), (-1,[156, 38]), (-1,[136, 58]), (1,[356, 18])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.six 2 6 0 4 1 9
def clause : Clause := [[(-1,[14, 269]), (-1,[149, 26]), (-1,[19, 246]), (1,[49, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.six 2 9 3 4 5 1
def clause : Clause := [[(-1,[345, 129]), (-1,[145, 239]), (1,[135, 249]), (-1,[134, 259])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.six 3 1 0 6 7 8
def clause : Clause := [[(-1,[67, 138]), (1,[678, 13]), (-1,[78, 136]), (-1,[68, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.six 3 7 2 4 5 6
def clause : Clause := [[(1,[245, 367]), (-1,[456, 237]), (-1,[256, 347]), (-1,[246, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.six 5 7 2 3 4 9
def clause : Clause := [[(-1,[234, 579]), (1,[349, 257]), (-1,[249, 357]), (-1,[239, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.six 1 6 2 3 4 8
def clause : Clause := [[(1,[234, 168]), (-1,[348, 126]), (-1,[248, 136]), (-1,[238, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 1 7 0 3 4 5
def clause : Clause := [[(-1,[34, 157]), (-1,[345, 17]), (1,[45, 137]), (-1,[35, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.six 1 7 2 3 4 5
def clause : Clause := [[(-1,[234, 157]), (-1,[345, 127]), (1,[245, 137]), (-1,[235, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(-1,[35]), (1,[57]), (1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(-1,[456]), (-1,[468]), (1,[458]), (1,[568])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,4,5,1,6⟩
def clause : Clause := [[(-1,[345, 136]), (1,[134, 356]), (-1,[346, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,5,1,6,8⟩
def clause : Clause := [[(-1,[135, 368]), (1,[356, 138]), (-1,[358, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,0,3,5,7⟩
def clause : Clause := [[(-1,[34, 457]), (1,[45, 347]), (-1,[47, 345])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [[(1,[45, 146]), (-1,[14, 456]), (-1,[46, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨1,0,2,4,9⟩
def clause : Clause := [[(-1,[12, 149]), (1,[14, 129]), (-1,[19, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,0,7,8,9⟩
def clause : Clause := [[(1,[17, 189]), (-1,[18, 179]), (-1,[19, 178])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(-1,[237, 579]), (1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.six 0 4 2 5 6 9
def clause : Clause := [[(-1,[256, 49]), (1,[569, 24]), (-1,[269, 45]), (-1,[259, 46])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [[(1,[137, 69]), (-1,[179, 36]), (-1,[379, 16]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.six 2 6 3 5 1 8
def clause : Clause := [[(1,[135, 268]), (-1,[158, 236]), (-1,[138, 256]), (-1,[358, 126])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.six 1 7 0 4 5 6
def clause : Clause := [[(1,[45, 167]), (-1,[456, 17]), (-1,[56, 147]), (-1,[46, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.six 6 8 3 4 1 9
def clause : Clause := [[(1,[134, 689]), (-1,[149, 368]), (-1,[139, 468]), (-1,[349, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.affine (0,2,5,7)
def clause : Clause := [[(-1,[25]), (1,[57]), (1,[27]), (-1,[257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.affine (2,4,1,6)
def clause : Clause := [[(1,[124]), (-1,[126]), (-1,[246]), (-1,[146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.fan (0,3,5) 6
def clause : Clause := [[(1,[35]), (-1,[36]), (-1,[356]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.plucker ⟨6,0,2,3,7⟩
def clause : Clause := [[(1,[26, 367]), (-1,[36, 267]), (-1,[67, 236])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 3 7 2 4 5 1
def clause : Clause := [[(1,[245, 137]), (-1,[145, 237]), (-1,[125, 347]), (-1,[124, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 1 7 2 5 6 9
def clause : Clause := [[(-1,[256, 179]), (1,[569, 127]), (-1,[269, 157]), (-1,[259, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(-1,[235]), (1,[257]), (1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C124

namespace C125
def rel : Relation := Relation.fan (2,4,1) 6
def clause : Clause := [[(1,[124]), (-1,[246]), (-1,[146]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.plucker ⟨2,3,4,6,9⟩
def clause : Clause := [[(-1,[234, 269]), (1,[236, 249]), (-1,[239, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.plucker ⟨3,2,5,1,8⟩
def clause : Clause := [[(1,[235, 138]), (-1,[123, 358]), (-1,[238, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.plucker ⟨5,2,3,4,6⟩
def clause : Clause := [[(-1,[235, 456]), (1,[245, 356]), (-1,[256, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.plucker ⟨5,2,4,6,8⟩
def clause : Clause := [[(1,[245, 568]), (-1,[256, 458]), (-1,[258, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.plucker ⟨1,3,5,6,8⟩
def clause : Clause := [[(1,[135, 168]), (-1,[136, 158]), (-1,[138, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C132

namespace C133
def rel : Relation := Relation.plucker ⟨6,0,2,4,8⟩
def clause : Clause := [[(1,[26, 468]), (-1,[46, 268]), (-1,[68, 246])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.plucker ⟨6,0,5,1,8⟩
def clause : Clause := [[(-1,[56, 168]), (1,[16, 568]), (-1,[68, 156])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(-1,[46, 358]), (1,[468, 35]), (-1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.six 3 1 2 4 6 9
def clause : Clause := [[(-1,[246, 139]), (1,[469, 123]), (-1,[269, 134]), (-1,[249, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.six 3 6 0 4 5 1
def clause : Clause := [[(-1,[45, 136]), (-1,[145, 36]), (-1,[15, 346]), (1,[14, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.six 4 1 2 5 6 9
def clause : Clause := [[(-1,[256, 149]), (1,[569, 124]), (-1,[269, 145]), (-1,[259, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.six 5 6 0 4 1 9
def clause : Clause := [[(-1,[14, 569]), (-1,[149, 56]), (-1,[19, 456]), (1,[49, 156])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.six 5 6 2 3 4 1
def clause : Clause := [[(-1,[234, 156]), (-1,[134, 256]), (1,[124, 356]), (-1,[123, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.affine (0,3,1,7)
def clause : Clause := [[(-1,[13]), (1,[17]), (1,[37]), (-1,[137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.affine (4,5,6,8)
def clause : Clause := [[(1,[456]), (1,[468]), (-1,[458]), (-1,[568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.supportPent (0,1,9,5,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C143

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel false (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel false (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel false (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel true (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel true (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel false (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel false (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    support_quad_clause p.domain hs (5,4,8,3) [7] false 0 (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,8,3,2,0) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    signed_clause hs C23.terms (by
      have h := p.upper_area.1
      norm_num [C23.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    signed_clause hs C24.terms (by
      have h := p.upper_area.2
      norm_num [C24.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel false (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel true (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel true (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel false (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel true (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel false (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel false (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel false (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel true (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel false (by decide) (by decide +kernel)),
    (by rw [← C53.index_eq]; exact equation_clause hs C53.rel true (by decide) (by decide +kernel)),
    (by rw [← C54.index_eq]; exact equation_clause hs C54.rel false (by decide) (by decide +kernel)),
    (by rw [← C55.index_eq]; exact equation_clause hs C55.rel true (by decide) (by decide +kernel)),
    (by rw [← C56.index_eq]; exact equation_clause hs C56.rel true (by decide) (by decide +kernel)),
    (by rw [← C57.index_eq]; exact equation_clause hs C57.rel true (by decide) (by decide +kernel)),
    (by rw [← C58.index_eq]; exact equation_clause hs C58.rel false (by decide) (by decide +kernel)),
    (by rw [← C59.index_eq]; exact equation_clause hs C59.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,0,1,9,5) false (by decide +kernel) (by decide +kernel),
    (by rw [← C61.index_eq]; exact equation_clause hs C61.rel true (by decide) (by decide +kernel)),
    (by rw [← C62.index_eq]; exact equation_clause hs C62.rel true (by decide) (by decide +kernel)),
    (by rw [← C63.index_eq]; exact equation_clause hs C63.rel true (by decide) (by decide +kernel)),
    (by rw [← C64.index_eq]; exact equation_clause hs C64.rel false (by decide) (by decide +kernel)),
    (by rw [← C65.index_eq]; exact equation_clause hs C65.rel false (by decide) (by decide +kernel)),
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel true (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel true (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel true (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel true (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel true (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel false (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel false (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel false (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel false (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel false (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel false (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel false (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel false (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel false (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel false (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel false (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel false (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel false (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel false (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel true (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel true (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel true (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel true (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel true (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel true (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel false (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel false (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel true (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel false (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel true (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel true (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    (by rw [← C132.index_eq]; exact equation_clause hs C132.rel true (by decide) (by decide +kernel)),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel false (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel false (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel false (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel true (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel true (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,5,7) false (by decide +kernel) (by decide +kernel),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [8, 43, 41], ⟨347, false, (245999/1000000)⟩⟩, ⟨.polynomial 1, [5, 42, 39], ⟨157, false, (291009/1000000)⟩⟩, ⟨.polynomial 2, [75, 47, 71, 58, 21], ⟨38, true, (48121/500000)⟩⟩, ⟨.polynomial 3, [60, 48, 59, 50, 22], ⟨138, true, (29547/200000)⟩⟩, ⟨.polynomial 4, [59, 42, 58, 45, 8], ⟨247, true, (172011/1000000)⟩⟩, ⟨.polynomial 5, [53, 43, 52, 46, 9], ⟨347, true, (3909/25000)⟩⟩, ⟨.polynomial 5, [54, 44, 53, 47, 5], ⟨145, true, (303193/1000000)⟩⟩, ⟨.polynomial 6, [75, 48, 71, 50, 15], ⟨57, true, (185993/1000000)⟩⟩]
def state0 : List Endpoint := [⟨57, true, (185993/1000000)⟩, ⟨145, true, (303193/1000000)⟩, ⟨347, true, (3909/25000)⟩, ⟨247, true, (172011/1000000)⟩, ⟨138, true, (29547/200000)⟩, ⟨38, true, (48121/500000)⟩, ⟨157, false, (291009/1000000)⟩, ⟨347, false, (245999/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 7, [52, 49, 51, 1, 16], ⟨157, true, (93443/500000)⟩⟩, ⟨.polynomial 8, [76, 45, 68, 53, 14], ⟨15, true, (12697/100000)⟩⟩, ⟨.polynomial 8, [77, 46, 69, 54, 33], ⟨139, true, (35253/200000)⟩⟩, ⟨.polynomial 9, [65, 47, 61, 4, 23], ⟨149, true, (1989/15625)⟩⟩, ⟨.polynomial 10, [69, 70, 54, 82, 63, 9, 33], ⟨236, true, (9789/100000)⟩⟩, ⟨.polynomial 11, [76, 9, 71, 60, 75, 55, 42], ⟨468, true, (39673/200000)⟩⟩, ⟨.polynomial 12, [67, 3, 63, 58, 66, 56, 32], ⟨569, true, (162937/1000000)⟩⟩, ⟨.polynomial 13, [3, 81, 74, 61, 76, 57, 41], ⟨369, true, (101823/1000000)⟩⟩]
def state1 : List Endpoint := [⟨369, true, (101823/1000000)⟩, ⟨569, true, (162937/1000000)⟩, ⟨468, true, (39673/200000)⟩, ⟨236, true, (9789/100000)⟩, ⟨149, true, (1989/15625)⟩, ⟨139, true, (35253/200000)⟩, ⟨15, true, (12697/100000)⟩, ⟨157, true, (93443/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 14, [79, 74, 2], ⟨48, true, (76873/200000)⟩⟩, ⟨.polynomial 15, [4, 68, 59], ⟨123, true, (28389/100000)⟩⟩, ⟨.polynomial 16, [71, 67, 3], ⟨259, true, (348937/1000000)⟩⟩, ⟨.polynomial 17, [13, 62, 60], ⟨345, true, (8559/25000)⟩⟩, ⟨.polynomial 18, [67, 19, 58], ⟨137, true, (46249/125000)⟩⟩, ⟨.polynomial 19, [62, 59, 12], ⟨145, true, (186443/500000)⟩⟩, ⟨.polynomial 20, [2, 24], ⟨358, true, (136861/1000000)⟩⟩, ⟨.polynomial 21, [6, 56], ⟨248, true, (156141/1000000)⟩⟩]
def state2 : List Endpoint := [⟨248, true, (156141/1000000)⟩, ⟨358, true, (136861/1000000)⟩, ⟨145, true, (186443/500000)⟩, ⟨137, true, (46249/125000)⟩, ⟨345, true, (8559/25000)⟩, ⟨259, true, (348937/1000000)⟩, ⟨123, true, (28389/100000)⟩, ⟨48, true, (76873/200000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 22, [5, 56], ⟨59, true, (131379/1000000)⟩⟩, ⟨.polynomial 23, [3], ⟨134, false, (313557/500000)⟩⟩, ⟨.polynomial 24, [6], ⟨135, false, (16441/25000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [58, 73, 90, 93, 17, 71, 5], ⟨156, true, (27059/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [59, 74, 91, 94, 87, 17, 16], ⟨169, true, (54193/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 5,7, true⟩, [58, 71, 89, 95, 21, 72, 20], ⟨567, true, (2063/15625)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [51, 64, 88, 90, 103, 12, 86], ⟨236, true, (126799/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [49, 73, 82, 0, 26, 25, 69], ⟨467, true, (57869/500000)⟩⟩]
def state3 : List Endpoint := [⟨467, true, (57869/500000)⟩, ⟨236, true, (126799/1000000)⟩, ⟨567, true, (2063/15625)⟩, ⟨169, true, (54193/500000)⟩, ⟨156, true, (27059/125000)⟩, ⟨135, false, (16441/25000)⟩, ⟨134, false, (313557/500000)⟩, ⟨59, true, (131379/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [49, 16, 81, 1, 104, 99, 91], ⟨16, true, (59309/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [45, 5, 84, 86, 89, 10, 29], ⟨368, true, (104613/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,4, true⟩, [42, 75, 77, 28, 103, 61], ⟨47, false, (5871/25000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 3,8, true⟩, [43, 76, 78, 29, 42, 41], ⟨378, false, (147423/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [44, 77, 79, 30, 80, 14], ⟨157, true, (201889/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,1, false⟩, [41, 0, 75, 78, 52, 49], ⟨127, false, (83497/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [42, 1, 76, 79, 18, 85], ⟨347, true, (168713/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 3,1, false⟩, [42, 9, 7, 80, 13, 12, 81], ⟨137, false, (61263/125000)⟩⟩]
def state4 : List Endpoint := [⟨137, false, (61263/125000)⟩, ⟨347, true, (168713/1000000)⟩, ⟨127, false, (83497/125000)⟩, ⟨157, true, (201889/1000000)⟩, ⟨378, false, (147423/500000)⟩, ⟨47, false, (5871/25000)⟩, ⟨368, true, (104613/1000000)⟩, ⟨16, true, (59309/500000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def kept5 : List Endpoint := [⟨137, false, (61263/125000)⟩, ⟨347, true, (168713/1000000)⟩, ⟨127, false, (83497/125000)⟩, ⟨157, true, (201889/1000000)⟩, ⟨378, false, (147423/500000)⟩, ⟨47, false, (5871/25000)⟩, ⟨368, true, (104613/1000000)⟩, ⟨16, true, (59309/500000)⟩, ⟨236, true, (126799/1000000)⟩, ⟨169, true, (54193/500000)⟩, ⟨156, true, (27059/125000)⟩, ⟨135, false, (16441/25000)⟩, ⟨134, false, (313557/500000)⟩, ⟨59, true, (131379/1000000)⟩, ⟨248, true, (156141/1000000)⟩, ⟨137, true, (46249/125000)⟩, ⟨259, true, (348937/1000000)⟩, ⟨48, true, (76873/200000)⟩, ⟨157, false, (291009/1000000)⟩, ⟨347, false, (245999/1000000)⟩, ⟨569, false, (111888223641/250000000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨358, false, (422664652333/1000000000000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨128, false, (19567377977/25000000000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨248, false, (25271166249/50000000000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨14, false, (32827/62500)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨39, false, (734533762457/1000000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨25, false, (159456947917/250000000000)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨168, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (109828093643/500000000000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨39, true, (294502983693/1000000000000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (574555690981/1000000000000)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked5 : references state4 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 19, 21, 23, 38, 39, 40, 41, 42, 44, 46, 48, 49, 50, 51, 53, 54, 56, 57, 58, 59, 60, 61, 62, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 98, 99, 103, 105, 106, 108, 109, 110, 111, 112, 113] = some kept5 := by decide +kernel

def steps5 : List Step := [⟨.polynomial 25, [71, 7, 55], ⟨13, true, (152309/500000)⟩⟩, ⟨.polynomial 26, [8, 68, 48], ⟨18, true, (152309/500000)⟩⟩, ⟨.polynomial 27, [10, 65, 57], ⟨123, true, (312799/1000000)⟩⟩, ⟨.polynomial 0, [4, 59, 57], ⟨345, true, (354713/1000000)⟩⟩, ⟨.polynomial 1, [58, 55, 7], ⟨145, true, (387889/1000000)⟩⟩, ⟨.polynomial 28, [77, 73, 4, 18, 47], ⟨15, true, (127229/1000000)⟩⟩, ⟨.polynomial 29, [3, 20, 72, 71, 33], ⟨234, true, (134081/1000000)⟩⟩, ⟨.polynomial 30, [0, 64, 4, 3, 19], ⟨235, true, (297711/1000000)⟩⟩]
def state5 : List Endpoint := [⟨235, true, (297711/1000000)⟩, ⟨234, true, (134081/1000000)⟩, ⟨15, true, (127229/1000000)⟩, ⟨145, true, (387889/1000000)⟩, ⟨345, true, (354713/1000000)⟩, ⟨123, true, (312799/1000000)⟩, ⟨18, true, (152309/500000)⟩, ⟨13, true, (152309/500000)⟩] ++ kept5
theorem checked5 : replayWithCorners facts clauses kept5 steps5 = some state5 := by
  decide +kernel

def steps6 : List Step := [⟨.polynomial 31, [0, 66, 74, 4, 32], ⟨234, true, (71777/500000)⟩⟩, ⟨.polynomial 3, [6, 67, 75, 69, 43], ⟨138, true, (153961/1000000)⟩⟩, ⟨.polynomial 32, [6, 0, 68, 67, 22], ⟨358, true, (170861/1000000)⟩⟩, ⟨.polynomial 33, [42, 23, 76, 7, 6], ⟨234, false, (237811/500000)⟩⟩, ⟨.polynomial 5, [8, 63, 72, 66, 35], ⟨347, true, (171121/1000000)⟩⟩, ⟨.polynomial 34, [5, 65, 29, 9, 44], ⟨359, true, (59591/250000)⟩⟩, ⟨.polynomial 7, [71, 68, 70, 9, 39], ⟨157, true, (205119/1000000)⟩⟩, ⟨.polynomial 35, [14, 10, 9, 75, 26], ⟨14, true, (280849/1000000)⟩⟩]
def state6 : List Endpoint := [⟨14, true, (280849/1000000)⟩, ⟨157, true, (205119/1000000)⟩, ⟨359, true, (59591/250000)⟩, ⟨347, true, (171121/1000000)⟩, ⟨234, false, (237811/500000)⟩, ⟨358, true, (170861/1000000)⟩, ⟨138, true, (153961/1000000)⟩, ⟨234, true, (71777/500000)⟩] ++ state5
theorem checked6 : replayWithCorners facts clauses state5 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 35, [56, 27, 15, 11, 76], ⟨15, false, (434531/1000000)⟩⟩, ⟨.polynomial 8, [16, 66, 85, 74, 0], ⟨139, true, (186101/1000000)⟩⟩, ⟨.polynomial 36, [2, 67, 86, 13, 39], ⟨15, true, (37619/250000)⟩⟩, ⟨.polynomial 37, [79, 68, 1, 14, 30], ⟨149, true, (45931/250000)⟩⟩, ⟨.polynomial 38, [94, 78, 37, 86, 50], ⟨38, true, (51703/500000)⟩⟩, ⟨.polynomial 39, [75, 20, 77, 5, 8, 2, 46], ⟨17, true, (46411/250000)⟩⟩, ⟨.polynomial 40, [18, 29, 17, 93, 79, 91, 34], ⟨56, true, (208393/1000000)⟩⟩, ⟨.polynomial 41, [19, 21, 18, 2, 80, 40, 35], ⟨58, true, (116501/200000)⟩⟩]
def state7 : List Endpoint := [⟨58, true, (116501/200000)⟩, ⟨56, true, (208393/1000000)⟩, ⟨17, true, (46411/250000)⟩, ⟨38, true, (51703/500000)⟩, ⟨149, true, (45931/250000)⟩, ⟨15, true, (37619/250000)⟩, ⟨139, true, (186101/1000000)⟩, ⟨15, false, (434531/1000000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 42, [20, 92, 19, 94, 84, 37, 35], ⟨49, true, (65669/200000)⟩⟩, ⟨.polynomial 43, [21, 88, 20, 33, 85, 89, 36], ⟨246, true, (49727/250000)⟩⟩, ⟨.polynomial 11, [95, 16, 93, 86, 43, 81, 69], ⟨468, true, (27709/125000)⟩⟩, ⟨.polynomial 12, [91, 9, 88, 84, 43, 82, 60], ⟨569, true, (87839/500000)⟩⟩, ⟨.polynomial 13, [8, 99, 96, 87, 3, 83, 68], ⟨369, true, (64781/500000)⟩⟩, ⟨.polynomial 44, [70, 29, 10, 16, 13, 85, 24], ⟨37, false, (592499/1000000)⟩⟩, ⟨.polynomial 45, [102, 81, 11, 17, 29, 84, 41], ⟨47, true, (81741/500000)⟩⟩, ⟨.polynomial 46, [12, 81, 29, 85, 7, 82, 36], ⟨158, true, (51363/125000)⟩⟩]
def state8 : List Endpoint := [⟨158, true, (51363/125000)⟩, ⟨47, true, (81741/500000)⟩, ⟨37, false, (592499/1000000)⟩, ⟨369, true, (64781/500000)⟩, ⟨569, true, (87839/500000)⟩, ⟨468, true, (27709/125000)⟩, ⟨246, true, (49727/250000)⟩, ⟨49, true, (65669/200000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 47, [105, 17, 16, 88, 31, 86, 44], ⟨57, true, (227293/1000000)⟩⟩, ⟨.polynomial 48, [24, 18, 98, 89, 30, 87, 45], ⟨257, true, (36561/200000)⟩⟩, ⟨.polynomial 49, [23, 41, 10, 89, 13, 44, 78], ⟨168, true, (57107/500000)⟩⟩, ⟨.polynomial 50, [88, 13, 11, 86, 52, 20, 76], ⟨178, true, (261463/1000000)⟩⟩, ⟨.polynomial 51, [32, 1, 31, 42, 93, 9, 48], ⟨568, true, (82249/250000)⟩⟩, ⟨.polynomial 52, [33, 46, 32, 8, 97, 9, 48], ⟨469, true, (274587/1000000)⟩⟩, ⟨.polynomial 53, [113, 15, 102], ⟨25, true, (394393/1000000)⟩⟩, ⟨.polynomial 54, [9, 8, 58], ⟨34, false, (84377/125000)⟩⟩]
def state9 : List Endpoint := [⟨34, false, (84377/125000)⟩, ⟨25, true, (394393/1000000)⟩, ⟨469, true, (274587/1000000)⟩, ⟨568, true, (82249/250000)⟩, ⟨178, true, (261463/1000000)⟩, ⟨168, true, (57107/500000)⟩, ⟨257, true, (36561/200000)⟩, ⟨57, true, (227293/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨34, false, (84377/125000)⟩, ⟨25, true, (394393/1000000)⟩, ⟨469, true, (274587/1000000)⟩, ⟨568, true, (82249/250000)⟩, ⟨178, true, (261463/1000000)⟩, ⟨168, true, (57107/500000)⟩, ⟨257, true, (36561/200000)⟩, ⟨57, true, (227293/1000000)⟩, ⟨158, true, (51363/125000)⟩, ⟨47, true, (81741/500000)⟩, ⟨37, false, (592499/1000000)⟩, ⟨369, true, (64781/500000)⟩, ⟨569, true, (87839/500000)⟩, ⟨468, true, (27709/125000)⟩, ⟨246, true, (49727/250000)⟩, ⟨56, true, (208393/1000000)⟩, ⟨38, true, (51703/500000)⟩, ⟨149, true, (45931/250000)⟩, ⟨15, true, (37619/250000)⟩, ⟨139, true, (186101/1000000)⟩, ⟨14, true, (280849/1000000)⟩, ⟨157, true, (205119/1000000)⟩, ⟨359, true, (59591/250000)⟩, ⟨347, true, (171121/1000000)⟩, ⟨234, false, (237811/500000)⟩, ⟨358, true, (170861/1000000)⟩, ⟨138, true, (153961/1000000)⟩, ⟨234, true, (71777/500000)⟩, ⟨235, true, (297711/1000000)⟩, ⟨123, true, (312799/1000000)⟩, ⟨13, true, (152309/500000)⟩, ⟨137, false, (61263/125000)⟩, ⟨127, false, (83497/125000)⟩, ⟨378, false, (147423/500000)⟩, ⟨16, true, (59309/500000)⟩, ⟨137, true, (46249/125000)⟩, ⟨157, false, (291009/1000000)⟩, ⟨347, false, (245999/1000000)⟩, ⟨569, false, (111888223641/250000000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨25, false, (159456947917/250000000000)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (109828093643/500000000000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 37, 39, 40, 42, 44, 47, 55, 58, 59, 60, 61, 62, 63, 65, 66, 68, 69, 71, 72, 73, 75, 76, 77, 78, 79, 81, 83, 85, 86, 88, 89, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 105, 106, 107, 108, 109, 111, 113, 114, 115, 116, 117] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.polynomial 55, [9, 7, 63], ⟨45, true, (19351/40000)⟩⟩, ⟨.polynomial 55, [55, 10, 64], ⟨57, false, (159139/500000)⟩⟩, ⟨.polynomial 14, [79, 77, 15], ⟨48, true, (50959/125000)⟩⟩, ⟨.polynomial 56, [18, 78, 6], ⟨58, true, (630389/1000000)⟩⟩, ⟨.polynomial 57, [38, 79, 9], ⟨18, true, (40729/125000)⟩⟩, ⟨.polynomial 58, [11, 37, 41], ⟨125, false, (38809/50000)⟩⟩, ⟨.polynomial 16, [78, 76, 18], ⟨259, true, (180839/500000)⟩⟩, ⟨.polynomial 17, [30, 72, 70], ⟨345, true, (357121/1000000)⟩⟩]
def state10 : List Endpoint := [⟨345, true, (357121/1000000)⟩, ⟨259, true, (180839/500000)⟩, ⟨125, false, (38809/50000)⟩, ⟨18, true, (40729/125000)⟩, ⟨58, true, (630389/1000000)⟩, ⟨48, true, (50959/125000)⟩, ⟨57, false, (159139/500000)⟩, ⟨45, true, (19351/40000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.polynomial 59, [39, 41, 12], ⟨138, false, (523487/1000000)⟩⟩, ⟨.polynomial 19, [72, 69, 30], ⟨145, true, (391119/1000000)⟩⟩, ⟨.polynomial 60, [25, 48], ⟨69, true, (117223/1000000)⟩⟩, ⟨.polynomial 23, [1], ⟨134, false, (608881/1000000)⟩⟩, ⟨.polynomial 24, [4], ⟨135, false, (642879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [13, 81, 90, 91, 31, 79, 3], ⟨156, true, (24073/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [14, 82, 91, 92, 90, 33, 31], ⟨169, true, (59163/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [70, 79, 49, 93, 14, 7, 5], ⟨456, true, (15627/40000)⟩⟩]
def state11 : List Endpoint := [⟨456, true, (15627/40000)⟩, ⟨169, true, (59163/500000)⟩, ⟨156, true, (24073/100000)⟩, ⟨135, false, (642879/1000000)⟩, ⟨134, false, (608881/1000000)⟩, ⟨69, true, (117223/1000000)⟩, ⟨145, true, (391119/1000000)⟩, ⟨138, false, (523487/1000000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(0,4,5), 7, 2,5, false⟩, [70, 79, 23, 25, 17, 62], ⟨257, false, (288049/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [71, 80, 24, 26, 47, 5, 4], ⟨137, false, (476123/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [69, 21, 93, 33, 68, 26], ⟨168, false, (28921/100000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [69, 24, 94, 53, 102, 48, 93], ⟨236, true, (65959/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [67, 31, 90, 0, 102, 50, 96], ⟨16, true, (122147/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [66, 23, 91, 35, 94, 92], ⟨126, true, (103003/1000000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [16, 8, 0, 94, 96, 47, 48], ⟨368, true, (27659/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [65, 86, 88, 46, 53, 43, 41], ⟨17, true, (105863/500000)⟩⟩]
def state12 : List Endpoint := [⟨17, true, (105863/500000)⟩, ⟨368, true, (27659/250000)⟩, ⟨126, true, (103003/1000000)⟩, ⟨16, true, (122147/1000000)⟩, ⟨236, true, (65959/500000)⟩, ⟨168, false, (28921/100000)⟩, ⟨137, false, (476123/1000000)⟩, ⟨257, false, (288049/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [66, 87, 89, 47, 40, 77, 75], ⟨78, false, (1823/3125)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [67, 88, 90, 48, 91, 15], ⟨157, true, (102907/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [67, 0, 86, 89, 103, 41, 5], ⟨67, true, (6059/50000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [68, 1, 87, 90, 24, 23, 22], ⟨78, true, (420521/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [69, 2, 88, 91, 55, 56, 57], ⟨237, true, (103303/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,4, false⟩, [70, 3, 89, 92, 21, 98], ⟨347, true, (171591/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [71, 4, 90, 93, 97, 55, 56], ⟨378, true, (24013/200000)⟩⟩, ⟨.polynomial 25, [109, 10, 95], ⟨13, true, (308147/1000000)⟩⟩]
def state13 : List Endpoint := [⟨13, true, (308147/1000000)⟩, ⟨378, true, (24013/200000)⟩, ⟨347, true, (171591/1000000)⟩, ⟨237, true, (103303/500000)⟩, ⟨78, true, (420521/1000000)⟩, ⟨67, true, (6059/50000)⟩, ⟨157, true, (102907/500000)⟩, ⟨78, false, (1823/3125)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def kept14 : List Endpoint := [⟨13, true, (308147/1000000)⟩, ⟨378, true, (24013/200000)⟩, ⟨347, true, (171591/1000000)⟩, ⟨237, true, (103303/500000)⟩, ⟨78, true, (420521/1000000)⟩, ⟨67, true, (6059/50000)⟩, ⟨157, true, (102907/500000)⟩, ⟨78, false, (1823/3125)⟩, ⟨17, true, (105863/500000)⟩, ⟨368, true, (27659/250000)⟩, ⟨126, true, (103003/1000000)⟩, ⟨16, true, (122147/1000000)⟩, ⟨236, true, (65959/500000)⟩, ⟨168, false, (28921/100000)⟩, ⟨137, false, (476123/1000000)⟩, ⟨257, false, (288049/1000000)⟩, ⟨456, true, (15627/40000)⟩, ⟨169, true, (59163/500000)⟩, ⟨135, false, (642879/1000000)⟩, ⟨134, false, (608881/1000000)⟩, ⟨69, true, (117223/1000000)⟩, ⟨138, false, (523487/1000000)⟩, ⟨259, true, (180839/500000)⟩, ⟨58, true, (630389/1000000)⟩, ⟨48, true, (50959/125000)⟩, ⟨57, false, (159139/500000)⟩, ⟨168, true, (57107/500000)⟩, ⟨37, false, (592499/1000000)⟩, ⟨369, true, (64781/500000)⟩, ⟨246, true, (49727/250000)⟩, ⟨56, true, (208393/1000000)⟩, ⟨149, true, (45931/250000)⟩, ⟨15, true, (37619/250000)⟩, ⟨14, true, (280849/1000000)⟩, ⟨359, true, (59591/250000)⟩, ⟨234, false, (237811/500000)⟩, ⟨234, true, (71777/500000)⟩, ⟨137, true, (46249/125000)⟩, ⟨157, false, (291009/1000000)⟩, ⟨347, false, (245999/1000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨25, false, (159456947917/250000000000)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked14 : references state13 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 25, 28, 29, 30, 37, 42, 43, 46, 47, 49, 50, 52, 54, 56, 59, 67, 68, 69, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115] = some kept14 := by decide +kernel

def steps14 : List Step := [⟨.polynomial 61, [77, 20, 28], ⟨39, true, (67957/200000)⟩⟩, ⟨.polynomial 26, [12, 75, 27], ⟨18, true, (329361/1000000)⟩⟩, ⟨.polynomial 27, [14, 12, 66], ⟨123, true, (327921/1000000)⟩⟩, ⟨.polynomial 62, [15, 72, 31], ⟨239, true, (4431/12500)⟩⟩, ⟨.polynomial 0, [6, 69, 67], ⟨345, true, (357591/1000000)⟩⟩, ⟨.polynomial 1, [68, 65, 11], ⟨145, true, (195907/500000)⟩⟩, ⟨.polynomial 63, [84, 72, 6, 1, 25], ⟨35, true, (579423/1000000)⟩⟩, ⟨.polynomial 30, [43, 73, 4, 2, 26], ⟨235, true, (162887/500000)⟩⟩]
def state14 : List Endpoint := [⟨235, true, (162887/500000)⟩, ⟨35, true, (579423/1000000)⟩, ⟨145, true, (195907/500000)⟩, ⟨345, true, (357591/1000000)⟩, ⟨239, true, (4431/12500)⟩, ⟨123, true, (327921/1000000)⟩, ⟨18, true, (329361/1000000)⟩, ⟨39, true, (67957/200000)⟩] ++ kept14
theorem checked14 : replayWithCorners facts clauses kept14 steps14 = some state14 := by
  decide +kernel

def steps15 : List Step := [⟨.polynomial 3, [5, 75, 81, 76, 29], ⟨234, true, (2362/15625)⟩⟩, ⟨.polynomial 3, [6, 76, 82, 77, 44], ⟨138, true, (166381/1000000)⟩⟩, ⟨.polynomial 32, [5, 0, 77, 76, 29], ⟨358, true, (183999/1000000)⟩⟩, ⟨.polynomial 64, [65, 30, 89, 5, 6], ⟨14, false, (508101/1000000)⟩⟩, ⟨.polynomial 65, [45, 74, 36, 6, 66], ⟨148, true, (323353/1000000)⟩⟩, ⟨.polynomial 66, [4, 0, 85, 80, 32], ⟨248, true, (86211/500000)⟩⟩, ⟨.polynomial 5, [9, 74, 82, 77, 56], ⟨347, true, (85841/500000)⟩⟩, ⟨.polynomial 67, [69, 33, 47, 10, 9], ⟨35, false, (20143/25000)⟩⟩]
def state15 : List Endpoint := [⟨35, false, (20143/25000)⟩, ⟨347, true, (85841/500000)⟩, ⟨248, true, (86211/500000)⟩, ⟨148, true, (323353/1000000)⟩, ⟨14, false, (508101/1000000)⟩, ⟨358, true, (183999/1000000)⟩, ⟨138, true, (166381/1000000)⟩, ⟨234, true, (2362/15625)⟩] ++ state14
theorem checked15 : replayWithCorners facts clauses state14 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 68, [9, 75, 48, 50, 34], ⟨59, true, (139613/1000000)⟩⟩, ⟨.polynomial 69, [49, 33, 47, 11, 71], ⟨156, true, (122171/500000)⟩⟩, ⟨.polynomial 70, [50, 80, 41, 12, 72], ⟨158, true, (113521/250000)⟩⟩, ⟨.polynomial 34, [11, 80, 41, 14, 66], ⟨359, true, (125611/500000)⟩⟩, ⟨.polynomial 7, [86, 83, 85, 14, 63], ⟨157, true, (51491/250000)⟩⟩, ⟨.polynomial 35, [21, 15, 53, 89, 39], ⟨14, true, (15511/50000)⟩⟩, ⟨.polynomial 71, [22, 53, 97, 90, 10], ⟨139, true, (51787/250000)⟩⟩, ⟨.polynomial 36, [1, 82, 98, 17, 63], ⟨15, true, (9873/62500)⟩⟩]
def state16 : List Endpoint := [⟨15, true, (9873/62500)⟩, ⟨139, true, (51787/250000)⟩, ⟨14, true, (15511/50000)⟩, ⟨157, true, (51491/250000)⟩, ⟨359, true, (125611/500000)⟩, ⟨158, true, (113521/250000)⟩, ⟨156, true, (122171/500000)⟩, ⟨59, true, (139613/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 72, [92, 6, 88, 18, 42], ⟨146, true, (7983/31250)⟩⟩, ⟨.polynomial 37, [93, 84, 2, 19, 43], ⟨149, true, (100953/500000)⟩⟩, ⟨.polynomial 73, [105, 15, 49, 99, 71], ⟨38, true, (14741/125000)⟩⟩, ⟨.polynomial 40, [22, 38, 21, 104, 93, 103, 46], ⟨56, true, (108933/500000)⟩⟩, ⟨.polynomial 74, [87, 105, 5, 0, 8, 39, 46], ⟨69, true, (65693/500000)⟩⟩, ⟨.polynomial 75, [93, 33, 38, 37, 19, 34, 56], ⟨168, true, (139569/1000000)⟩⟩, ⟨.polynomial 41, [49, 82, 25, 28, 24, 3, 96], ⟨48, false, (607131/1000000)⟩⟩, ⟨.polynomial 41, [26, 29, 25, 4, 97, 55, 50], ⟨58, true, (129511/200000)⟩⟩]
def state17 : List Endpoint := [⟨58, true, (129511/200000)⟩, ⟨48, false, (607131/1000000)⟩, ⟨168, true, (139569/1000000)⟩, ⟨69, true, (65693/500000)⟩, ⟨56, true, (108933/500000)⟩, ⟨38, true, (14741/125000)⟩, ⟨149, true, (100953/500000)⟩, ⟨146, true, (7983/31250)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 76, [100, 106, 7, 5, 96, 56, 83], ⟨346, true, (222143/1000000)⟩⟩, ⟨.polynomial 77, [99, 107, 15, 6, 97, 1, 84], ⟨356, true, (269547/1000000)⟩⟩, ⟨.polynomial 42, [29, 109, 28, 33, 102, 17, 52], ⟨49, true, (186197/500000)⟩⟩, ⟨.polynomial 78, [13, 104, 9, 115, 110, 64, 88], ⟨126, true, (10401/100000)⟩⟩, ⟨.polynomial 43, [31, 0, 30, 48, 104, 107, 54], ⟨246, true, (21391/100000)⟩⟩, ⟨.polynomial 79, [32, 107, 31, 33, 105, 59, 55], ⟨249, true, (591727/1000000)⟩⟩, ⟨.polynomial 11, [114, 28, 112, 106, 62, 102, 93], ⟨468, true, (114567/500000)⟩⟩, ⟨.polynomial 80, [44, 29, 43, 103, 113, 76, 94], ⟨678, true, (26299/125000)⟩⟩]
def state18 : List Endpoint := [⟨678, true, (26299/125000)⟩, ⟨468, true, (114567/500000)⟩, ⟨249, true, (591727/1000000)⟩, ⟨246, true, (21391/100000)⟩, ⟨126, true, (10401/100000)⟩, ⟨49, true, (186197/500000)⟩, ⟨356, true, (269547/1000000)⟩, ⟨346, true, (222143/1000000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.polynomial 12, [111, 17, 109, 106, 62, 104, 89], ⟨569, true, (7243/40000)⟩⟩, ⟨.polynomial 13, [15, 118, 116, 8, 6, 105, 29], ⟨369, true, (9111/62500)⟩⟩, ⟨.polynomial 44, [96, 56, 18, 27, 20, 107, 36], ⟨37, false, (111117/200000)⟩⟩, ⟨.polynomial 81, [59, 46, 114, 28, 6, 108, 90], ⟨367, true, (36693/200000)⟩⟩, ⟨.polynomial 82, [110, 120, 20, 11, 44, 60, 28], ⟨146, true, (258171/1000000)⟩⟩, ⟨.polynomial 45, [38, 105, 21, 30, 45, 108, 63], ⟨47, true, (170583/1000000)⟩⟩, ⟨.polynomial 47, [124, 25, 24, 111, 46, 109, 65], ⟨57, true, (5993/25000)⟩⟩, ⟨.polynomial 48, [66, 62, 119, 112, 44, 110, 26], ⟨234, false, (431081/1000000)⟩⟩]
def state19 : List Endpoint := [⟨234, false, (431081/1000000)⟩, ⟨57, true, (5993/25000)⟩, ⟨47, true, (170583/1000000)⟩, ⟨146, true, (258171/1000000)⟩, ⟨367, true, (36693/200000)⟩, ⟨37, false, (111117/200000)⟩, ⟨369, true, (9111/62500)⟩, ⟨569, true, (7243/40000)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 48, [39, 27, 120, 113, 45, 111, 67], ⟨257, true, (48341/250000)⟩⟩, ⟨.polynomial 83, [40, 107, 11, 114, 45, 112, 64], ⟨349, true, (3543/10000)⟩⟩, ⟨.polynomial 84, [117, 14, 36, 114, 123, 5, 63], ⟨234, true, (171909/1000000)⟩⟩, ⟨.polynomial 85, [105, 65, 129, 30, 44, 111, 46], ⟨17, false, (367227/1000000)⟩⟩, ⟨.polynomial 50, [114, 60, 20, 112, 76, 31, 106], ⟨178, true, (2281/8000)⟩⟩, ⟨.polynomial 86, [100, 67, 2, 32, 45, 113, 48], ⟨127, false, (662293/1000000)⟩⟩, ⟨.polynomial 51, [49, 24, 48, 63, 120, 15, 73], ⟨568, true, (45719/125000)⟩⟩, ⟨.polynomial 52, [50, 72, 49, 13, 123, 14, 73], ⟨469, true, (301969/1000000)⟩⟩]
def state20 : List Endpoint := [⟨469, true, (301969/1000000)⟩, ⟨568, true, (45719/125000)⟩, ⟨127, false, (662293/1000000)⟩, ⟨178, true, (2281/8000)⟩, ⟨17, false, (367227/1000000)⟩, ⟨234, true, (171909/1000000)⟩, ⟨349, true, (3543/10000)⟩, ⟨257, true, (48341/250000)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def kept21 : List Endpoint := [⟨469, true, (301969/1000000)⟩, ⟨568, true, (45719/125000)⟩, ⟨127, false, (662293/1000000)⟩, ⟨178, true, (2281/8000)⟩, ⟨17, false, (367227/1000000)⟩, ⟨234, true, (171909/1000000)⟩, ⟨349, true, (3543/10000)⟩, ⟨257, true, (48341/250000)⟩, ⟨234, false, (431081/1000000)⟩, ⟨57, true, (5993/25000)⟩, ⟨47, true, (170583/1000000)⟩, ⟨367, true, (36693/200000)⟩, ⟨37, false, (111117/200000)⟩, ⟨369, true, (9111/62500)⟩, ⟨569, true, (7243/40000)⟩, ⟨678, true, (26299/125000)⟩, ⟨468, true, (114567/500000)⟩, ⟨246, true, (21391/100000)⟩, ⟨126, true, (10401/100000)⟩, ⟨49, true, (186197/500000)⟩, ⟨356, true, (269547/1000000)⟩, ⟨48, false, (607131/1000000)⟩, ⟨168, true, (139569/1000000)⟩, ⟨69, true, (65693/500000)⟩, ⟨56, true, (108933/500000)⟩, ⟨38, true, (14741/125000)⟩, ⟨149, true, (100953/500000)⟩, ⟨15, true, (9873/62500)⟩, ⟨139, true, (51787/250000)⟩, ⟨14, true, (15511/50000)⟩, ⟨157, true, (51491/250000)⟩, ⟨359, true, (125611/500000)⟩, ⟨158, true, (113521/250000)⟩, ⟨347, true, (85841/500000)⟩, ⟨358, true, (183999/1000000)⟩, ⟨138, true, (166381/1000000)⟩, ⟨235, true, (162887/500000)⟩, ⟨13, true, (308147/1000000)⟩, ⟨378, true, (24013/200000)⟩, ⟨67, true, (6059/50000)⟩, ⟨78, false, (1823/3125)⟩, ⟨16, true, (122147/1000000)⟩, ⟨236, true, (65959/500000)⟩, ⟨456, true, (15627/40000)⟩, ⟨57, false, (159139/500000)⟩, ⟨157, false, (291009/1000000)⟩, ⟨347, false, (245999/1000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨239, false, (168801/250000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨25, false, (159456947917/250000000000)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked21 : references state20 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 41, 45, 46, 48, 56, 57, 61, 63, 67, 68, 72, 81, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept21 := by decide +kernel

def steps21 : List Step := [⟨.polynomial 53, [85, 24, 76], ⟨25, true, (201933/500000)⟩⟩, ⟨.polynomial 54, [13, 11, 47], ⟨34, false, (631001/1000000)⟩⟩, ⟨.polynomial 87, [84, 26, 22], ⟨35, true, (580413/1000000)⟩⟩, ⟨.polynomial 88, [15, 47, 73], ⟨35, false, (780863/1000000)⟩⟩, ⟨.polynomial 55, [14, 13, 72], ⟨45, true, (503303/1000000)⟩⟩, ⟨.polynomial 55, [65, 15, 73], ⟨57, false, (311177/1000000)⟩⟩, ⟨.polynomial 14, [87, 85, 22], ⟨48, true, (207567/500000)⟩⟩, ⟨.polynomial 56, [31, 86, 8], ⟨58, true, (338309/500000)⟩⟩]
def state21 : List Endpoint := [⟨58, true, (338309/500000)⟩, ⟨48, true, (207567/500000)⟩, ⟨57, false, (311177/1000000)⟩, ⟨45, true, (503303/1000000)⟩, ⟨35, false, (780863/1000000)⟩, ⟨35, true, (580413/1000000)⟩, ⟨34, false, (631001/1000000)⟩, ⟨25, true, (201933/500000)⟩] ++ kept21
theorem checked21 : replayWithCorners facts clauses kept21 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 56, [32, 66, 87], ⟨568, false, (521747/1000000)⟩⟩, ⟨.polynomial 57, [50, 88, 31], ⟨18, true, (88679/250000)⟩⟩, ⟨.polynomial 89, [49, 89, 25], ⟨78, true, (106143/250000)⟩⟩, ⟨.polynomial 15, [53, 29, 80], ⟨123, true, (10279/31250)⟩⟩, ⟨.polynomial 90, [54, 86, 25], ⟨239, true, (185347/500000)⟩⟩, ⟨.polynomial 91, [30, 87, 13], ⟨249, true, (608879/1000000)⟩⟩, ⟨.polynomial 58, [21, 16, 59], ⟨125, false, (379969/500000)⟩⟩, ⟨.polynomial 16, [91, 89, 29], ⟨259, true, (14683/40000)⟩⟩]
def state22 : List Endpoint := [⟨259, true, (14683/40000)⟩, ⟨125, false, (379969/500000)⟩, ⟨249, true, (608879/1000000)⟩, ⟨239, true, (185347/500000)⟩, ⟨123, true, (10279/31250)⟩, ⟨78, true, (106143/250000)⟩, ⟨18, true, (88679/250000)⟩, ⟨568, false, (521747/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 17, [49, 86, 84], ⟨345, true, (178841/500000)⟩⟩, ⟨.polynomial 19, [85, 83, 47], ⟨145, true, (97991/250000)⟩⟩, ⟨.polynomial 92, [61, 34, 9], ⟨458, true, (49031/500000)⟩⟩, ⟨.polynomial 23, [1], ⟨134, false, (152009/250000)⟩⟩, ⟨.polynomial 24, [3], ⟨135, false, (321159/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [83, 97, 45, 106, 104, 26, 4], ⟨346, true, (59137/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [20, 0, 103, 104, 102, 50, 48], ⟨169, true, (62937/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [84, 92, 64, 105, 18, 6, 5], ⟨456, true, (395257/1000000)⟩⟩]
def state23 : List Endpoint := [⟨456, true, (395257/1000000)⟩, ⟨169, true, (62937/500000)⟩, ⟨346, true, (59137/250000)⟩, ⟨135, false, (321159/500000)⟩, ⟨134, false, (152009/250000)⟩, ⟨458, true, (49031/500000)⟩, ⟨145, true, (97991/250000)⟩, ⟨345, true, (178841/500000)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [85, 93, 65, 106, 13, 62, 27], ⟨678, true, (218141/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 5,1, false⟩, [37, 36, 64, 107, 52, 96, 55], ⟨156, true, (254763/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [86, 94, 35, 36, 89, 88], ⟨27, false, (521943/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,5, false⟩, [87, 95, 36, 37, 26, 81], ⟨257, false, (139333/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [88, 96, 37, 38, 111, 11], ⟨347, true, (35129/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [89, 97, 38, 39, 66, 9, 8], ⟨137, false, (474229/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [88, 31, 109, 54, 27, 55], ⟨36, true, (95687/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [89, 32, 110, 55, 88, 63], ⟨168, false, (278411/1000000)⟩⟩]
def state24 : List Endpoint := [⟨168, false, (278411/1000000)⟩, ⟨36, true, (95687/1000000)⟩, ⟨137, false, (474229/1000000)⟩, ⟨347, true, (35129/200000)⟩, ⟨257, false, (139333/500000)⟩, ⟨27, false, (521943/1000000)⟩, ⟨156, true, (254763/1000000)⟩, ⟨678, true, (218141/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [89, 54, 111, 73, 119, 20, 110], ⟨236, true, (67387/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [73, 8, 112, 72, 29, 103, 67], ⟨356, false, (441123/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [89, 47, 108, 1, 120, 71, 114], ⟨16, true, (122633/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [88, 35, 109, 52, 112, 110], ⟨126, true, (52829/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [21, 10, 0, 112, 41, 19, 109], ⟨346, true, (120351/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [22, 11, 1, 113, 115, 71, 72], ⟨368, true, (14329/125000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [88, 106, 108, 9, 75, 67, 65], ⟨17, true, (111537/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,8, true⟩, [89, 107, 109, 10, 64, 60, 97], ⟨78, false, (579441/1000000)⟩⟩]
def state25 : List Endpoint := [⟨78, false, (579441/1000000)⟩, ⟨17, true, (111537/500000)⟩, ⟨368, true, (14329/125000)⟩, ⟨346, true, (120351/500000)⟩, ⟨126, true, (52829/500000)⟩, ⟨16, true, (122633/1000000)⟩, ⟨356, false, (441123/1000000)⟩, ⟨236, true, (67387/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def kept26 : List Endpoint := [⟨78, false, (579441/1000000)⟩, ⟨17, true, (111537/500000)⟩, ⟨368, true, (14329/125000)⟩, ⟨346, true, (120351/500000)⟩, ⟨126, true, (52829/500000)⟩, ⟨16, true, (122633/1000000)⟩, ⟨356, false, (441123/1000000)⟩, ⟨236, true, (67387/500000)⟩, ⟨168, false, (278411/1000000)⟩, ⟨36, true, (95687/1000000)⟩, ⟨137, false, (474229/1000000)⟩, ⟨347, true, (35129/200000)⟩, ⟨257, false, (139333/500000)⟩, ⟨27, false, (521943/1000000)⟩, ⟨456, true, (395257/1000000)⟩, ⟨169, true, (62937/500000)⟩, ⟨135, false, (321159/500000)⟩, ⟨134, false, (152009/250000)⟩, ⟨458, true, (49031/500000)⟩, ⟨145, true, (97991/250000)⟩, ⟨259, true, (14683/40000)⟩, ⟨249, true, (608879/1000000)⟩, ⟨239, true, (185347/500000)⟩, ⟨123, true, (10279/31250)⟩, ⟨18, true, (88679/250000)⟩, ⟨568, false, (521747/1000000)⟩, ⟨58, true, (338309/500000)⟩, ⟨48, true, (207567/500000)⟩, ⟨57, false, (311177/1000000)⟩, ⟨45, true, (503303/1000000)⟩, ⟨178, true, (2281/8000)⟩, ⟨17, false, (367227/1000000)⟩, ⟨234, true, (171909/1000000)⟩, ⟨349, true, (3543/10000)⟩, ⟨234, false, (431081/1000000)⟩, ⟨47, true, (170583/1000000)⟩, ⟨37, false, (111117/200000)⟩, ⟨369, true, (9111/62500)⟩, ⟨246, true, (21391/100000)⟩, ⟨49, true, (186197/500000)⟩, ⟨168, true, (139569/1000000)⟩, ⟨69, true, (65693/500000)⟩, ⟨56, true, (108933/500000)⟩, ⟨149, true, (100953/500000)⟩, ⟨15, true, (9873/62500)⟩, ⟨139, true, (51787/250000)⟩, ⟨14, true, (15511/50000)⟩, ⟨359, true, (125611/500000)⟩, ⟨358, true, (183999/1000000)⟩, ⟨138, true, (166381/1000000)⟩, ⟨235, true, (162887/500000)⟩, ⟨157, false, (291009/1000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked26 : references state25 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 19, 20, 21, 22, 24, 26, 27, 28, 30, 31, 32, 33, 34, 35, 43, 44, 45, 46, 48, 50, 52, 53, 57, 59, 62, 63, 64, 66, 67, 68, 69, 71, 74, 75, 76, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 118, 119, 120, 121, 123, 124, 125, 126, 127] = some kept26 := by decide +kernel

def steps26 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [55, 71, 73, 11, 7, 38, 78], ⟨267, true, (64011/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [56, 72, 74, 12, 23, 22, 21], ⟨279, true, (419909/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [57, 73, 75, 13, 76, 21], ⟨157, true, (51499/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [58, 74, 76, 14, 48, 46, 71], ⟨179, true, (70509/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [58, 1, 73, 75, 87, 46, 9], ⟨67, true, (123121/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [59, 2, 74, 76, 32, 31, 29], ⟨78, true, (443567/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [60, 3, 75, 77, 38, 56, 29], ⟨237, true, (5813/25000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [61, 4, 76, 78, 82, 55, 56], ⟨378, true, (15631/125000)⟩⟩]
def state26 : List Endpoint := [⟨378, true, (15631/125000)⟩, ⟨237, true, (5813/25000)⟩, ⟨78, true, (443567/1000000)⟩, ⟨67, true, (123121/1000000)⟩, ⟨179, true, (70509/500000)⟩, ⟨157, true, (51499/250000)⟩, ⟨279, true, (419909/1000000)⟩, ⟨267, true, (64011/500000)⟩] ++ kept26
theorem checked26 : replayWithCorners facts clauses kept26 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 25, [17, 13, 80], ⟨13, true, (7783/25000)⟩⟩, ⟨.polynomial 61, [18, 50, 46], ⟨39, true, (372849/1000000)⟩⟩, ⟨.polynomial 26, [15, 91, 50], ⟨18, true, (177601/500000)⟩⟩, ⟨.polynomial 27, [18, 15, 83], ⟨123, true, (41679/125000)⟩⟩, ⟨.polynomial 62, [19, 89, 49], ⟨239, true, (7471/20000)⟩⟩, ⟨.polynomial 0, [24, 86, 84], ⟨345, true, (72329/200000)⟩⟩, ⟨.polynomial 1, [85, 83, 11], ⟨145, true, (97999/250000)⟩⟩, ⟨.polynomial 63, [99, 89, 6, 1, 32], ⟨35, true, (58417/100000)⟩⟩]
def state27 : List Endpoint := [⟨35, true, (58417/100000)⟩, ⟨145, true, (97999/250000)⟩, ⟨345, true, (72329/200000)⟩, ⟨239, true, (7471/20000)⟩, ⟨123, true, (41679/125000)⟩, ⟨18, true, (177601/500000)⟩, ⟨39, true, (372849/1000000)⟩, ⟨13, true, (7783/25000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def steps28 : List Step := [⟨.polynomial 30, [48, 90, 4, 2, 33], ⟨235, true, (71607/200000)⟩⟩, ⟨.polynomial 3, [5, 92, 97, 93, 51], ⟨138, true, (184761/1000000)⟩⟩, ⟨.polynomial 93, [98, 51, 5, 93, 52], ⟨389, true, (157023/1000000)⟩⟩, ⟨.polynomial 94, [5, 91, 22, 93, 36], ⟨356, true, (278947/1000000)⟩⟩, ⟨.polynomial 32, [6, 2, 95, 94, 37], ⟨358, true, (24537/125000)⟩⟩, ⟨.polynomial 95, [95, 23, 0, 93, 27], ⟨138, true, (94093/500000)⟩⟩, ⟨.polynomial 64, [86, 39, 68, 8, 7], ⟨34, false, (302663/500000)⟩⟩, ⟨.polynomial 64, [87, 40, 107, 8, 9], ⟨14, false, (250423/500000)⟩⟩]
def state28 : List Endpoint := [⟨14, false, (250423/500000)⟩, ⟨34, false, (302663/500000)⟩, ⟨138, true, (94093/500000)⟩, ⟨358, true, (24537/125000)⟩, ⟨356, true, (278947/1000000)⟩, ⟨389, true, (157023/1000000)⟩, ⟨138, true, (184761/1000000)⟩, ⟨235, true, (71607/200000)⟩] ++ state27
theorem checked28 : replayWithCorners facts clauses state27 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 96, [108, 95, 59, 10, 88], ⟨347, true, (88411/500000)⟩⟩, ⟨.polynomial 97, [71, 39, 108, 10, 89], ⟨146, true, (276763/1000000)⟩⟩, ⟨.polynomial 65, [72, 44, 53, 11, 90], ⟨148, true, (42007/125000)⟩⟩, ⟨.polynomial 66, [59, 0, 106, 102, 44], ⟨248, true, (187283/1000000)⟩⟩, ⟨.polynomial 68, [12, 96, 72, 75, 44], ⟨59, true, (36591/250000)⟩⟩, ⟨.polynomial 69, [73, 43, 71, 14, 93], ⟨156, true, (257221/1000000)⟩⟩, ⟨.polynomial 70, [74, 48, 56, 15, 94], ⟨158, true, (15263/31250)⟩⟩, ⟨.polynomial 34, [14, 101, 51, 17, 90], ⟨359, true, (261323/1000000)⟩⟩]
def state29 : List Endpoint := [⟨359, true, (261323/1000000)⟩, ⟨158, true, (15263/31250)⟩, ⟨156, true, (257221/1000000)⟩, ⟨59, true, (36591/250000)⟩, ⟨248, true, (187283/1000000)⟩, ⟨148, true, (42007/125000)⟩, ⟨146, true, (276763/1000000)⟩, ⟨347, true, (88411/500000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.polynomial 7, [106, 103, 105, 17, 87], ⟨157, true, (206003/1000000)⟩⟩, ⟨.polynomial 98, [120, 76, 115, 112, 9], ⟨129, true, (149509/1000000)⟩⟩, ⟨.polynomial 35, [25, 19, 78, 110, 50], ⟨14, true, (159307/500000)⟩⟩, ⟨.polynomial 71, [26, 78, 117, 111, 11], ⟨139, true, (111307/500000)⟩⟩, ⟨.polynomial 36, [1, 104, 118, 21, 88], ⟨15, true, (79949/500000)⟩⟩, ⟨.polynomial 99, [26, 33, 119, 67, 68], ⟨189, true, (6519/31250)⟩⟩, ⟨.polynomial 37, [114, 106, 2, 23, 54], ⟨149, true, (10579/50000)⟩⟩, ⟨.polynomial 100, [81, 41, 120, 19, 64], ⟨36, true, (24397/250000)⟩⟩]
def state30 : List Endpoint := [⟨36, true, (24397/250000)⟩, ⟨149, true, (10579/50000)⟩, ⟨189, true, (6519/31250)⟩, ⟨15, true, (79949/500000)⟩, ⟨139, true, (111307/500000)⟩, ⟨14, true, (159307/500000)⟩, ⟨129, true, (149509/1000000)⟩, ⟨157, true, (206003/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨36, true, (24397/250000)⟩, ⟨149, true, (10579/50000)⟩, ⟨189, true, (6519/31250)⟩, ⟨15, true, (79949/500000)⟩, ⟨139, true, (111307/500000)⟩, ⟨14, true, (159307/500000)⟩, ⟨129, true, (149509/1000000)⟩, ⟨157, true, (206003/1000000)⟩, ⟨359, true, (261323/1000000)⟩, ⟨158, true, (15263/31250)⟩, ⟨156, true, (257221/1000000)⟩, ⟨59, true, (36591/250000)⟩, ⟨248, true, (187283/1000000)⟩, ⟨146, true, (276763/1000000)⟩, ⟨347, true, (88411/500000)⟩, ⟨14, false, (250423/500000)⟩, ⟨34, false, (302663/500000)⟩, ⟨138, true, (94093/500000)⟩, ⟨358, true, (24537/125000)⟩, ⟨389, true, (157023/1000000)⟩, ⟨235, true, (71607/200000)⟩, ⟨35, true, (58417/100000)⟩, ⟨145, true, (97999/250000)⟩, ⟨345, true, (72329/200000)⟩, ⟨239, true, (7471/20000)⟩, ⟨123, true, (41679/125000)⟩, ⟨18, true, (177601/500000)⟩, ⟨39, true, (372849/1000000)⟩, ⟨13, true, (7783/25000)⟩, ⟨378, true, (15631/125000)⟩, ⟨237, true, (5813/25000)⟩, ⟨78, true, (443567/1000000)⟩, ⟨67, true, (123121/1000000)⟩, ⟨179, true, (70509/500000)⟩, ⟨279, true, (419909/1000000)⟩, ⟨267, true, (64011/500000)⟩, ⟨78, false, (579441/1000000)⟩, ⟨17, true, (111537/500000)⟩, ⟨368, true, (14329/125000)⟩, ⟨346, true, (120351/500000)⟩, ⟨16, true, (122633/1000000)⟩, ⟨236, true, (67387/500000)⟩, ⟨168, false, (278411/1000000)⟩, ⟨137, false, (474229/1000000)⟩, ⟨257, false, (139333/500000)⟩, ⟨27, false, (521943/1000000)⟩, ⟨456, true, (395257/1000000)⟩, ⟨169, true, (62937/500000)⟩, ⟨135, false, (321159/500000)⟩, ⟨134, false, (152009/250000)⟩, ⟨458, true, (49031/500000)⟩, ⟨259, true, (14683/40000)⟩, ⟨58, true, (338309/500000)⟩, ⟨48, true, (207567/500000)⟩, ⟨57, false, (311177/1000000)⟩, ⟨45, true, (503303/1000000)⟩, ⟨234, true, (171909/1000000)⟩, ⟨37, false, (111117/200000)⟩, ⟨246, true, (21391/100000)⟩, ⟨49, true, (186197/500000)⟩, ⟨157, false, (291009/1000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42, 43, 45, 47, 48, 50, 52, 53, 54, 55, 56, 57, 58, 60, 66, 67, 68, 69, 72, 76, 78, 79, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.polynomial 101, [30, 76, 34, 81, 44], ⟨379, true, (27217/125000)⟩⟩, ⟨.polynomial 73, [94, 19, 53, 89, 67], ⟨38, true, (63151/500000)⟩⟩, ⟨.polynomial 102, [88, 61, 87, 57, 53, 93, 77], ⟨569, true, (7611/40000)⟩⟩, ⟨.polynomial 40, [26, 43, 25, 3, 85, 94, 52], ⟨56, true, (111129/500000)⟩⟩, ⟨.polynomial 103, [37, 4, 3, 44, 8, 36, 47], ⟨69, true, (1789/12500)⟩⟩, ⟨.polynomial 75, [85, 36, 43, 42, 22, 37, 62], ⟨168, true, (80989/500000)⟩⟩, ⟨.polynomial 41, [29, 32, 28, 4, 88, 59, 55], ⟨58, true, (678387/1000000)⟩⟩, ⟨.polynomial 77, [89, 96, 17, 5, 87, 0, 77], ⟨356, true, (281999/1000000)⟩⟩]
def state31 : List Endpoint := [⟨356, true, (281999/1000000)⟩, ⟨58, true, (678387/1000000)⟩, ⟨168, true, (80989/500000)⟩, ⟨69, true, (1789/12500)⟩, ⟨56, true, (111129/500000)⟩, ⟨569, true, (7611/40000)⟩, ⟨38, true, (63151/500000)⟩, ⟨379, true, (27217/125000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 42, [31, 98, 30, 35, 92, 19, 56], ⟨49, true, (199539/500000)⟩⟩, ⟨.polynomial 78, [14, 94, 10, 103, 99, 67, 81], ⟨126, true, (6803/62500)⟩⟩, ⟨.polynomial 43, [33, 0, 32, 51, 94, 96, 58], ⟨246, true, (109629/500000)⟩⟩, ⟨.polynomial 104, [20, 52, 28, 97, 29, 1, 59], ⟨268, true, (162993/1000000)⟩⟩, ⟨.polynomial 79, [35, 18, 34, 36, 96, 63, 60], ⟨249, true, (611031/1000000)⟩⟩, ⟨.polynomial 11, [104, 30, 102, 97, 66, 93, 87], ⟨468, true, (235247/1000000)⟩⟩, ⟨.polynomial 13, [15, 14, 104, 53, 5, 94, 29], ⟨369, true, (160023/1000000)⟩⟩, ⟨.polynomial 44, [88, 58, 18, 29, 20, 96, 37], ⟨37, false, (17113/31250)⟩⟩]
def state32 : List Endpoint := [⟨37, false, (17113/31250)⟩, ⟨369, true, (160023/1000000)⟩, ⟨468, true, (235247/1000000)⟩, ⟨249, true, (611031/1000000)⟩, ⟨268, true, (162993/1000000)⟩, ⟨246, true, (109629/500000)⟩, ⟨126, true, (6803/62500)⟩, ⟨49, true, (199539/500000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 45, [37, 94, 19, 30, 44, 95, 64], ⟨47, true, (86837/500000)⟩⟩, ⟨.polynomial 47, [109, 24, 22, 98, 45, 96, 66], ⟨57, true, (4837/20000)⟩⟩, ⟨.polynomial 48, [67, 62, 105, 99, 43, 97, 25], ⟨234, false, (79927/200000)⟩⟩, ⟨.polynomial 48, [75, 26, 106, 100, 44, 98, 68], ⟨257, true, (25189/125000)⟩⟩, ⟨.polynomial 83, [76, 96, 7, 101, 44, 99, 64], ⟨349, true, (192979/500000)⟩⟩, ⟨.polynomial 84, [104, 11, 33, 101, 109, 34, 63], ⟨234, true, (23921/125000)⟩⟩, ⟨.polynomial 105, [68, 59, 18, 100, 113, 29, 95], ⟨167, true, (222701/1000000)⟩⟩, ⟨.polynomial 50, [73, 60, 16, 101, 76, 30, 96], ⟨178, true, (296617/1000000)⟩⟩]
def state33 : List Endpoint := [⟨178, true, (296617/1000000)⟩, ⟨167, true, (222701/1000000)⟩, ⟨234, true, (23921/125000)⟩, ⟨349, true, (192979/500000)⟩, ⟨257, true, (25189/125000)⟩, ⟨234, false, (79927/200000)⟩, ⟨57, true, (4837/20000)⟩, ⟨47, true, (86837/500000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def kept34 : List Endpoint := [⟨178, true, (296617/1000000)⟩, ⟨167, true, (222701/1000000)⟩, ⟨234, true, (23921/125000)⟩, ⟨349, true, (192979/500000)⟩, ⟨257, true, (25189/125000)⟩, ⟨234, false, (79927/200000)⟩, ⟨57, true, (4837/20000)⟩, ⟨47, true, (86837/500000)⟩, ⟨37, false, (17113/31250)⟩, ⟨369, true, (160023/1000000)⟩, ⟨468, true, (235247/1000000)⟩, ⟨268, true, (162993/1000000)⟩, ⟨246, true, (109629/500000)⟩, ⟨126, true, (6803/62500)⟩, ⟨356, true, (281999/1000000)⟩, ⟨168, true, (80989/500000)⟩, ⟨69, true, (1789/12500)⟩, ⟨56, true, (111129/500000)⟩, ⟨569, true, (7611/40000)⟩, ⟨38, true, (63151/500000)⟩, ⟨36, true, (24397/250000)⟩, ⟨149, true, (10579/50000)⟩, ⟨189, true, (6519/31250)⟩, ⟨15, true, (79949/500000)⟩, ⟨139, true, (111307/500000)⟩, ⟨14, true, (159307/500000)⟩, ⟨157, true, (206003/1000000)⟩, ⟨359, true, (261323/1000000)⟩, ⟨158, true, (15263/31250)⟩, ⟨146, true, (276763/1000000)⟩, ⟨347, true, (88411/500000)⟩, ⟨34, false, (302663/500000)⟩, ⟨138, true, (94093/500000)⟩, ⟨358, true, (24537/125000)⟩, ⟨389, true, (157023/1000000)⟩, ⟨235, true, (71607/200000)⟩, ⟨145, true, (97999/250000)⟩, ⟨345, true, (72329/200000)⟩, ⟨378, true, (15631/125000)⟩, ⟨78, true, (443567/1000000)⟩, ⟨67, true, (123121/1000000)⟩, ⟨267, true, (64011/500000)⟩, ⟨78, false, (579441/1000000)⟩, ⟨368, true, (14329/125000)⟩, ⟨346, true, (120351/500000)⟩, ⟨16, true, (122633/1000000)⟩, ⟨236, true, (67387/500000)⟩, ⟨137, false, (474229/1000000)⟩, ⟨27, false, (521943/1000000)⟩, ⟨456, true, (395257/1000000)⟩, ⟨169, true, (62937/500000)⟩, ⟨135, false, (321159/500000)⟩, ⟨134, false, (152009/250000)⟩, ⟨57, false, (311177/1000000)⟩, ⟨157, false, (291009/1000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨24, false, (15185591293/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked34 : references state33 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 31, 32, 33, 37, 38, 40, 41, 42, 43, 44, 46, 47, 53, 55, 56, 59, 60, 62, 63, 64, 65, 67, 69, 70, 71, 72, 73, 78, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 117, 118, 119, 120] = some kept34 := by decide +kernel

def steps34 : List Step := [⟨.polynomial 86, [62, 47, 2, 26, 35, 72, 37], ⟨127, false, (316071/500000)⟩⟩, ⟨.polynomial 51, [38, 16, 37, 44, 77, 11, 53], ⟨568, true, (48601/125000)⟩⟩, ⟨.polynomial 106, [23, 45, 26, 12, 5, 17, 54], ⟨689, true, (114417/500000)⟩⟩, ⟨.polynomial 52, [40, 53, 39, 12, 81, 21, 54], ⟨469, true, (5054/15625)⟩⟩, ⟨.polynomial 53, [90, 21, 84], ⟨25, true, (204129/500000)⟩⟩, ⟨.polynomial 107, [53, 58, 9], ⟨25, false, (78951/125000)⟩⟩, ⟨.polynomial 108, [26, 90, 50], ⟨34, true, (43129/100000)⟩⟩, ⟨.polynomial 87, [27, 24, 21], ⟨35, true, (120369/200000)⟩⟩]
def state34 : List Endpoint := [⟨35, true, (120369/200000)⟩, ⟨34, true, (43129/100000)⟩, ⟨25, false, (78951/125000)⟩, ⟨25, true, (204129/500000)⟩, ⟨469, true, (5054/15625)⟩, ⟨689, true, (114417/500000)⟩, ⟨568, true, (48601/125000)⟩, ⟨127, false, (316071/500000)⟩] ++ kept34
theorem checked34 : replayWithCorners facts clauses kept34 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 88, [16, 61, 83], ⟨35, false, (765793/1000000)⟩⟩, ⟨.polynomial 109, [29, 54, 83], ⟨13, true, (313221/1000000)⟩⟩, ⟨.polynomial 55, [17, 16, 83], ⟨45, true, (127131/250000)⟩⟩, ⟨.polynomial 55, [78, 18, 84], ⟨57, false, (154043/500000)⟩⟩, ⟨.polynomial 14, [96, 94, 22], ⟨48, true, (421247/1000000)⟩⟩, ⟨.polynomial 56, [30, 95, 11], ⟨58, true, (352033/500000)⟩⟩, ⟨.polynomial 56, [31, 79, 96], ⟨568, false, (103471/200000)⟩⟩, ⟨.polynomial 57, [60, 97, 30], ⟨18, true, (377611/1000000)⟩⟩]
def state35 : List Endpoint := [⟨18, true, (377611/1000000)⟩, ⟨568, false, (103471/200000)⟩, ⟨58, true, (352033/500000)⟩, ⟨48, true, (421247/1000000)⟩, ⟨57, false, (154043/500000)⟩, ⟨45, true, (127131/250000)⟩, ⟨13, true, (313221/1000000)⟩, ⟨35, false, (765793/1000000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 110, [98, 32, 13], ⟨89, true, (232477/500000)⟩⟩, ⟨.polynomial 15, [63, 30, 91], ⟨123, true, (168311/500000)⟩⟩, ⟨.polynomial 90, [64, 97, 27], ⟨239, true, (387797/1000000)⟩⟩, ⟨.polynomial 111, [31, 32, 48], ⟨124, true, (604869/1000000)⟩⟩, ⟨.polynomial 91, [32, 99, 16], ⟨249, true, (317857/500000)⟩⟩, ⟨.polynomial 58, [25, 20, 75], ⟨125, false, (721639/1000000)⟩⟩, ⟨.polynomial 16, [102, 101, 40], ⟨259, true, (15051/40000)⟩⟩, ⟨.polynomial 17, [53, 98, 96], ⟨345, true, (181411/500000)⟩⟩]
def state36 : List Endpoint := [⟨345, true, (181411/500000)⟩, ⟨259, true, (15051/40000)⟩, ⟨125, false, (721639/1000000)⟩, ⟨249, true, (317857/500000)⟩, ⟨124, true, (604869/1000000)⟩, ⟨239, true, (387797/1000000)⟩, ⟨123, true, (168311/500000)⟩, ⟨89, true, (232477/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 19, [97, 96, 50], ⟨145, true, (392003/1000000)⟩⟩, ⟨.polynomial 92, [74, 35, 10], ⟨458, true, (113149/1000000)⟩⟩, ⟨.polynomial 23, [1], ⟨134, false, (607997/1000000)⟩⟩, ⟨.polynomial 24, [3], ⟨135, false, (318589/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [22, 108, 45, 114, 21, 30, 4], ⟨346, true, (12597/50000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [60, 0, 113, 49, 52, 105, 4], ⟨156, true, (129771/500000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [61, 1, 114, 50, 113, 54, 51], ⟨169, true, (13203/100000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [99, 105, 76, 51, 20, 7, 6], ⟨456, true, (399649/1000000)⟩⟩]
def state37 : List Endpoint := [⟨456, true, (399649/1000000)⟩, ⟨169, true, (13203/100000)⟩, ⟨156, true, (129771/500000)⟩, ⟨346, true, (12597/50000)⟩, ⟨135, false, (318589/500000)⟩, ⟨134, false, (607997/1000000)⟩, ⟨458, true, (113149/1000000)⟩, ⟨145, true, (392003/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 7,8, true⟩, [100, 106, 77, 52, 71, 70, 32], ⟨678, true, (114589/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [101, 107, 78, 53, 16, 67, 55], ⟨689, true, (46529/200000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 0,2, true⟩, [101, 107, 40, 41, 103, 28], ⟨27, false, (259617/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,5, false⟩, [102, 108, 41, 42, 30, 97], ⟨257, false, (137269/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [103, 109, 42, 43, 29, 12], ⟨347, true, (89709/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [104, 110, 43, 44, 27, 10, 9], ⟨137, false, (471119/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,8, false⟩, [105, 111, 44, 45, 57, 115, 71], ⟨378, true, (129601/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [104, 37, 121, 56, 31, 58], ⟨36, true, (100939/1000000)⟩⟩]
def state38 : List Endpoint := [⟨36, true, (100939/1000000)⟩, ⟨378, true, (129601/1000000)⟩, ⟨137, false, (471119/1000000)⟩, ⟨347, true, (89709/500000)⟩, ⟨257, false, (137269/500000)⟩, ⟨27, false, (259617/500000)⟩, ⟨689, true, (46529/200000)⟩, ⟨678, true, (114589/500000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨36, true, (100939/1000000)⟩, ⟨378, true, (129601/1000000)⟩, ⟨137, false, (471119/1000000)⟩, ⟨347, true, (89709/500000)⟩, ⟨257, false, (137269/500000)⟩, ⟨27, false, (259617/500000)⟩, ⟨689, true, (46529/200000)⟩, ⟨678, true, (114589/500000)⟩, ⟨456, true, (399649/1000000)⟩, ⟨169, true, (13203/100000)⟩, ⟨156, true, (129771/500000)⟩, ⟨135, false, (318589/500000)⟩, ⟨134, false, (607997/1000000)⟩, ⟨458, true, (113149/1000000)⟩, ⟨145, true, (392003/1000000)⟩, ⟨345, true, (181411/500000)⟩, ⟨259, true, (15051/40000)⟩, ⟨125, false, (721639/1000000)⟩, ⟨249, true, (317857/500000)⟩, ⟨124, true, (604869/1000000)⟩, ⟨239, true, (387797/1000000)⟩, ⟨123, true, (168311/500000)⟩, ⟨18, true, (377611/1000000)⟩, ⟨568, false, (103471/200000)⟩, ⟨58, true, (352033/500000)⟩, ⟨48, true, (421247/1000000)⟩, ⟨57, false, (154043/500000)⟩, ⟨13, true, (313221/1000000)⟩, ⟨35, false, (765793/1000000)⟩, ⟨568, true, (48601/125000)⟩, ⟨127, false, (316071/500000)⟩, ⟨167, true, (222701/1000000)⟩, ⟨234, true, (23921/125000)⟩, ⟨349, true, (192979/500000)⟩, ⟨234, false, (79927/200000)⟩, ⟨47, true, (86837/500000)⟩, ⟨37, false, (17113/31250)⟩, ⟨369, true, (160023/1000000)⟩, ⟨268, true, (162993/1000000)⟩, ⟨246, true, (109629/500000)⟩, ⟨126, true, (6803/62500)⟩, ⟨356, true, (281999/1000000)⟩, ⟨168, true, (80989/500000)⟩, ⟨69, true, (1789/12500)⟩, ⟨56, true, (111129/500000)⟩, ⟨38, true, (63151/500000)⟩, ⟨149, true, (10579/50000)⟩, ⟨15, true, (79949/500000)⟩, ⟨139, true, (111307/500000)⟩, ⟨14, true, (159307/500000)⟩, ⟨359, true, (261323/1000000)⟩, ⟨158, true, (15263/31250)⟩, ⟨138, true, (94093/500000)⟩, ⟨358, true, (24537/125000)⟩, ⟨235, true, (71607/200000)⟩, ⟨67, true, (123121/1000000)⟩, ⟨267, true, (64011/500000)⟩, ⟨78, false, (579441/1000000)⟩, ⟨16, true, (122633/1000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 30, 31, 38, 39, 41, 42, 43, 45, 47, 48, 49, 51, 52, 53, 54, 55, 56, 57, 59, 61, 63, 64, 65, 67, 68, 72, 73, 75, 80, 81, 82, 85, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 127, 128] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [69, 29, 85, 44, 28, 53], ⟨356, false, (423437/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 1,8, false⟩, [70, 30, 86, 45, 69, 52], ⟨168, false, (135903/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [70, 44, 87, 60, 92, 23, 86], ⟨236, true, (17017/125000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [60, 10, 88, 58, 39, 4], ⟨367, false, (78957/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [21, 14, 44, 87, 36, 19, 85], ⟨346, true, (129983/500000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [22, 15, 45, 88, 89, 58, 57], ⟨368, true, (120847/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [36, 37, 62, 46, 22, 80, 79], ⟨569, true, (48199/250000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [70, 13, 89, 45, 96, 29, 93], ⟨16, true, (31247/250000)⟩⟩]
def state39 : List Endpoint := [⟨16, true, (31247/250000)⟩, ⟨569, true, (48199/250000)⟩, ⟨368, true, (120847/1000000)⟩, ⟨346, true, (129983/500000)⟩, ⟨367, false, (78957/250000)⟩, ⟨236, true, (17017/125000)⟩, ⟨168, false, (135903/500000)⟩, ⟨356, false, (423437/1000000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [70, 84, 86, 11, 35, 57, 55], ⟨17, true, (227073/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,6, true⟩, [71, 85, 87, 12, 6, 48, 92], ⟨267, true, (64733/500000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 2,9, true⟩, [72, 86, 88, 13, 30, 28, 26], ⟨279, true, (434607/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 5,1, false⟩, [73, 87, 89, 14, 90, 25], ⟨157, true, (51501/250000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 1,9, true⟩, [74, 88, 90, 15, 60, 58, 86], ⟨179, true, (14643/100000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [74, 1, 88, 89, 100, 57, 5], ⟨67, true, (124437/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [75, 2, 89, 90, 39, 38, 36], ⟨78, true, (460103/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,3, false⟩, [76, 3, 90, 91, 47, 69, 36], ⟨237, true, (252181/1000000)⟩⟩]
def state40 : List Endpoint := [⟨237, true, (252181/1000000)⟩, ⟨78, true, (460103/1000000)⟩, ⟨67, true, (124437/1000000)⟩, ⟨179, true, (14643/100000)⟩, ⟨157, true, (51501/250000)⟩, ⟨279, true, (434607/1000000)⟩, ⟨267, true, (64733/500000)⟩, ⟨17, true, (227073/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 112, [16, 103, 11], ⟨34, true, (90781/200000)⟩⟩, ⟨.polynomial 113, [17, 61, 58], ⟨35, true, (151299/250000)⟩⟩, ⟨.polynomial 25, [18, 10, 95], ⟨13, true, (318927/1000000)⟩⟩, ⟨.polynomial 61, [19, 62, 56], ⟨39, true, (202041/500000)⟩⟩, ⟨.polynomial 26, [12, 105, 62], ⟨18, true, (189983/500000)⟩⟩, ⟨.polynomial 27, [18, 61, 98], ⟨123, true, (5281/15625)⟩⟩, ⟨.polynomial 62, [19, 104, 59], ⟨239, true, (389159/1000000)⟩⟩, ⟨.polynomial 114, [106, 63, 33], ⟨125, true, (46139/100000)⟩⟩]
def state41 : List Endpoint := [⟨125, true, (46139/100000)⟩, ⟨239, true, (389159/1000000)⟩, ⟨123, true, (5281/15625)⟩, ⟨18, true, (189983/500000)⟩, ⟨39, true, (202041/500000)⟩, ⟨13, true, (318927/1000000)⟩, ⟨35, true, (151299/250000)⟩, ⟨34, true, (90781/200000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def kept42 : List Endpoint := [⟨125, true, (46139/100000)⟩, ⟨239, true, (389159/1000000)⟩, ⟨123, true, (5281/15625)⟩, ⟨18, true, (189983/500000)⟩, ⟨39, true, (202041/500000)⟩, ⟨13, true, (318927/1000000)⟩, ⟨35, true, (151299/250000)⟩, ⟨34, true, (90781/200000)⟩, ⟨237, true, (252181/1000000)⟩, ⟨78, true, (460103/1000000)⟩, ⟨67, true, (124437/1000000)⟩, ⟨179, true, (14643/100000)⟩, ⟨157, true, (51501/250000)⟩, ⟨279, true, (434607/1000000)⟩, ⟨267, true, (64733/500000)⟩, ⟨17, true, (227073/1000000)⟩, ⟨16, true, (31247/250000)⟩, ⟨569, true, (48199/250000)⟩, ⟨368, true, (120847/1000000)⟩, ⟨346, true, (129983/500000)⟩, ⟨367, false, (78957/250000)⟩, ⟨236, true, (17017/125000)⟩, ⟨168, false, (135903/500000)⟩, ⟨356, false, (423437/1000000)⟩, ⟨137, false, (471119/1000000)⟩, ⟨347, true, (89709/500000)⟩, ⟨257, false, (137269/500000)⟩, ⟨27, false, (259617/500000)⟩, ⟨456, true, (399649/1000000)⟩, ⟨169, true, (13203/100000)⟩, ⟨135, false, (318589/500000)⟩, ⟨134, false, (607997/1000000)⟩, ⟨458, true, (113149/1000000)⟩, ⟨124, true, (604869/1000000)⟩, ⟨568, false, (103471/200000)⟩, ⟨58, true, (352033/500000)⟩, ⟨48, true, (421247/1000000)⟩, ⟨57, false, (154043/500000)⟩, ⟨35, false, (765793/1000000)⟩, ⟨234, true, (23921/125000)⟩, ⟨349, true, (192979/500000)⟩, ⟨234, false, (79927/200000)⟩, ⟨47, true, (86837/500000)⟩, ⟨37, false, (17113/31250)⟩, ⟨246, true, (109629/500000)⟩, ⟨56, true, (111129/500000)⟩, ⟨38, true, (63151/500000)⟩, ⟨149, true, (10579/50000)⟩, ⟨15, true, (79949/500000)⟩, ⟨14, true, (159307/500000)⟩, ⟨359, true, (261323/1000000)⟩, ⟨149, false, (413304891207/1000000000000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked42 : references state41 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 32, 33, 35, 36, 37, 43, 47, 48, 49, 50, 52, 56, 57, 58, 59, 60, 63, 68, 69, 70, 71, 73, 74, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114] = some kept42 := by decide +kernel

def steps42 : List Step := [⟨.polynomial 115, [75, 74, 17], ⟨259, true, (94699/250000)⟩⟩, ⟨.polynomial 0, [26, 71, 69], ⟨345, true, (182709/500000)⟩⟩, ⟨.polynomial 1, [70, 69, 14], ⟨145, true, (98001/250000)⟩⟩, ⟨.polynomial 116, [9, 80, 49, 48, 64], ⟨36, true, (101313/1000000)⟩⟩, ⟨.polynomial 63, [11, 75, 9, 2, 35], ⟨35, true, (306713/500000)⟩⟩, ⟨.polynomial 30, [44, 76, 7, 3, 36], ⟨235, true, (23809/62500)⟩⟩, ⟨.polynomial 3, [8, 78, 82, 79, 47], ⟨138, true, (200359/1000000)⟩⟩, ⟨.polynomial 93, [83, 47, 8, 79, 48], ⟨389, true, (180379/1000000)⟩⟩]
def state42 : List Endpoint := [⟨389, true, (180379/1000000)⟩, ⟨138, true, (200359/1000000)⟩, ⟨235, true, (23809/62500)⟩, ⟨35, true, (306713/500000)⟩, ⟨36, true, (101313/1000000)⟩, ⟨145, true, (98001/250000)⟩, ⟨345, true, (182709/500000)⟩, ⟨259, true, (94699/250000)⟩] ++ kept42
theorem checked42 : replayWithCorners facts clauses kept42 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.polynomial 94, [6, 77, 27, 79, 39], ⟨356, true, (297441/1000000)⟩⟩, ⟨.polynomial 32, [7, 2, 81, 80, 40], ⟨358, true, (20683/100000)⟩⟩, ⟨.polynomial 95, [81, 28, 0, 79, 33], ⟨138, true, (206651/1000000)⟩⟩, ⟨.polynomial 64, [74, 42, 60, 9, 8], ⟨34, false, (297223/500000)⟩⟩, ⟨.polynomial 64, [75, 43, 19, 9, 10], ⟨14, false, (23469/50000)⟩⟩, ⟨.polynomial 96, [20, 81, 55, 11, 76], ⟨347, true, (91931/500000)⟩⟩, ⟨.polynomial 65, [63, 46, 50, 11, 77], ⟨148, true, (175013/500000)⟩⟩, ⟨.polynomial 66, [54, 0, 48, 87, 46], ⟨248, true, (50673/250000)⟩⟩]
def state43 : List Endpoint := [⟨248, true, (50673/250000)⟩, ⟨148, true, (175013/500000)⟩, ⟨347, true, (91931/500000)⟩, ⟨14, false, (23469/50000)⟩, ⟨34, false, (297223/500000)⟩, ⟨138, true, (206651/1000000)⟩, ⟨358, true, (20683/100000)⟩, ⟨356, true, (297441/1000000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def steps44 : List Step := [⟨.polynomial 68, [11, 82, 64, 66, 46], ⟨59, true, (155111/1000000)⟩⟩, ⟨.polynomial 70, [65, 49, 52, 14, 80], ⟨158, true, (63959/125000)⟩⟩, ⟨.polynomial 7, [89, 86, 88, 15, 72], ⟨157, true, (41201/200000)⟩⟩, ⟨.polynomial 98, [100, 66, 97, 52, 6], ⟨129, true, (80883/500000)⟩⟩, ⟨.polynomial 35, [25, 17, 68, 93, 50], ⟨14, true, (327453/1000000)⟩⟩, ⟨.polynomial 35, [8, 51, 26, 18, 94], ⟨15, false, (332813/1000000)⟩⟩, ⟨.polynomial 71, [27, 69, 100, 95, 9], ⟨139, true, (247383/1000000)⟩⟩, ⟨.polynomial 36, [2, 89, 101, 20, 74], ⟨15, true, (5059/31250)⟩⟩]
def state44 : List Endpoint := [⟨15, true, (5059/31250)⟩, ⟨139, true, (247383/1000000)⟩, ⟨15, false, (332813/1000000)⟩, ⟨14, true, (327453/1000000)⟩, ⟨129, true, (80883/500000)⟩, ⟨157, true, (41201/200000)⟩, ⟨158, true, (63959/125000)⟩, ⟨59, true, (155111/1000000)⟩] ++ state43
theorem checked44 : replayWithCorners facts clauses state43 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 117, [27, 90, 102, 6, 2], ⟨189, true, (49831/200000)⟩⟩, ⟨.polynomial 37, [98, 91, 2, 22, 55], ⟨149, true, (14283/62500)⟩⟩, ⟨.polynomial 118, [22, 40, 36, 47, 46], ⟨26, true, (1487/15625)⟩⟩, ⟨.polynomial 100, [72, 45, 104, 18, 61], ⟨36, true, (13173/125000)⟩⟩, ⟨.polynomial 101, [36, 93, 41, 98, 54], ⟨379, true, (4653/20000)⟩⟩, ⟨.polynomial 73, [109, 19, 64, 105, 85], ⟨38, true, (8251/62500)⟩⟩, ⟨.polynomial 40, [28, 46, 27, 2, 101, 109, 61], ⟨56, true, (57369/250000)⟩⟩, ⟨.polynomial 103, [42, 3, 2, 47, 8, 41, 55], ⟨69, true, (79909/500000)⟩⟩]
def state45 : List Endpoint := [⟨69, true, (79909/500000)⟩, ⟨56, true, (57369/250000)⟩, ⟨38, true, (8251/62500)⟩, ⟨379, true, (4653/20000)⟩, ⟨36, true, (13173/125000)⟩, ⟨26, true, (1487/15625)⟩, ⟨149, true, (14283/62500)⟩, ⟨189, true, (49831/200000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 75, [101, 41, 50, 47, 21, 42, 75], ⟨168, true, (87603/500000)⟩⟩, ⟨.polynomial 41, [64, 94, 31, 36, 30, 3, 104], ⟨48, false, (139679/250000)⟩⟩, ⟨.polynomial 41, [32, 37, 31, 4, 105, 70, 65], ⟨58, true, (176221/250000)⟩⟩, ⟨.polynomial 42, [33, 113, 32, 39, 108, 18, 65], ⟨49, true, (429247/1000000)⟩⟩, ⟨.polynomial 78, [15, 110, 10, 9, 114, 80, 98], ⟨126, true, (57091/500000)⟩⟩, ⟨.polynomial 43, [35, 0, 34, 58, 110, 112, 67], ⟨246, true, (225569/1000000)⟩⟩, ⟨.polynomial 104, [20, 59, 27, 113, 28, 1, 68], ⟨268, true, (88273/500000)⟩⟩, ⟨.polynomial 79, [37, 19, 36, 40, 112, 38, 69], ⟨249, true, (321551/500000)⟩⟩]
def state46 : List Endpoint := [⟨249, true, (321551/500000)⟩, ⟨268, true, (88273/500000)⟩, ⟨246, true, (225569/1000000)⟩, ⟨126, true, (57091/500000)⟩, ⟨49, true, (429247/1000000)⟩, ⟨58, true, (176221/250000)⟩, ⟨48, false, (139679/250000)⟩, ⟨168, true, (87603/500000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def kept47 : List Endpoint := [⟨249, true, (321551/500000)⟩, ⟨268, true, (88273/500000)⟩, ⟨246, true, (225569/1000000)⟩, ⟨126, true, (57091/500000)⟩, ⟨49, true, (429247/1000000)⟩, ⟨58, true, (176221/250000)⟩, ⟨48, false, (139679/250000)⟩, ⟨168, true, (87603/500000)⟩, ⟨69, true, (79909/500000)⟩, ⟨56, true, (57369/250000)⟩, ⟨38, true, (8251/62500)⟩, ⟨36, true, (13173/125000)⟩, ⟨26, true, (1487/15625)⟩, ⟨149, true, (14283/62500)⟩, ⟨189, true, (49831/200000)⟩, ⟨15, true, (5059/31250)⟩, ⟨139, true, (247383/1000000)⟩, ⟨14, true, (327453/1000000)⟩, ⟨129, true, (80883/500000)⟩, ⟨157, true, (41201/200000)⟩, ⟨59, true, (155111/1000000)⟩, ⟨248, true, (50673/250000)⟩, ⟨347, true, (91931/500000)⟩, ⟨14, false, (23469/50000)⟩, ⟨34, false, (297223/500000)⟩, ⟨138, true, (206651/1000000)⟩, ⟨358, true, (20683/100000)⟩, ⟨356, true, (297441/1000000)⟩, ⟨389, true, (180379/1000000)⟩, ⟨235, true, (23809/62500)⟩, ⟨35, true, (306713/500000)⟩, ⟨145, true, (98001/250000)⟩, ⟨345, true, (182709/500000)⟩, ⟨259, true, (94699/250000)⟩, ⟨125, true, (46139/100000)⟩, ⟨239, true, (389159/1000000)⟩, ⟨123, true, (5281/15625)⟩, ⟨34, true, (90781/200000)⟩, ⟨179, true, (14643/100000)⟩, ⟨267, true, (64733/500000)⟩, ⟨17, true, (227073/1000000)⟩, ⟨16, true, (31247/250000)⟩, ⟨368, true, (120847/1000000)⟩, ⟨346, true, (129983/500000)⟩, ⟨236, true, (17017/125000)⟩, ⟨168, false, (135903/500000)⟩, ⟨137, false, (471119/1000000)⟩, ⟨257, false, (137269/500000)⟩, ⟨27, false, (259617/500000)⟩, ⟨456, true, (399649/1000000)⟩, ⟨169, true, (13203/100000)⟩, ⟨135, false, (318589/500000)⟩, ⟨134, false, (607997/1000000)⟩, ⟨124, true, (604869/1000000)⟩, ⟨568, false, (103471/200000)⟩, ⟨48, true, (421247/1000000)⟩, ⟨57, false, (154043/500000)⟩, ⟨35, false, (765793/1000000)⟩, ⟨234, true, (23921/125000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked47 : references state46 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23, 24, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 39, 40, 41, 42, 47, 51, 54, 55, 56, 58, 59, 61, 62, 64, 66, 67, 68, 69, 70, 71, 73, 74, 76, 77, 78, 79, 92, 93, 94, 95, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 121, 122] = some kept47 := by decide +kernel

def steps47 : List Step := [⟨.polynomial 11, [85, 25, 83, 79, 55, 75, 70], ⟨468, true, (240381/1000000)⟩⟩, ⟨.polynomial 119, [10, 26, 84, 78, 6, 76, 55], ⟨13, true, (319921/1000000)⟩⟩, ⟨.polynomial 13, [15, 13, 86, 45, 6, 77, 25], ⟨369, true, (23483/125000)⟩⟩, ⟨.polynomial 44, [72, 49, 18, 25, 20, 79, 34], ⟨37, false, (537143/1000000)⟩⟩, ⟨.polynomial 120, [68, 50, 38, 26, 57, 80, 35], ⟨237, false, (80749/200000)⟩⟩, ⟨.polynomial 82, [82, 90, 20, 48, 3, 54, 62], ⟨146, true, (290521/1000000)⟩⟩, ⟨.polynomial 45, [36, 79, 21, 28, 4, 80, 57], ⟨47, true, (182941/1000000)⟩⟩, ⟨.polynomial 47, [59, 63, 24, 83, 5, 81, 44], ⟨157, false, (70009/250000)⟩⟩]
def state47 : List Endpoint := [⟨157, false, (70009/250000)⟩, ⟨47, true, (182941/1000000)⟩, ⟨146, true, (290521/1000000)⟩, ⟨237, false, (80749/200000)⟩, ⟨37, false, (537143/1000000)⟩, ⟨369, true, (23483/125000)⟩, ⟨13, true, (319921/1000000)⟩, ⟨468, true, (240381/1000000)⟩] ++ kept47
theorem checked47 : replayWithCorners facts clauses kept47 steps47 = some state47 := by
  decide +kernel

def steps48 : List Step := [⟨.polynomial 47, [45, 27, 25, 84, 6, 82, 60], ⟨57, true, (252817/1000000)⟩⟩, ⟨.polynomial 48, [67, 28, 62, 85, 45, 83, 61], ⟨257, true, (10453/50000)⟩⟩, ⟨.polynomial 83, [68, 81, 10, 86, 45, 84, 57], ⟨349, true, (82901/200000)⟩⟩, ⟨.polynomial 84, [89, 14, 32, 86, 93, 5, 56], ⟨234, true, (207823/1000000)⟩⟩, ⟨.polynomial 105, [61, 52, 21, 85, 97, 31, 81], ⟨167, true, (114177/500000)⟩⟩, ⟨.polynomial 86, [77, 59, 1, 32, 42, 86, 45], ⟨127, false, (605099/1000000)⟩⟩, ⟨.polynomial 121, [95, 52, 94, 33, 47, 1, 0], ⟨569, true, (98559/500000)⟩⟩, ⟨.polynomial 51, [67, 69, 47, 22, 46, 57, 92], ⟨468, false, (359617/1000000)⟩⟩]
def state48 : List Endpoint := [⟨468, false, (359617/1000000)⟩, ⟨569, true, (98559/500000)⟩, ⟨127, false, (605099/1000000)⟩, ⟨167, true, (114177/500000)⟩, ⟨234, true, (207823/1000000)⟩, ⟨349, true, (82901/200000)⟩, ⟨257, true, (10453/50000)⟩, ⟨57, true, (252817/1000000)⟩] ++ state47
theorem checked48 : replayWithCorners facts clauses state47 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 51, [48, 23, 47, 58, 93, 15, 68], ⟨568, true, (406567/1000000)⟩⟩, ⟨.polynomial 106, [30, 59, 33, 16, 6, 24, 69], ⟨689, true, (262677/1000000)⟩⟩, ⟨.polynomial 52, [50, 68, 49, 15, 97, 3, 69], ⟨469, true, (353089/1000000)⟩⟩, ⟨.polynomial 122, [31, 104, 21], ⟨24, true, (413737/1000000)⟩⟩, ⟨.polynomial 53, [32, 29, 101], ⟨25, true, (104411/250000)⟩⟩, ⟨.polynomial 107, [69, 77, 11], ⟨25, false, (30913/50000)⟩⟩, ⟨.polynomial 108, [33, 107, 65], ⟨34, true, (9167/20000)⟩⟩, ⟨.polynomial 87, [34, 32, 50], ⟨35, true, (632301/1000000)⟩⟩]
def state49 : List Endpoint := [⟨35, true, (632301/1000000)⟩, ⟨34, true, (9167/20000)⟩, ⟨25, false, (30913/50000)⟩, ⟨25, true, (104411/250000)⟩, ⟨24, true, (413737/1000000)⟩, ⟨469, true, (353089/1000000)⟩, ⟨689, true, (262677/1000000)⟩, ⟨568, true, (406567/1000000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def kept50 : List Endpoint := [⟨35, true, (632301/1000000)⟩, ⟨34, true, (9167/20000)⟩, ⟨25, false, (30913/50000)⟩, ⟨25, true, (104411/250000)⟩, ⟨24, true, (413737/1000000)⟩, ⟨469, true, (353089/1000000)⟩, ⟨689, true, (262677/1000000)⟩, ⟨568, true, (406567/1000000)⟩, ⟨468, false, (359617/1000000)⟩, ⟨569, true, (98559/500000)⟩, ⟨127, false, (605099/1000000)⟩, ⟨167, true, (114177/500000)⟩, ⟨234, true, (207823/1000000)⟩, ⟨257, true, (10453/50000)⟩, ⟨57, true, (252817/1000000)⟩, ⟨157, false, (70009/250000)⟩, ⟨47, true, (182941/1000000)⟩, ⟨146, true, (290521/1000000)⟩, ⟨237, false, (80749/200000)⟩, ⟨37, false, (537143/1000000)⟩, ⟨369, true, (23483/125000)⟩, ⟨468, true, (240381/1000000)⟩, ⟨268, true, (88273/500000)⟩, ⟨246, true, (225569/1000000)⟩, ⟨126, true, (57091/500000)⟩, ⟨48, false, (139679/250000)⟩, ⟨168, true, (87603/500000)⟩, ⟨69, true, (79909/500000)⟩, ⟨56, true, (57369/250000)⟩, ⟨38, true, (8251/62500)⟩, ⟨36, true, (13173/125000)⟩, ⟨26, true, (1487/15625)⟩, ⟨149, true, (14283/62500)⟩, ⟨189, true, (49831/200000)⟩, ⟨15, true, (5059/31250)⟩, ⟨14, true, (327453/1000000)⟩, ⟨129, true, (80883/500000)⟩, ⟨157, true, (41201/200000)⟩, ⟨59, true, (155111/1000000)⟩, ⟨347, true, (91931/500000)⟩, ⟨34, false, (297223/500000)⟩, ⟨138, true, (206651/1000000)⟩, ⟨358, true, (20683/100000)⟩, ⟨389, true, (180379/1000000)⟩, ⟨267, true, (64733/500000)⟩, ⟨16, true, (31247/250000)⟩, ⟨236, true, (17017/125000)⟩, ⟨257, false, (137269/500000)⟩, ⟨456, true, (399649/1000000)⟩, ⟨57, false, (154043/500000)⟩, ⟨458, false, (323769596013/1000000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked50 : references state49 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42, 43, 44, 46, 48, 49, 50, 52, 63, 65, 68, 71, 73, 80, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept50 := by decide +kernel

def steps50 : List Step := [⟨.polynomial 88, [19, 49, 67], ⟨35, false, (752229/1000000)⟩⟩, ⟨.polynomial 109, [31, 46, 67], ⟨13, true, (80843/250000)⟩⟩, ⟨.polynomial 55, [18, 16, 67], ⟨45, true, (264379/500000)⟩⟩, ⟨.polynomial 55, [63, 19, 68], ⟨57, false, (298819/1000000)⟩⟩, ⟨.polynomial 14, [80, 78, 25], ⟨48, true, (426381/1000000)⟩⟩, ⟨.polynomial 56, [33, 79, 12], ⟨58, true, (729043/1000000)⟩⟩, ⟨.polynomial 56, [34, 64, 80], ⟨568, false, (510137/1000000)⟩⟩, ⟨.polynomial 57, [52, 81, 33], ⟨18, true, (196597/500000)⟩⟩]
def state50 : List Endpoint := [⟨18, true, (196597/500000)⟩, ⟨568, false, (510137/1000000)⟩, ⟨58, true, (729043/1000000)⟩, ⟨48, true, (426381/1000000)⟩, ⟨57, false, (298819/1000000)⟩, ⟨45, true, (264379/500000)⟩, ⟨13, true, (80843/250000)⟩, ⟨35, false, (752229/1000000)⟩] ++ kept50
theorem checked50 : replayWithCorners facts clauses kept50 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 110, [82, 35, 14], ⟨89, true, (103099/200000)⟩⟩, ⟨.polynomial 123, [27, 56, 76], ⟨235, false, (585283/1000000)⟩⟩, ⟨.polynomial 15, [56, 34, 76], ⟨123, true, (171659/500000)⟩⟩, ⟨.polynomial 111, [34, 35, 28], ⟨124, true, (9848/15625)⟩⟩, ⟨.polynomial 91, [35, 66, 83], ⟨469, false, (508891/1000000)⟩⟩, ⟨.polynomial 58, [26, 23, 28], ⟨125, false, (27043/40000)⟩⟩, ⟨.polynomial 16, [86, 85, 23], ⟨259, true, (191559/500000)⟩⟩, ⟨.polynomial 17, [54, 82, 80], ⟨345, true, (184931/500000)⟩⟩]
def state51 : List Endpoint := [⟨345, true, (184931/500000)⟩, ⟨259, true, (191559/500000)⟩, ⟨125, false, (27043/40000)⟩, ⟨469, false, (508891/1000000)⟩, ⟨124, true, (9848/15625)⟩, ⟨123, true, (171659/500000)⟩, ⟨235, false, (585283/1000000)⟩, ⟨89, true, (103099/200000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 19, [81, 80, 53], ⟨145, true, (78401/200000)⟩⟩, ⟨.polynomial 92, [65, 38, 10], ⟨458, true, (129893/1000000)⟩⟩, ⟨.polynomial 124, [22, 43], ⟨28, true, (46943/250000)⟩⟩, ⟨.polynomial 23, [2], ⟨134, false, (121599/200000)⟩⟩, ⟨.polynomial 24, [4], ⟨135, false, (315069/500000)⟩⟩, ⟨.barycentric ⟨(0,2,5), 6, 3,4, false⟩, [23, 93, 49, 52, 22, 33, 5], ⟨346, true, (5409/20000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [62, 0, 98, 52, 56, 90, 5], ⟨156, true, (33217/125000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [84, 89, 68, 53, 20, 7, 6], ⟨456, true, (40829/100000)⟩⟩]
def state52 : List Endpoint := [⟨456, true, (40829/100000)⟩, ⟨156, true, (33217/125000)⟩, ⟨346, true, (5409/20000)⟩, ⟨135, false, (315069/500000)⟩, ⟨134, false, (121599/200000)⟩, ⟨28, true, (46943/250000)⟩, ⟨458, true, (129893/1000000)⟩, ⟨145, true, (78401/200000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [85, 90, 69, 54, 15, 67, 57], ⟨689, true, (266651/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 2,5, false⟩, [85, 90, 39, 41, 28, 80], ⟨257, false, (131387/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,4, false⟩, [86, 91, 40, 42, 27, 10], ⟨347, true, (191887/1000000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 3,1, false⟩, [87, 92, 41, 43, 25, 7, 6], ⟨137, false, (233057/500000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 4,8, true⟩, [88, 93, 42, 44, 23, 10], ⟨478, true, (22067/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [54, 50, 103, 105, 89, 79], ⟨456, false, (6833/15625)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [88, 37, 104, 58, 30, 59], ⟨36, true, (10701/100000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,1, true⟩, [89, 38, 105, 59, 65, 23], ⟨16, true, (2529/20000)⟩⟩]
def state53 : List Endpoint := [⟨16, true, (2529/20000)⟩, ⟨36, true, (10701/100000)⟩, ⟨456, false, (6833/15625)⟩, ⟨478, true, (22067/200000)⟩, ⟨137, false, (233057/500000)⟩, ⟨347, true, (191887/1000000)⟩, ⟨257, false, (131387/500000)⟩, ⟨689, true, (266651/1000000)⟩] ++ state52
theorem checked53 : replayWithCorners facts clauses state52 steps53 = some state53 := by
  decide +kernel

def kept54 : List Endpoint := [⟨16, true, (2529/20000)⟩, ⟨36, true, (10701/100000)⟩, ⟨456, false, (6833/15625)⟩, ⟨478, true, (22067/200000)⟩, ⟨137, false, (233057/500000)⟩, ⟨347, true, (191887/1000000)⟩, ⟨257, false, (131387/500000)⟩, ⟨689, true, (266651/1000000)⟩, ⟨456, true, (40829/100000)⟩, ⟨156, true, (33217/125000)⟩, ⟨135, false, (315069/500000)⟩, ⟨134, false, (121599/200000)⟩, ⟨28, true, (46943/250000)⟩, ⟨458, true, (129893/1000000)⟩, ⟨145, true, (78401/200000)⟩, ⟨345, true, (184931/500000)⟩, ⟨259, true, (191559/500000)⟩, ⟨125, false, (27043/40000)⟩, ⟨469, false, (508891/1000000)⟩, ⟨124, true, (9848/15625)⟩, ⟨123, true, (171659/500000)⟩, ⟨235, false, (585283/1000000)⟩, ⟨18, true, (196597/500000)⟩, ⟨568, false, (510137/1000000)⟩, ⟨58, true, (729043/1000000)⟩, ⟨48, true, (426381/1000000)⟩, ⟨57, false, (298819/1000000)⟩, ⟨45, true, (264379/500000)⟩, ⟨13, true, (80843/250000)⟩, ⟨35, false, (752229/1000000)⟩, ⟨469, true, (353089/1000000)⟩, ⟨568, true, (406567/1000000)⟩, ⟨468, false, (359617/1000000)⟩, ⟨127, false, (605099/1000000)⟩, ⟨167, true, (114177/500000)⟩, ⟨234, true, (207823/1000000)⟩, ⟨47, true, (182941/1000000)⟩, ⟨146, true, (290521/1000000)⟩, ⟨369, true, (23483/125000)⟩, ⟨268, true, (88273/500000)⟩, ⟨246, true, (225569/1000000)⟩, ⟨168, true, (87603/500000)⟩, ⟨56, true, (57369/250000)⟩, ⟨149, true, (14283/62500)⟩, ⟨15, true, (5059/31250)⟩, ⟨14, true, (327453/1000000)⟩, ⟨129, true, (80883/500000)⟩, ⟨157, true, (41201/200000)⟩, ⟨59, true, (155111/1000000)⟩, ⟨138, true, (206651/1000000)⟩, ⟨358, true, (20683/100000)⟩, ⟨267, true, (64733/500000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨345, false, (431998165629/1000000000000)⟩, ⟨289, false, (41373/50000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨18, false, (32827/62500)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked54 : references state53 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 37, 39, 40, 42, 43, 44, 48, 49, 52, 54, 55, 58, 60, 64, 66, 67, 68, 69, 70, 73, 74, 76, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110] = some kept54 := by decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(0,8,5), 6, 3,5, true⟩, [59, 31, 74, 42, 29, 50], ⟨356, false, (201941/500000)⟩⟩, ⟨.barycentric ⟨(0,8,1), 6, 2,3, false⟩, [59, 42, 75, 1, 79, 21, 74], ⟨236, true, (68661/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [57, 32, 73, 42, 21, 48], ⟨126, true, (22987/200000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,4, false⟩, [20, 12, 0, 75, 38, 18, 73], ⟨346, true, (69681/250000)⟩⟩, ⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [21, 13, 1, 76, 77, 54, 53], ⟨368, true, (25597/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 5,9, false⟩, [38, 39, 56, 2, 21, 68, 67], ⟨569, true, (40497/200000)⟩⟩, ⟨.barycentric ⟨(2,8,9), 6, 0,1, true⟩, [60, 13, 77, 45, 83, 28, 81], ⟨16, true, (126739/1000000)⟩⟩, ⟨.barycentric ⟨(3,4,5), 7, 0,1, true⟩, [60, 72, 74, 12, 35, 52, 51], ⟨17, true, (116147/500000)⟩⟩]
def state54 : List Endpoint := [⟨17, true, (116147/500000)⟩, ⟨16, true, (126739/1000000)⟩, ⟨569, true, (40497/200000)⟩, ⟨368, true, (25597/200000)⟩, ⟨346, true, (69681/250000)⟩, ⟨126, true, (22987/200000)⟩, ⟨236, true, (68661/500000)⟩, ⟨356, false, (201941/500000)⟩] ++ kept54
theorem checked54 : replayWithCorners facts clauses kept54 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [60, 55, 72, 73, 84, 50, 1], ⟨67, true, (25237/200000)⟩⟩, ⟨.polynomial 112, [10, 85, 5], ⟨34, true, (239367/500000)⟩⟩, ⟨.polynomial 25, [11, 3, 76], ⟨13, true, (326749/1000000)⟩⟩, ⟨.polynomial 26, [4, 85, 52], ⟨18, true, (78989/200000)⟩⟩, ⟨.polynomial 27, [10, 9, 78], ⟨123, true, (345257/1000000)⟩⟩, ⟨.polynomial 62, [11, 84, 51], ⟨239, true, (209093/500000)⟩⟩, ⟨.polynomial 125, [54, 11, 51], ⟨124, true, (25241/40000)⟩⟩, ⟨.polynomial 115, [87, 86, 9], ⟨259, true, (77697/200000)⟩⟩]
def state55 : List Endpoint := [⟨259, true, (77697/200000)⟩, ⟨124, true, (25241/40000)⟩, ⟨239, true, (209093/500000)⟩, ⟨123, true, (345257/1000000)⟩, ⟨18, true, (78989/200000)⟩, ⟨13, true, (326749/1000000)⟩, ⟨34, true, (239367/500000)⟩, ⟨67, true, (25237/200000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨259, true, (77697/200000)⟩, ⟨124, true, (25241/40000)⟩, ⟨239, true, (209093/500000)⟩, ⟨123, true, (345257/1000000)⟩, ⟨18, true, (78989/200000)⟩, ⟨13, true, (326749/1000000)⟩, ⟨34, true, (239367/500000)⟩, ⟨67, true, (25237/200000)⟩, ⟨17, true, (116147/500000)⟩, ⟨368, true, (25597/200000)⟩, ⟨346, true, (69681/250000)⟩, ⟨356, false, (201941/500000)⟩, ⟨456, false, (6833/15625)⟩, ⟨478, true, (22067/200000)⟩, ⟨137, false, (233057/500000)⟩, ⟨347, true, (191887/1000000)⟩, ⟨257, false, (131387/500000)⟩, ⟨456, true, (40829/100000)⟩, ⟨135, false, (315069/500000)⟩, ⟨134, false, (121599/200000)⟩, ⟨28, true, (46943/250000)⟩, ⟨458, true, (129893/1000000)⟩, ⟨145, true, (78401/200000)⟩, ⟨469, false, (508891/1000000)⟩, ⟨235, false, (585283/1000000)⟩, ⟨568, false, (510137/1000000)⟩, ⟨58, true, (729043/1000000)⟩, ⟨48, true, (426381/1000000)⟩, ⟨57, false, (298819/1000000)⟩, ⟨45, true, (264379/500000)⟩, ⟨35, false, (752229/1000000)⟩, ⟨468, false, (359617/1000000)⟩, ⟨234, true, (207823/1000000)⟩, ⟨47, true, (182941/1000000)⟩, ⟨268, true, (88273/500000)⟩, ⟨246, true, (225569/1000000)⟩, ⟨56, true, (57369/250000)⟩, ⟨149, true, (14283/62500)⟩, ⟨15, true, (5059/31250)⟩, ⟨157, true, (41201/200000)⟩, ⟨59, true, (155111/1000000)⟩, ⟨358, true, (20683/100000)⟩, ⟨249, false, (41373/50000)⟩, ⟨245, false, (3177056343/5000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨159, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 15, 18, 19, 20, 21, 22, 24, 26, 27, 28, 29, 30, 34, 37, 39, 40, 41, 42, 43, 45, 48, 51, 52, 55, 56, 58, 59, 60, 63, 64, 66, 71, 72, 73, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 0, [15, 52, 50], ⟨345, true, (377887/1000000)⟩⟩, ⟨.polynomial 126, [30, 5, 28, 39, 46], ⟨14, true, (83429/250000)⟩⟩, ⟨.polynomial 127, [28, 61, 42, 6, 46], ⟨15, true, (84313/500000)⟩⟩, ⟨.polynomial 128, [35, 58, 5, 38, 45], ⟨236, true, (34339/250000)⟩⟩, ⟨.polynomial 63, [10, 57, 9, 3, 23], ⟨35, true, (6479/10000)⟩⟩, ⟨.polynomial 30, [37, 58, 8, 4, 24], ⟨235, true, (203843/500000)⟩⟩, ⟨.polynomial 129, [9, 47, 63, 59, 30], ⟨138, true, (52943/250000)⟩⟩, ⟨.polynomial 32, [6, 0, 61, 60, 26], ⟨358, true, (218033/1000000)⟩⟩]
def state56 : List Endpoint := [⟨358, true, (218033/1000000)⟩, ⟨138, true, (52943/250000)⟩, ⟨235, true, (203843/500000)⟩, ⟨35, true, (6479/10000)⟩, ⟨236, true, (34339/250000)⟩, ⟨15, true, (84313/500000)⟩, ⟨14, true, (83429/250000)⟩, ⟨345, true, (377887/1000000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 95, [61, 17, 0, 59, 19], ⟨138, true, (11461/50000)⟩⟩, ⟨.polynomial 64, [15, 31, 7, 8, 56], ⟨134, true, (1706/3125)⟩⟩, ⟨.polynomial 64, [57, 29, 16, 32, 9], ⟨14, false, (428131/1000000)⟩⟩, ⟨.polynomial 96, [17, 61, 44, 10, 58], ⟨347, true, (9887/50000)⟩⟩, ⟨.polynomial 97, [10, 29, 72, 34, 59], ⟨146, true, (300489/1000000)⟩⟩, ⟨.polynomial 65, [11, 34, 40, 35, 60], ⟨148, true, (22889/62500)⟩⟩, ⟨.polynomial 33, [57, 33, 46, 36, 13], ⟨124, false, (201687/250000)⟩⟩, ⟨.polynomial 66, [47, 1, 16, 69, 34], ⟨248, true, (27713/125000)⟩⟩]
def state57 : List Endpoint := [⟨248, true, (27713/125000)⟩, ⟨124, false, (201687/250000)⟩, ⟨148, true, (22889/62500)⟩, ⟨146, true, (300489/1000000)⟩, ⟨347, true, (9887/50000)⟩, ⟨14, false, (428131/1000000)⟩, ⟨134, true, (1706/3125)⟩, ⟨138, true, (11461/50000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 69, [13, 33, 52, 38, 63], ⟨156, true, (34537/125000)⟩⟩, ⟨.polynomial 70, [14, 38, 43, 39, 64], ⟨158, true, (535339/1000000)⟩⟩, ⟨.polynomial 130, [12, 35, 74, 17, 61], ⟨356, true, (317271/1000000)⟩⟩, ⟨.polynomial 131, [62, 44, 75, 40, 36], ⟨258, false, (764327/1000000)⟩⟩, ⟨.polynomial 98, [81, 57, 79, 21, 9], ⟨129, true, (93357/500000)⟩⟩, ⟨.polynomial 35, [26, 43, 18, 11, 39], ⟨14, true, (349357/1000000)⟩⟩, ⟨.polynomial 35, [11, 40, 27, 44, 12], ⟨15, false, (8111/31250)⟩⟩, ⟨.polynomial 8, [28, 71, 82, 76, 0], ⟨139, true, (319493/1000000)⟩⟩]
def state58 : List Endpoint := [⟨139, true, (319493/1000000)⟩, ⟨15, false, (8111/31250)⟩, ⟨14, true, (349357/1000000)⟩, ⟨129, true, (93357/500000)⟩, ⟨258, false, (764327/1000000)⟩, ⟨356, true, (317271/1000000)⟩, ⟨158, true, (535339/1000000)⟩, ⟨156, true, (34537/125000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 37, [14, 72, 0, 46, 42], ⟨149, true, (11173/40000)⟩⟩, ⟨.polynomial 132, [76, 7, 16, 8, 43], ⟨168, true, (89757/500000)⟩⟩, ⟨.polynomial 133, [86, 60, 84, 61, 57], ⟨26, true, (10399/100000)⟩⟩, ⟨.polynomial 100, [63, 36, 85, 8, 52], ⟨36, true, (115411/1000000)⟩⟩, ⟨.polynomial 134, [64, 2, 86, 11, 53], ⟨16, true, (131121/1000000)⟩⟩, ⟨.polynomial 73, [49, 21, 55, 86, 9], ⟨38, true, (14227/100000)⟩⟩, ⟨.polynomial 40, [29, 1, 52, 2, 83, 90, 49], ⟨56, true, (242317/1000000)⟩⟩, ⟨.polynomial 41, [50, 76, 30, 35, 53, 1, 84], ⟨48, false, (533191/1000000)⟩⟩]
def state59 : List Endpoint := [⟨48, false, (533191/1000000)⟩, ⟨56, true, (242317/1000000)⟩, ⟨38, true, (14227/100000)⟩, ⟨16, true, (131121/1000000)⟩, ⟨36, true, (115411/1000000)⟩, ⟨26, true, (10399/100000)⟩, ⟨168, true, (89757/500000)⟩, ⟨149, true, (11173/40000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def kept60 : List Endpoint := [⟨48, false, (533191/1000000)⟩, ⟨56, true, (242317/1000000)⟩, ⟨38, true, (14227/100000)⟩, ⟨36, true, (115411/1000000)⟩, ⟨26, true, (10399/100000)⟩, ⟨149, true, (11173/40000)⟩, ⟨139, true, (319493/1000000)⟩, ⟨14, true, (349357/1000000)⟩, ⟨129, true, (93357/500000)⟩, ⟨356, true, (317271/1000000)⟩, ⟨248, true, (27713/125000)⟩, ⟨124, false, (201687/250000)⟩, ⟨146, true, (300489/1000000)⟩, ⟨347, true, (9887/50000)⟩, ⟨134, true, (1706/3125)⟩, ⟨138, true, (11461/50000)⟩, ⟨358, true, (218033/1000000)⟩, ⟨35, true, (6479/10000)⟩, ⟨236, true, (34339/250000)⟩, ⟨15, true, (84313/500000)⟩, ⟨345, true, (377887/1000000)⟩, ⟨259, true, (77697/200000)⟩, ⟨239, true, (209093/500000)⟩, ⟨18, true, (78989/200000)⟩, ⟨34, true, (239367/500000)⟩, ⟨67, true, (25237/200000)⟩, ⟨17, true, (116147/500000)⟩, ⟨368, true, (25597/200000)⟩, ⟨346, true, (69681/250000)⟩, ⟨356, false, (201941/500000)⟩, ⟨456, false, (6833/15625)⟩, ⟨478, true, (22067/200000)⟩, ⟨137, false, (233057/500000)⟩, ⟨257, false, (131387/500000)⟩, ⟨456, true, (40829/100000)⟩, ⟨135, false, (315069/500000)⟩, ⟨134, false, (121599/200000)⟩, ⟨145, true, (78401/200000)⟩, ⟨469, false, (508891/1000000)⟩, ⟨568, false, (510137/1000000)⟩, ⟨48, true, (426381/1000000)⟩, ⟨57, false, (298819/1000000)⟩, ⟨45, true, (264379/500000)⟩, ⟨35, false, (752229/1000000)⟩, ⟨234, true, (207823/1000000)⟩, ⟨246, true, (225569/1000000)⟩, ⟨157, true, (41201/200000)⟩, ⟨49, false, (15894038429/25000000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked60 : references state59 [0, 1, 2, 4, 5, 7, 8, 10, 11, 13, 16, 17, 19, 20, 22, 23, 24, 27, 28, 29, 31, 32, 34, 36, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 54, 55, 57, 59, 60, 61, 62, 64, 67, 71, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92] = some kept60 := by decide +kernel

def steps60 : List Step := [⟨.polynomial 41, [20, 23, 37, 2, 53, 40, 36], ⟨58, true, (73337/100000)⟩⟩, ⟨.polynomial 78, [8, 56, 6, 5, 60, 46, 48], ⟨126, true, (129789/1000000)⟩⟩, ⟨.polynomial 43, [22, 0, 39, 20, 16, 58, 37], ⟨246, true, (243851/1000000)⟩⟩, ⟨.polynomial 79, [23, 11, 40, 25, 17, 24, 38], ⟨249, true, (141737/200000)⟩⟩, ⟨.polynomial 135, [64, 20, 62, 24, 44, 13, 47], ⟨468, true, (253511/1000000)⟩⟩, ⟨.polynomial 119, [6, 20, 63, 58, 4, 56, 44], ⟨13, true, (345563/1000000)⟩⟩, ⟨.polynomial 136, [3, 12, 61, 20, 2, 57, 44], ⟨123, true, (191187/500000)⟩⟩, ⟨.polynomial 137, [49, 58, 44, 10, 26, 35, 36], ⟨14, true, (175071/500000)⟩⟩]
def state60 : List Endpoint := [⟨14, true, (175071/500000)⟩, ⟨123, true, (191187/500000)⟩, ⟨13, true, (345563/1000000)⟩, ⟨468, true, (253511/1000000)⟩, ⟨249, true, (141737/200000)⟩, ⟨246, true, (243851/1000000)⟩, ⟨126, true, (129789/1000000)⟩, ⟨58, true, (73337/100000)⟩] ++ kept60
theorem checked60 : replayWithCorners facts clauses kept60 steps60 = some state60 := by
  decide +kernel

def steps61 : List Step := [⟨.polynomial 44, [56, 40, 27, 21, 0, 60, 45], ⟨37, false, (515291/1000000)⟩⟩, ⟨.polynomial 138, [65, 14, 64, 46, 30, 21, 20], ⟨569, true, (27761/125000)⟩⟩, ⟨.polynomial 82, [63, 70, 29, 38, 4, 44, 53], ⟨146, true, (63977/200000)⟩⟩, ⟨.polynomial 45, [28, 60, 30, 24, 5, 61, 46], ⟨47, true, (199537/1000000)⟩⟩, ⟨.polynomial 139, [4, 2, 17, 13, 71, 46, 59], ⟨156, true, (144251/500000)⟩⟩, ⟨.polynomial 140, [57, 0, 27, 69, 6, 47, 42], ⟨124, true, (330353/500000)⟩⟩, ⟨.polynomial 140, [58, 1, 28, 70, 7, 48, 25], ⟨356, true, (330769/1000000)⟩⟩, ⟨.polynomial 47, [39, 61, 7, 67, 9, 65, 51], ⟨57, true, (16789/62500)⟩⟩]
def state61 : List Endpoint := [⟨57, true, (16789/62500)⟩, ⟨356, true, (330769/1000000)⟩, ⟨124, true, (330353/500000)⟩, ⟨156, true, (144251/500000)⟩, ⟨47, true, (199537/1000000)⟩, ⟨146, true, (63977/200000)⟩, ⟨569, true, (27761/125000)⟩, ⟨37, false, (515291/1000000)⟩] ++ state60
theorem checked61 : replayWithCorners facts clauses state60 steps61 = some state61 := by
  decide +kernel

def kept62 : List Endpoint := [⟨57, true, (16789/62500)⟩, ⟨356, true, (330769/1000000)⟩, ⟨124, true, (330353/500000)⟩, ⟨47, true, (199537/1000000)⟩, ⟨146, true, (63977/200000)⟩, ⟨37, false, (515291/1000000)⟩, ⟨123, true, (191187/500000)⟩, ⟨13, true, (345563/1000000)⟩, ⟨468, true, (253511/1000000)⟩, ⟨126, true, (129789/1000000)⟩, ⟨48, false, (533191/1000000)⟩, ⟨56, true, (242317/1000000)⟩, ⟨36, true, (115411/1000000)⟩, ⟨248, true, (27713/125000)⟩, ⟨347, true, (9887/50000)⟩, ⟨35, true, (6479/10000)⟩, ⟨345, true, (377887/1000000)⟩, ⟨34, true, (239367/500000)⟩, ⟨67, true, (25237/200000)⟩, ⟨17, true, (116147/500000)⟩, ⟨368, true, (25597/200000)⟩, ⟨456, false, (6833/15625)⟩, ⟨478, true, (22067/200000)⟩, ⟨137, false, (233057/500000)⟩, ⟨257, false, (131387/500000)⟩, ⟨134, false, (121599/200000)⟩, ⟨145, true, (78401/200000)⟩, ⟨568, false, (510137/1000000)⟩, ⟨57, false, (298819/1000000)⟩, ⟨157, true, (41201/200000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked62 : references state61 [0, 1, 2, 4, 5, 7, 9, 10, 11, 14, 16, 17, 19, 26, 29, 33, 36, 40, 41, 42, 43, 46, 47, 48, 49, 52, 53, 55, 57, 62, 64, 65, 66, 67, 68, 69, 70, 73, 74, 76] = some kept62 := by decide +kernel

def steps62 : List Step := [⟨.polynomial 48, [25, 24, 2, 34, 6, 32, 29], ⟨234, false, (38081/125000)⟩⟩, ⟨.polynomial 84, [37, 10, 14, 34, 38, 5, 0], ⟨168, true, (204951/1000000)⟩⟩, ⟨.polynomial 85, [32, 25, 19, 31, 17, 33, 18], ⟨17, false, (288519/1000000)⟩⟩, ⟨.polynomial 85, [20, 32, 19, 22, 18, 34, 33], ⟨137, true, (107287/250000)⟩⟩, ⟨.polynomial 51, [29, 31, 20, 2, 30, 24, 39], ⟨468, false, (323129/1000000)⟩⟩, ⟨.polynomial 51, [21, 3, 31, 25, 40, 13, 30], ⟨568, true, (445451/1000000)⟩⟩, ⟨.polynomial 88, [11, 34, 40], ⟨35, false, (72111/100000)⟩⟩, ⟨.polynomial 141, [12, 4, 3], ⟨13, false, (187331/500000)⟩⟩]
def state62 : List Endpoint := [⟨13, false, (187331/500000)⟩, ⟨35, false, (72111/100000)⟩, ⟨568, true, (445451/1000000)⟩, ⟨468, false, (323129/1000000)⟩, ⟨137, true, (107287/250000)⟩, ⟨17, false, (288519/1000000)⟩, ⟨168, true, (204951/1000000)⟩, ⟨234, false, (38081/125000)⟩] ++ kept62
theorem checked62 : replayWithCorners facts clauses kept62 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 141, [15, 13, 4], ⟨17, true, (12971/50000)⟩⟩, ⟨.polynomial 141, [16, 6, 5], ⟨37, true, (30387/62500)⟩⟩, ⟨.polynomial 55, [13, 10, 42], ⟨45, true, (561161/1000000)⟩⟩, ⟨.polynomial 55, [41, 14, 43], ⟨57, false, (282223/1000000)⟩⟩, ⟨.polynomial 14, [51, 50, 20], ⟨48, true, (439511/1000000)⟩⟩, ⟨.polynomial 17, [27, 47, 45], ⟨345, true, (19187/50000)⟩⟩, ⟨.polynomial 142, [35, 9, 8], ⟨458, false, (31499/100000)⟩⟩, ⟨.polynomial 143, [6, 3], ⟨15, true, (187851/1000000)⟩⟩]
def state63 : List Endpoint := [⟨15, true, (187851/1000000)⟩, ⟨458, false, (31499/100000)⟩, ⟨345, true, (19187/50000)⟩, ⟨48, true, (439511/1000000)⟩, ⟨57, false, (282223/1000000)⟩, ⟨45, true, (561161/1000000)⟩, ⟨37, true, (30387/62500)⟩, ⟨17, true, (12971/50000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def kept64 : List Endpoint := [⟨15, true, (187851/1000000)⟩, ⟨458, false, (31499/100000)⟩, ⟨345, true, (19187/50000)⟩, ⟨48, true, (439511/1000000)⟩, ⟨45, true, (561161/1000000)⟩, ⟨37, true, (30387/62500)⟩, ⟨13, false, (187331/500000)⟩, ⟨35, false, (72111/100000)⟩, ⟨137, true, (107287/250000)⟩, ⟨356, true, (330769/1000000)⟩, ⟨37, false, (515291/1000000)⟩, ⟨13, true, (345563/1000000)⟩, ⟨48, false, (533191/1000000)⟩, ⟨56, true, (242317/1000000)⟩, ⟨36, true, (115411/1000000)⟩, ⟨67, true, (25237/200000)⟩, ⟨478, true, (22067/200000)⟩, ⟨145, true, (78401/200000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨136, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked64 : references state63 [0, 1, 2, 3, 5, 6, 8, 9, 12, 17, 21, 23, 26, 27, 28, 34, 38, 42, 46, 49, 52, 54, 55] = some kept64 := by decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 0,1, true⟩, [7, 9, 13, 14, 11, 0], ⟨16, true, (29237/200000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 3,7, false⟩, [7, 20, 0, 15, 6, 9], ⟨367, true, (252879/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,5, false⟩, [8, 21, 1, 16, 6, 4, 19], ⟨456, true, (215163/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 4,8, true⟩, [13, 1, 18, 17, 6, 23, 19], ⟨468, true, (66733/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 4,5, true⟩, [16, 0, 25, 26, 22, 5], ⟨456, false, (1073/2500)⟩⟩]
def state64 : List Endpoint := [⟨456, false, (1073/2500)⟩, ⟨468, true, (66733/250000)⟩, ⟨456, true, (215163/500000)⟩, ⟨367, true, (252879/1000000)⟩, ⟨16, true, (29237/200000)⟩] ++ kept64
theorem checked64 : replayWithCorners facts clauses kept64 steps64 = some state64 := by
  decide +kernel

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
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
  have hstate9 := replayWithCorners_sound hs hx hr hstate8 checked9
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
  have hstate11 := replayWithCorners_sound hs hx hr hstate10 checked11
  have hstate12 := replayWithCorners_sound hs hx hr hstate11 checked12
  have hstate13 := replayWithCorners_sound hs hx hr hstate12 checked13
  have hkept14 := retain_endpoints hstate13 retainChecked14
  have hstate14 := replayWithCorners_sound hs hx hr hkept14 checked14
  have hstate15 := replayWithCorners_sound hs hx hr hstate14 checked15
  have hstate16 := replayWithCorners_sound hs hx hr hstate15 checked16
  have hstate17 := replayWithCorners_sound hs hx hr hstate16 checked17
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
  have hstate30 := replayWithCorners_sound hs hx hr hstate29 checked30
  have hkept31 := retain_endpoints hstate30 retainChecked31
  have hstate31 := replayWithCorners_sound hs hx hr hkept31 checked31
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
  have hkept42 := retain_endpoints hstate41 retainChecked42
  have hstate42 := replayWithCorners_sound hs hx hr hkept42 checked42
  have hstate43 := replayWithCorners_sound hs hx hr hstate42 checked43
  have hstate44 := replayWithCorners_sound hs hx hr hstate43 checked44
  have hstate45 := replayWithCorners_sound hs hx hr hstate44 checked45
  have hstate46 := replayWithCorners_sound hs hx hr hstate45 checked46
  have hkept47 := retain_endpoints hstate46 retainChecked47
  have hstate47 := replayWithCorners_sound hs hx hr hkept47 checked47
  have hstate48 := replayWithCorners_sound hs hx hr hstate47 checked48
  have hstate49 := replayWithCorners_sound hs hx hr hstate48 checked49
  have hkept50 := retain_endpoints hstate49 retainChecked50
  have hstate50 := replayWithCorners_sound hs hx hr hkept50 checked50
  have hstate51 := replayWithCorners_sound hs hx hr hstate50 checked51
  have hstate52 := replayWithCorners_sound hs hx hr hstate51 checked52
  have hstate53 := replayWithCorners_sound hs hx hr hstate52 checked53
  have hkept54 := retain_endpoints hstate53 retainChecked54
  have hstate54 := replayWithCorners_sound hs hx hr hkept54 checked54
  have hstate55 := replayWithCorners_sound hs hx hr hstate54 checked55
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hkept60 := retain_endpoints hstate59 retainChecked60
  have hstate60 := replayWithCorners_sound hs hx hr hkept60 checked60
  have hstate61 := replayWithCorners_sound hs hx hr hstate60 checked61
  have hkept62 := retain_endpoints hstate61 retainChecked62
  have hstate62 := replayWithCorners_sound hs hx hr hkept62 checked62
  have hstate63 := replayWithCorners_sound hs hx hr hstate62 checked63
  have hkept64 := retain_endpoints hstate63 retainChecked64
  have hstate64 := replayWithCorners_sound hs hx hr hkept64 checked64
  exact false_of_endpoints (index := areaIndex (4,5,6))
    (l := 2) (u := 0) (low := (215163/500000)) (high := (1073/2500))
    hstate64 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds false (Bracket.eval W (3,5,7))) : False := by
  have hbox := BoundsRmpmmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmmpm
