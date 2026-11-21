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

/-! The scalar contradiction of the AB/EF route Rmpmmppp. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmmppp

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

def facts : List SFact := [Bracket.fact (2,5,6) true, Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (7,8,9) false, Bracket.fact (7,8,5) true, Bracket.fact (7,3,9) false, Bracket.fact (7,0,4) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (1,6,8) true, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,6,9) false, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (4,7,9) true] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (4,7,9) true :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) true hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩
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
  let tb20 := (Bracket.fact (7,8,9) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (7,3,9) false) :: (Bracket.fact (7,0,4) true) :: tb16
  have ht20 : AllHold (SFact.Holds W) tb20 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨4, .hull 4, .central true, .hull 3, false, true⟩, ⟨6, .central true, .hull 4, .hull 6, false, false⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨6, .central true, .hull 5, .hull 6, false, false⟩]) ht16 (by rfl)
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

def seeds : List Endpoint := [⟨589, false, (1180799727/1953125000)⟩, ⟨158, false, (1218485353/1562500000)⟩, ⟨459, false, (90845128647/250000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨139, false, (309065478599/500000000000)⟩, ⟨359, false, (168801/250000)⟩, ⟨135, false, (13246/15625)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨125, false, (197379307153/250000000000)⟩, ⟨249, false, (41373/50000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨59, false, (111888223641/250000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨56, false, (88000818093/250000000000)⟩, ⟨15, false, (217413221/488281250)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨39, false, (734533762457/1000000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨34, false, (2220585827/3125000000)⟩, ⟨179, true, (93/1000)⟩, ⟨169, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨158, true, (366423393733/1000000000000)⟩, ⟨156, true, (95961092813/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (279/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨145, true, (279/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨349, true, (296366907577/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨346, true, (109828093643/500000000000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨345, true, (2379/15625)⟩, ⟨279, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5479118621/12500000000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨245, true, (279/1000)⟩, ⟨239, true, (279/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨89, true, (292775419441/1000000000000)⟩, ⟨69, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨59, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨14, true, (179927/1000000)⟩, ⟨45, true, (904414173/3125000000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨29, true, (28874569/195312500)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (7589674003/25000000000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (5,8,9) false (1180799727/1953125000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 8 9 false
              [(-1,[10, 13]), (1,[10]), (1,[4, 13]), (1,[11, 12]), (-1,[4, 11]), (-1,[12])] ((1180799727/1953125000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (5,1,8) true (1218485353/1562500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 1 8 true
              [(-1,[4, 11]), (-1,[5, 10]), (1,[4, 5]), (1,[10])] ((1218485353/1562500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (90845128647/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((90845128647/250000000000))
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
    cap_seed hs (3,5,9) true (168801/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 3 5 9 true
              [(1,[4, 13]), (-1,[2, 13]), (-1,[12]), (1,[2])] ((168801/250000))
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
    cap_seed hs (0,5,9) true (111888223641/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 9 true
              [(1,[4, 13]), (-1,[0, 4]), (-1,[12]), (1,[0, 12])] ((111888223641/250000000000))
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
    cap_seed hs (0,5,6) false (88000818093/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 5 6 false
              [(-1,[4, 7]), (1,[0, 4]), (1,[6]), (-1,[0, 6])] ((88000818093/250000000000))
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
    cap_seed hs (0,4,8) false (610813/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((610813/1000000))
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
    cost_seed p.domain hs (1,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (5,1,8) true (366423393733/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 1 8 false
              [(1,[4, 11]), (1,[5, 10]), (-1,[4, 5]), (-1,[10])] ((-366423393733/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (5,1,6) true (95961092813/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 5 1 6 false
              [(1,[4, 7]), (1,[5, 6]), (-1,[4, 5]), (-1,[6])] ((-95961092813/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (4,7,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,1,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,9) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,6) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,5,1) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    cost_seed p.domain hs (2,7,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,1,9) false (18304565629/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 1 9 true
              [(-1,[1, 13]), (-1,[5, 12]), (1,[1, 5])] ((-18304565629/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
    floor_seed hs (2,4,1) true (150817046687/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-150817046687/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,8,9) true (292775419441/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 8 9 false
              [(-1,[10, 13]), (1,[0, 10]), (1,[11, 12]), (-1,[0, 12])] ((-292775419441/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,5,8) false [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,8) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,4,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,4,1) true (179927/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 0 4 1 false
              [(-1,[5]), (1,[0])] ((-179927/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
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
def rel : Relation := Relation.fan (4,5,9) 7
def clause : Clause := [[(1,[459]), (-1,[457]), (-1,[579]), (-1,[479])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C7

namespace C8
def rel : Relation := Relation.plucker ⟨4,3,5,1,7⟩
def clause : Clause := [[(-1,[345, 147]), (-1,[134, 457]), (1,[347, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,5,1,9⟩
def clause : Clause := [[(-1,[345, 149]), (-1,[134, 459]), (1,[349, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,0,3,4,9⟩
def clause : Clause := [[(-1,[35, 459]), (1,[45, 359]), (-1,[59, 345])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨5,0,3,7,8⟩
def clause : Clause := [[(1,[35, 578]), (-1,[57, 358]), (-1,[58, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨5,0,4,1,9⟩
def clause : Clause := [[(-1,[45, 159]), (-1,[15, 459]), (1,[59, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨5,0,4,8,9⟩
def clause : Clause := [[(1,[45, 589]), (-1,[58, 459]), (-1,[59, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨5,0,1,8,9⟩
def clause : Clause := [[(-1,[15, 589]), (-1,[58, 159]), (1,[59, 158])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C16

namespace C17
def rel : Relation := Relation.plucker ⟨5,2,3,7,9⟩
def clause : Clause := [[(1,[235, 579]), (-1,[257, 359]), (-1,[259, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C17

namespace C18
def rel : Relation := Relation.plucker ⟨5,2,4,1,9⟩
def clause : Clause := [[(-1,[245, 159]), (-1,[125, 459]), (1,[259, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C18

namespace C19
def rel : Relation := Relation.plucker ⟨5,4,1,7,9⟩
def clause : Clause := [[(1,[145, 579]), (-1,[457, 159]), (-1,[459, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.plucker ⟨1,2,3,4,6⟩
def clause : Clause := [[(1,[123, 146]), (-1,[124, 136]), (-1,[126, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.plucker ⟨1,2,4,5,9⟩
def clause : Clause := [[(-1,[124, 159]), (1,[125, 149]), (-1,[129, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.plucker ⟨7,2,4,5,9⟩
def clause : Clause := [[(1,[247, 579]), (-1,[257, 479]), (-1,[279, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.plucker ⟨7,4,5,1,9⟩
def clause : Clause := [[(-1,[457, 179]), (1,[147, 579]), (-1,[479, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.plucker ⟨8,0,2,3,5⟩
def clause : Clause := [[(-1,[28, 358]), (1,[38, 258]), (-1,[58, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.plucker ⟨9,0,5,1,8⟩
def clause : Clause := [[(1,[59, 189]), (-1,[19, 589]), (-1,[89, 159])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 0 5 3 1 6 8
def clause : Clause := [[(-1,[136, 58]), (1,[168, 35]), (-1,[368, 15]), (-1,[138, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 0 1 4 5 7 9
def clause : Clause := [[(-1,[457, 19]), (-1,[579, 14]), (-1,[479, 15]), (1,[459, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 0 6 4 5 1 8
def clause : Clause := [[(-1,[145, 68]), (-1,[158, 46]), (1,[148, 56]), (-1,[458, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 0 6 4 5 8 9
def clause : Clause := [[(-1,[458, 69]), (-1,[589, 46]), (1,[489, 56]), (-1,[459, 68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.six 3 1 0 2 6 9
def clause : Clause := [[(-1,[26, 139]), (-1,[269, 13]), (1,[69, 123]), (-1,[29, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C33

namespace C34
def rel : Relation := Relation.six 3 1 0 5 6 8
def clause : Clause := [[(-1,[56, 138]), (1,[568, 13]), (-1,[68, 135]), (-1,[58, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C34

namespace C35
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C35

namespace C36
def rel : Relation := Relation.six 3 1 4 5 6 9
def clause : Clause := [[(-1,[456, 139]), (-1,[569, 134]), (1,[469, 135]), (-1,[459, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C36

namespace C37
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C37

namespace C38
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C38

namespace C39
def rel : Relation := Relation.six 4 6 0 3 5 1
def clause : Clause := [[(1,[35, 146]), (-1,[135, 46]), (-1,[15, 346]), (-1,[13, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.six 4 7 0 5 8 9
def clause : Clause := [[(-1,[58, 479]), (1,[589, 47]), (-1,[89, 457]), (-1,[59, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.six 4 9 5 6 7 8
def clause : Clause := [[(-1,[567, 489]), (1,[678, 459]), (-1,[578, 469]), (-1,[568, 479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C41

namespace C42
def rel : Relation := Relation.six 5 1 3 4 7 9
def clause : Clause := [[(-1,[347, 159]), (-1,[479, 135]), (1,[379, 145]), (-1,[349, 157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C42

namespace C43
def rel : Relation := Relation.six 5 7 3 1 6 9
def clause : Clause := [[(-1,[136, 579]), (-1,[169, 357]), (1,[369, 157]), (-1,[139, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C43

namespace C44
def rel : Relation := Relation.six 1 7 0 4 5 8
def clause : Clause := [[(1,[45, 178]), (-1,[458, 17]), (-1,[58, 147]), (-1,[48, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C44

namespace C45
def rel : Relation := Relation.six 6 9 0 3 5 8
def clause : Clause := [[(1,[35, 689]), (-1,[358, 69]), (-1,[58, 369]), (-1,[38, 569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.six 7 9 0 4 5 8
def clause : Clause := [[(1,[45, 789]), (-1,[458, 79]), (-1,[58, 479]), (-1,[48, 579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C47

namespace C48
def rel : Relation := Relation.six 7 9 3 4 5 1
def clause : Clause := [[(-1,[345, 179]), (1,[145, 379]), (-1,[135, 479]), (-1,[134, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C48

namespace C49
def rel : Relation := Relation.six 7 9 4 5 1 6
def clause : Clause := [[(1,[145, 679]), (-1,[156, 479]), (-1,[146, 579]), (-1,[456, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C49

namespace C50
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C50

namespace C51
def rel : Relation := Relation.affine (0,3,6,9)
def clause : Clause := [[(-1,[36]), (-1,[69]), (1,[39]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C51

namespace C52
def rel : Relation := Relation.affine (0,4,5,7)
def clause : Clause := [[(1,[45]), (-1,[57]), (-1,[47]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.affine (0,4,6,8)
def clause : Clause := [[(-1,[46]), (-1,[68]), (1,[48]), (-1,[468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.affine (0,1,6,8)
def clause : Clause := [[(-1,[16]), (-1,[68]), (1,[18]), (-1,[168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.affine (0,6,8,9)
def clause : Clause := [[(-1,[68]), (1,[89]), (-1,[69]), (-1,[689])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C55

namespace C56
def rel : Relation := Relation.affine (2,3,5,7)
def clause : Clause := [[(1,[235]), (-1,[257]), (-1,[237]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C56

namespace C57
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C57

namespace C58
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C58

namespace C59
def rel : Relation := Relation.affine (2,6,7,9)
def clause : Clause := [[(-1,[267]), (1,[279]), (-1,[269]), (-1,[679])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C59

namespace C60
def rel : Relation := Relation.affine (3,5,6,7)
def clause : Clause := [[(1,[356]), (-1,[367]), (-1,[357]), (-1,[567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C60

namespace C61
def rel : Relation := Relation.affine (3,5,7,9)
def clause : Clause := [[(-1,[357]), (-1,[379]), (1,[359]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(-1,[457]), (-1,[479]), (1,[459]), (-1,[579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.affine (5,1,7,8)
def clause : Clause := [[(-1,[157]), (-1,[578]), (1,[158]), (-1,[178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.affine (5,6,7,8)
def clause : Clause := [[(-1,[567]), (-1,[578]), (1,[568]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.affine (5,7,8,9)
def clause : Clause := [[(-1,[578]), (1,[589]), (-1,[579]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.supportPent (6,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C67

namespace C68
def rel : Relation := Relation.supportPent (3,6,1,9,5) false
def clause : Clause := [(rel.index facts true).getD []]
end C68

namespace C69
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C69

namespace C70
def terms : SignedPoly := earSupportTerms (5,9,1,0,3) true (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C70

namespace C71
def terms : SignedPoly := earSupportTerms (4,0,1,9,5) false (16641/15625)
def clause : Clause := [(terms.index facts).getD []]
end C71

namespace C72
def terms : SignedPoly := earSupportTerms (8,0,1,9,5) false (20164/15625)
def clause : Clause := [(terms.index facts).getD []]
end C72

namespace C73
def terms : SignedPoly := [((-10137/20000),[]), (1,[(3,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C73

namespace C74
def terms : SignedPoly := [((-10137/20000),[]), (1,[(8,5,0)]), (-1,[(5,6,7)]), (-1,[(0,6,7)])]
def clause : Clause := [(terms.index facts).getD []]
end C74

namespace C75
def rel : Relation := Relation.fan (0,3,1) 6
def clause : Clause := [[(1,[13]), (-1,[36]), (-1,[136]), (-1,[16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.fan (0,4,5) 7
def clause : Clause := [[(1,[45]), (-1,[47]), (-1,[457]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.fan (0,4,8) 6
def clause : Clause := [[(1,[48]), (-1,[46]), (-1,[468]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C77

namespace C78
def rel : Relation := Relation.fan (0,1,8) 6
def clause : Clause := [[(1,[18]), (-1,[16]), (-1,[168]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C78

namespace C79
def rel : Relation := Relation.fan (0,7,8) 6
def clause : Clause := [[(1,[78]), (-1,[67]), (-1,[678]), (-1,[68])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,3,1) 6
def clause : Clause := [[(1,[123]), (-1,[236]), (-1,[136]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.fan (3,5,1) 7
def clause : Clause := [[(1,[135]), (-1,[357]), (-1,[157]), (-1,[137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (3,5,6) 7
def clause : Clause := [[(1,[356]), (-1,[357]), (-1,[567]), (-1,[367])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.fan (5,1,8) 7
def clause : Clause := [[(1,[158]), (-1,[157]), (-1,[178]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.plucker ⟨0,3,5,6,8⟩
def clause : Clause := [[(-1,[35, 68]), (1,[36, 58]), (-1,[38, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def rel : Relation := Relation.plucker ⟨0,4,5,1,8⟩
def clause : Clause := [[(-1,[45, 18]), (1,[14, 58]), (-1,[48, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C92

namespace C93
def rel : Relation := Relation.plucker ⟨0,5,6,7,8⟩
def clause : Clause := [[(1,[56, 78]), (-1,[57, 68]), (-1,[58, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨3,2,7,8,9⟩
def clause : Clause := [[(1,[237, 389]), (-1,[238, 379]), (-1,[239, 378])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.plucker ⟨3,4,5,1,8⟩
def clause : Clause := [[(-1,[345, 138]), (1,[134, 358]), (-1,[348, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.plucker ⟨4,0,5,7,9⟩
def clause : Clause := [[(-1,[45, 479]), (1,[47, 459]), (-1,[49, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.plucker ⟨4,5,1,7,9⟩
def clause : Clause := [[(-1,[145, 479]), (-1,[457, 149]), (1,[459, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.plucker ⟨1,0,5,8,9⟩
def clause : Clause := [[(1,[15, 189]), (-1,[18, 159]), (-1,[19, 158])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.plucker ⟨1,3,4,7,9⟩
def clause : Clause := [[(-1,[134, 179]), (1,[137, 149]), (-1,[139, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C100

namespace C101
def rel : Relation := Relation.plucker ⟨7,0,4,5,9⟩
def clause : Clause := [[(1,[47, 579]), (-1,[57, 479]), (-1,[79, 457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C101

namespace C102
def rel : Relation := Relation.plucker ⟨7,0,4,1,9⟩
def clause : Clause := [[(-1,[47, 179]), (-1,[17, 479]), (1,[79, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C102

namespace C103
def rel : Relation := Relation.plucker ⟨7,0,4,8,9⟩
def clause : Clause := [[(1,[47, 789]), (-1,[78, 479]), (-1,[79, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C103

namespace C104
def rel : Relation := Relation.plucker ⟨7,2,3,5,9⟩
def clause : Clause := [[(1,[237, 579]), (-1,[257, 379]), (-1,[279, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C104

namespace C105
def rel : Relation := Relation.plucker ⟨7,2,5,8,9⟩
def clause : Clause := [[(-1,[257, 789]), (1,[278, 579]), (-1,[279, 578])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C105

namespace C106
def rel : Relation := Relation.plucker ⟨7,3,4,1,9⟩
def clause : Clause := [[(-1,[347, 179]), (-1,[137, 479]), (1,[379, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C106

namespace C107
def rel : Relation := Relation.plucker ⟨7,4,5,6,9⟩
def clause : Clause := [[(-1,[457, 679]), (1,[467, 579]), (-1,[479, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C107

namespace C108
def rel : Relation := Relation.six 0 6 3 1 7 9
def clause : Clause := [[(1,[137, 69]), (-1,[179, 36]), (-1,[379, 16]), (-1,[139, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C108

namespace C109
def rel : Relation := Relation.six 0 8 2 4 5 6
def clause : Clause := [[(-1,[245, 68]), (-1,[456, 28]), (-1,[256, 48]), (1,[246, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C109

namespace C110
def rel : Relation := Relation.six 2 9 3 5 1 6
def clause : Clause := [[(-1,[135, 269]), (1,[156, 239]), (-1,[136, 259]), (-1,[356, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C110

namespace C111
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(-1,[46, 358]), (1,[468, 35]), (-1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C111

namespace C112
def rel : Relation := Relation.six 3 1 4 5 7 9
def clause : Clause := [[(-1,[457, 139]), (-1,[579, 134]), (-1,[479, 135]), (1,[459, 137])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C112

namespace C113
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C113

namespace C114
def rel : Relation := Relation.six 3 7 0 4 5 8
def clause : Clause := [[(-1,[45, 378]), (-1,[458, 37]), (1,[58, 347]), (-1,[48, 357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C114

namespace C115
def rel : Relation := Relation.six 4 6 0 5 8 9
def clause : Clause := [[(1,[58, 469]), (-1,[589, 46]), (-1,[89, 456]), (-1,[59, 468])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C115

namespace C116
def rel : Relation := Relation.six 4 7 0 5 1 8
def clause : Clause := [[(-1,[15, 478]), (1,[158, 47]), (-1,[18, 457]), (-1,[58, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C116

namespace C117
def rel : Relation := Relation.six 4 7 0 5 1 9
def clause : Clause := [[(-1,[15, 479]), (-1,[159, 47]), (-1,[19, 457]), (1,[59, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C117

namespace C118
def rel : Relation := Relation.six 4 7 5 1 6 9
def clause : Clause := [[(-1,[156, 479]), (-1,[169, 457]), (1,[569, 147]), (-1,[159, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C118

namespace C119
def rel : Relation := Relation.six 4 9 3 5 6 7
def clause : Clause := [[(-1,[356, 479]), (-1,[567, 349]), (1,[367, 459]), (-1,[357, 469])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C119

namespace C120
def rel : Relation := Relation.six 5 7 4 1 6 9
def clause : Clause := [[(-1,[146, 579]), (-1,[169, 457]), (1,[469, 157]), (-1,[149, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C120

namespace C121
def rel : Relation := Relation.six 5 7 1 6 8 9
def clause : Clause := [[(-1,[168, 579]), (1,[689, 157]), (-1,[189, 567]), (-1,[169, 578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C121

namespace C122
def rel : Relation := Relation.six 6 8 0 5 1 9
def clause : Clause := [[(1,[15, 689]), (-1,[159, 68]), (-1,[19, 568]), (-1,[59, 168])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C122

namespace C123
def rel : Relation := Relation.six 6 8 4 5 7 9
def clause : Clause := [[(-1,[457, 689]), (-1,[579, 468]), (-1,[479, 568]), (1,[459, 678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C123

namespace C124
def rel : Relation := Relation.six 7 9 0 4 5 1
def clause : Clause := [[(-1,[45, 179]), (1,[145, 79]), (-1,[15, 479]), (-1,[14, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C124

namespace C125
def rel : Relation := Relation.six 7 9 0 5 1 8
def clause : Clause := [[(-1,[15, 789]), (1,[158, 79]), (-1,[18, 579]), (-1,[58, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C125

namespace C126
def rel : Relation := Relation.affine (0,3,4,6)
def clause : Clause := [[(1,[34]), (-1,[46]), (-1,[36]), (-1,[346])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C126

namespace C127
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C127

namespace C128
def rel : Relation := Relation.affine (0,3,7,9)
def clause : Clause := [[(1,[37]), (1,[79]), (-1,[39]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C128

namespace C129
def rel : Relation := Relation.affine (0,7,8,9)
def clause : Clause := [[(1,[78]), (-1,[89]), (1,[79]), (-1,[789])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C129

namespace C130
def rel : Relation := Relation.affine (2,5,1,7)
def clause : Clause := [[(-1,[125]), (1,[127]), (-1,[257]), (1,[157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C130

namespace C131
def rel : Relation := Relation.affine (3,5,1,7)
def clause : Clause := [[(1,[135]), (-1,[137]), (-1,[357]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C131

namespace C132
def rel : Relation := Relation.supportPent (0,1,9,7,4) false
def clause : Clause := [(rel.index facts true).getD []]
end C132

namespace C133
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C133

namespace C134
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C134

namespace C135
def rel : Relation := Relation.fan (0,3,9) 6
def clause : Clause := [[(1,[39]), (-1,[36]), (-1,[369]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C135

namespace C136
def rel : Relation := Relation.fan (0,5,8) 7
def clause : Clause := [[(1,[58]), (-1,[57]), (-1,[578]), (-1,[78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C136

namespace C137
def rel : Relation := Relation.fan (0,8,9) 6
def clause : Clause := [[(1,[89]), (-1,[68]), (-1,[689]), (-1,[69])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C137

namespace C138
def rel : Relation := Relation.plucker ⟨0,5,1,7,8⟩
def clause : Clause := [[(-1,[15, 78]), (-1,[57, 18]), (1,[58, 17])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C138

namespace C139
def rel : Relation := Relation.plucker ⟨0,5,1,8,9⟩
def clause : Clause := [[(1,[15, 89]), (-1,[58, 19]), (-1,[59, 18])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C139

namespace C140
def rel : Relation := Relation.plucker ⟨3,2,1,7,8⟩
def clause : Clause := [[(-1,[123, 378]), (1,[237, 138]), (-1,[238, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C140

namespace C141
def rel : Relation := Relation.plucker ⟨4,0,5,1,6⟩
def clause : Clause := [[(1,[45, 146]), (-1,[14, 456]), (-1,[46, 145])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C141

namespace C142
def rel : Relation := Relation.plucker ⟨4,5,1,6,9⟩
def clause : Clause := [[(1,[145, 469]), (-1,[456, 149]), (-1,[459, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C142

namespace C143
def rel : Relation := Relation.plucker ⟨4,5,6,7,9⟩
def clause : Clause := [[(-1,[456, 479]), (-1,[457, 469]), (1,[459, 467])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C143

namespace C144
def rel : Relation := Relation.plucker ⟨5,3,4,6,8⟩
def clause : Clause := [[(1,[345, 568]), (-1,[356, 458]), (-1,[358, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C144

namespace C145
def rel : Relation := Relation.plucker ⟨6,0,3,7,8⟩
def clause : Clause := [[(1,[36, 678]), (-1,[67, 368]), (-1,[68, 367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C145

namespace C146
def rel : Relation := Relation.plucker ⟨6,3,5,8,9⟩
def clause : Clause := [[(1,[356, 689]), (-1,[368, 569]), (-1,[369, 568])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C146

namespace C147
def rel : Relation := Relation.plucker ⟨7,0,3,4,8⟩
def clause : Clause := [[(-1,[37, 478]), (-1,[47, 378]), (1,[78, 347])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C147

namespace C148
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C148

namespace C149
def rel : Relation := Relation.plucker ⟨7,0,3,5,8⟩
def clause : Clause := [[(1,[37, 578]), (-1,[57, 378]), (-1,[78, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C149

namespace C150
def rel : Relation := Relation.plucker ⟨7,0,5,6,8⟩
def clause : Clause := [[(1,[57, 678]), (-1,[67, 578]), (-1,[78, 567])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C150

namespace C151
def rel : Relation := Relation.plucker ⟨7,0,1,8,9⟩
def clause : Clause := [[(-1,[17, 789]), (-1,[78, 179]), (1,[79, 178])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C151

namespace C152
def rel : Relation := Relation.plucker ⟨7,3,5,1,6⟩
def clause : Clause := [[(-1,[357, 167]), (-1,[137, 567]), (1,[367, 157])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C152

namespace C153
def rel : Relation := Relation.plucker ⟨7,4,1,6,9⟩
def clause : Clause := [[(1,[147, 679]), (-1,[467, 179]), (-1,[479, 167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C153

namespace C154
def rel : Relation := Relation.plucker ⟨8,0,2,3,7⟩
def clause : Clause := [[(-1,[28, 378]), (1,[38, 278]), (-1,[78, 238])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C154

namespace C155
def rel : Relation := Relation.plucker ⟨8,0,4,7,9⟩
def clause : Clause := [[(-1,[48, 789]), (1,[78, 489]), (-1,[89, 478])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C155

namespace C156
def rel : Relation := Relation.plucker ⟨8,3,6,7,9⟩
def clause : Clause := [[(-1,[368, 789]), (-1,[378, 689]), (1,[389, 678])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C156

namespace C157
def rel : Relation := Relation.plucker ⟨9,0,3,1,7⟩
def clause : Clause := [[(-1,[39, 179]), (-1,[19, 379]), (1,[79, 139])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C157

namespace C158
def rel : Relation := Relation.plucker ⟨9,0,1,7,8⟩
def clause : Clause := [[(-1,[19, 789]), (1,[79, 189]), (-1,[89, 179])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C158

namespace C159
def rel : Relation := Relation.plucker ⟨9,4,1,7,8⟩
def clause : Clause := [[(1,[149, 789]), (-1,[479, 189]), (-1,[489, 179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C159

namespace C160
def rel : Relation := Relation.six 0 4 5 6 7 8
def clause : Clause := [[(-1,[567, 48]), (1,[678, 45]), (-1,[578, 46]), (-1,[568, 47])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C160

namespace C161
def rel : Relation := Relation.six 0 6 3 4 5 1
def clause : Clause := [[(-1,[345, 16]), (-1,[145, 36]), (-1,[135, 46]), (1,[134, 56])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C161

namespace C162
def rel : Relation := Relation.six 0 6 4 5 7 9
def clause : Clause := [[(-1,[457, 69]), (-1,[579, 46]), (-1,[479, 56]), (1,[459, 67])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C162

namespace C163
def rel : Relation := Relation.six 0 7 3 4 5 8
def clause : Clause := [[(1,[345, 78]), (-1,[458, 37]), (-1,[358, 47]), (-1,[348, 57])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C163

namespace C164
def rel : Relation := Relation.six 0 7 3 6 8 9
def clause : Clause := [[(-1,[368, 79]), (1,[689, 37]), (-1,[389, 67]), (-1,[369, 78])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C164

namespace C165
def rel : Relation := Relation.six 0 8 3 4 5 6
def clause : Clause := [[(-1,[345, 68]), (-1,[456, 38]), (-1,[356, 48]), (1,[346, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C165

namespace C166
def rel : Relation := Relation.six 0 8 3 4 5 7
def clause : Clause := [[(-1,[345, 78]), (-1,[457, 38]), (-1,[357, 48]), (1,[347, 58])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C166

namespace C167
def rel : Relation := Relation.six 0 8 3 1 7 9
def clause : Clause := [[(1,[137, 89]), (-1,[179, 38]), (-1,[379, 18]), (-1,[139, 78])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C167

namespace C168
def rel : Relation := Relation.six 3 4 6 7 8 9
def clause : Clause := [[(1,[678, 349]), (-1,[789, 346]), (-1,[689, 347]), (-1,[679, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C168

namespace C169
def rel : Relation := Relation.six 3 5 4 1 7 9
def clause : Clause := [[(1,[147, 359]), (-1,[179, 345]), (-1,[479, 135]), (-1,[149, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C169

namespace C170
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C170

namespace C171
def rel : Relation := Relation.six 3 7 0 5 1 9
def clause : Clause := [[(-1,[15, 379]), (-1,[159, 37]), (-1,[19, 357]), (1,[59, 137])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C171

namespace C172
def rel : Relation := Relation.six 3 9 0 6 7 8
def clause : Clause := [[(-1,[67, 389]), (1,[678, 39]), (-1,[78, 369]), (-1,[68, 379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C172

namespace C173
def rel : Relation := Relation.six 4 6 0 3 5 9
def clause : Clause := [[(1,[35, 469]), (-1,[359, 46]), (-1,[59, 346]), (-1,[39, 456])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C173

namespace C174
def rel : Relation := Relation.six 4 8 0 3 5 6
def clause : Clause := [[(1,[35, 468]), (-1,[356, 48]), (-1,[56, 348]), (-1,[36, 458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C174

namespace C175
def rel : Relation := Relation.affine (0,3,4,7)
def clause : Clause := [[(-1,[34]), (-1,[47]), (1,[37]), (1,[347])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C175

namespace C176
def rel : Relation := Relation.affine (0,3,5,6)
def clause : Clause := [[(1,[35]), (-1,[56]), (-1,[36]), (-1,[356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C176

namespace C177
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C177

namespace C178
def rel : Relation := Relation.affine (0,4,5,8)
def clause : Clause := [[(-1,[45]), (1,[58]), (-1,[48]), (1,[458])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C178

namespace C179
def rel : Relation := Relation.affine (0,4,7,8)
def clause : Clause := [[(-1,[47]), (1,[78]), (-1,[48]), (1,[478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C179

namespace C180
def rel : Relation := Relation.affine (0,6,7,8)
def clause : Clause := [[(-1,[67]), (1,[78]), (-1,[68]), (-1,[678])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C180

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause, C101.clause, C102.clause, C103.clause, C104.clause, C105.clause, C106.clause, C107.clause, C108.clause, C109.clause, C110.clause, C111.clause, C112.clause, C113.clause, C114.clause, C115.clause, C116.clause, C117.clause, C118.clause, C119.clause, C120.clause, C121.clause, C122.clause, C123.clause, C124.clause, C125.clause, C126.clause, C127.clause, C128.clause, C129.clause, C130.clause, C131.clause, C132.clause, C133.clause, C134.clause, C135.clause, C136.clause, C137.clause, C138.clause, C139.clause, C140.clause, C141.clause, C142.clause, C143.clause, C144.clause, C145.clause, C146.clause, C147.clause, C148.clause, C149.clause, C150.clause, C151.clause, C152.clause, C153.clause, C154.clause, C155.clause, C156.clause, C157.clause, C158.clause, C159.clause, C160.clause, C161.clause, C162.clause, C163.clause, C164.clause, C165.clause, C166.clause, C167.clause, C168.clause, C169.clause, C170.clause, C171.clause, C172.clause, C173.clause, C174.clause, C175.clause, C176.clause, C177.clause, C178.clause, C179.clause, C180.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X) (hbox : BoundsRmpmmp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel true (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel true (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel false (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel false (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel true (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel true (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel false (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel true (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel false (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel false (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel false (by decide) (by decide +kernel)),
    (by rw [← C47.index_eq]; exact equation_clause hs C47.rel true (by decide) (by decide +kernel)),
    (by rw [← C48.index_eq]; exact equation_clause hs C48.rel false (by decide) (by decide +kernel)),
    (by rw [← C49.index_eq]; exact equation_clause hs C49.rel true (by decide) (by decide +kernel)),
    (by rw [← C50.index_eq]; exact equation_clause hs C50.rel false (by decide) (by decide +kernel)),
    (by rw [← C51.index_eq]; exact equation_clause hs C51.rel false (by decide) (by decide +kernel)),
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
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (6,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (3,6,1,9,5) false (by decide +kernel) (by decide +kernel),
    signed_clause hs C69.terms (by
      have h := p.upper_area.1
      norm_num [C69.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    ear_support_clause hs 5 9 1 0 3 true (38/125) (38/125) (66/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (5,9,1) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (5,9,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (9,1,0) true (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (9,1,0) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,0,3) true (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,0,3) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 4 0 1 9 5 false (53/125) (38/125) (38/125) (16641/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (4,0,1) false (53/125) (179927/1000000) (by decide) (by decide +kernel) (by norm_num) (floor_seed hs (4,0,1) false (179927/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmmp.Stage1.terminalBox 4 0 1 true
              [(-1,[5]), (1,[0])] ((-179927/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    ear_support_clause hs 8 0 1 9 5 false (66/125) (38/125) (38/125) (20164/15625) (by decide +kernel) (by norm_num)
      (square_floor hs (8,0,1) false (66/125) (279/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (8,0,1) false [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (0,1,9) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (0,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ])))
      (square_floor hs (1,9,5) false (38/125) (93/1000) (by decide) (by decide +kernel) (by norm_num) (cost_seed p.domain hs (1,9,5) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]))) (by decide +kernel),
    signed_clause hs C73.terms (by
      have hS := p.triangle_spread (i := 2) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 3) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,3)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 3) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C73.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    signed_clause hs C74.terms (by
      have hS := p.triangle_spread (i := 3) (j := 5) (k := 0) (by decide) (by decide) (by decide)
        (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 6) hs (by decide +kernel)) (triangleTests_sound (a := 8) (b := 5) (c := 0) (x := 7) hs (by decide +kernel)) (Or.inr ⟨Bracket.read_sound (b := (6,7,8)) (sg := false) hs (by decide +kernel), Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel), Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)⟩)
      change (109/20)*(93/1000:ℝ)+|sarea (W 6) (W 7) (W 5)|+|sarea (W 6) (W 7) (W 0)| ≤ sarea (W 8) (W 5) (W 0) at hS
      have hb : 0 < sarea (W 6) (W 7) (W 5) := Bracket.read_sound (b := (6,7,5)) (sg := true) hs (by decide +kernel)
      have hc : 0 < sarea (W 6) (W 7) (W 0) := Bracket.read_sound (b := (6,7,0)) (sg := true) hs (by decide +kernel)
      rw [abs_of_pos hb,abs_of_pos hc] at hS
      norm_num [C74.terms,SignedPoly.evaluate,Bracket.eval] at hS ⊢
      rw [sarea_cycle (W 5) (W 6) (W 7),sarea_cycle (W 0) (W 6) (W 7)] at hS
      linarith only [hS]) (by decide +kernel),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel true (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel true (by decide) (by decide +kernel)),
    (by rw [← C77.index_eq]; exact equation_clause hs C77.rel false (by decide) (by decide +kernel)),
    (by rw [← C78.index_eq]; exact equation_clause hs C78.rel false (by decide) (by decide +kernel)),
    (by rw [← C79.index_eq]; exact equation_clause hs C79.rel false (by decide) (by decide +kernel)),
    (by rw [← C80.index_eq]; exact equation_clause hs C80.rel true (by decide) (by decide +kernel)),
    (by rw [← C81.index_eq]; exact equation_clause hs C81.rel true (by decide) (by decide +kernel)),
    (by rw [← C82.index_eq]; exact equation_clause hs C82.rel true (by decide) (by decide +kernel)),
    (by rw [← C83.index_eq]; exact equation_clause hs C83.rel true (by decide) (by decide +kernel)),
    (by rw [← C84.index_eq]; exact equation_clause hs C84.rel true (by decide) (by decide +kernel)),
    (by rw [← C85.index_eq]; exact equation_clause hs C85.rel true (by decide) (by decide +kernel)),
    (by rw [← C86.index_eq]; exact equation_clause hs C86.rel true (by decide) (by decide +kernel)),
    (by rw [← C87.index_eq]; exact equation_clause hs C87.rel true (by decide) (by decide +kernel)),
    (by rw [← C88.index_eq]; exact equation_clause hs C88.rel true (by decide) (by decide +kernel)),
    (by rw [← C89.index_eq]; exact equation_clause hs C89.rel true (by decide) (by decide +kernel)),
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    (by rw [← C92.index_eq]; exact equation_clause hs C92.rel true (by decide) (by decide +kernel)),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel false (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel false (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel false (by decide) (by decide +kernel)),
    (by rw [← C101.index_eq]; exact equation_clause hs C101.rel true (by decide) (by decide +kernel)),
    (by rw [← C102.index_eq]; exact equation_clause hs C102.rel true (by decide) (by decide +kernel)),
    (by rw [← C103.index_eq]; exact equation_clause hs C103.rel false (by decide) (by decide +kernel)),
    (by rw [← C104.index_eq]; exact equation_clause hs C104.rel true (by decide) (by decide +kernel)),
    (by rw [← C105.index_eq]; exact equation_clause hs C105.rel false (by decide) (by decide +kernel)),
    (by rw [← C106.index_eq]; exact equation_clause hs C106.rel true (by decide) (by decide +kernel)),
    (by rw [← C107.index_eq]; exact equation_clause hs C107.rel true (by decide) (by decide +kernel)),
    (by rw [← C108.index_eq]; exact equation_clause hs C108.rel false (by decide) (by decide +kernel)),
    (by rw [← C109.index_eq]; exact equation_clause hs C109.rel false (by decide) (by decide +kernel)),
    (by rw [← C110.index_eq]; exact equation_clause hs C110.rel true (by decide) (by decide +kernel)),
    (by rw [← C111.index_eq]; exact equation_clause hs C111.rel false (by decide) (by decide +kernel)),
    (by rw [← C112.index_eq]; exact equation_clause hs C112.rel true (by decide) (by decide +kernel)),
    (by rw [← C113.index_eq]; exact equation_clause hs C113.rel true (by decide) (by decide +kernel)),
    (by rw [← C114.index_eq]; exact equation_clause hs C114.rel true (by decide) (by decide +kernel)),
    (by rw [← C115.index_eq]; exact equation_clause hs C115.rel true (by decide) (by decide +kernel)),
    (by rw [← C116.index_eq]; exact equation_clause hs C116.rel false (by decide) (by decide +kernel)),
    (by rw [← C117.index_eq]; exact equation_clause hs C117.rel false (by decide) (by decide +kernel)),
    (by rw [← C118.index_eq]; exact equation_clause hs C118.rel false (by decide) (by decide +kernel)),
    (by rw [← C119.index_eq]; exact equation_clause hs C119.rel true (by decide) (by decide +kernel)),
    (by rw [← C120.index_eq]; exact equation_clause hs C120.rel true (by decide) (by decide +kernel)),
    (by rw [← C121.index_eq]; exact equation_clause hs C121.rel true (by decide) (by decide +kernel)),
    (by rw [← C122.index_eq]; exact equation_clause hs C122.rel true (by decide) (by decide +kernel)),
    (by rw [← C123.index_eq]; exact equation_clause hs C123.rel false (by decide) (by decide +kernel)),
    (by rw [← C124.index_eq]; exact equation_clause hs C124.rel false (by decide) (by decide +kernel)),
    (by rw [← C125.index_eq]; exact equation_clause hs C125.rel false (by decide) (by decide +kernel)),
    (by rw [← C126.index_eq]; exact equation_clause hs C126.rel true (by decide) (by decide +kernel)),
    (by rw [← C127.index_eq]; exact equation_clause hs C127.rel true (by decide) (by decide +kernel)),
    (by rw [← C128.index_eq]; exact equation_clause hs C128.rel true (by decide) (by decide +kernel)),
    (by rw [← C129.index_eq]; exact equation_clause hs C129.rel false (by decide) (by decide +kernel)),
    (by rw [← C130.index_eq]; exact equation_clause hs C130.rel false (by decide) (by decide +kernel)),
    (by rw [← C131.index_eq]; exact equation_clause hs C131.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,1,9,7,4) false (by decide +kernel) (by decide +kernel),
    (by rw [← C133.index_eq]; exact equation_clause hs C133.rel true (by decide) (by decide +kernel)),
    (by rw [← C134.index_eq]; exact equation_clause hs C134.rel true (by decide) (by decide +kernel)),
    (by rw [← C135.index_eq]; exact equation_clause hs C135.rel true (by decide) (by decide +kernel)),
    (by rw [← C136.index_eq]; exact equation_clause hs C136.rel false (by decide) (by decide +kernel)),
    (by rw [← C137.index_eq]; exact equation_clause hs C137.rel true (by decide) (by decide +kernel)),
    (by rw [← C138.index_eq]; exact equation_clause hs C138.rel true (by decide) (by decide +kernel)),
    (by rw [← C139.index_eq]; exact equation_clause hs C139.rel true (by decide) (by decide +kernel)),
    (by rw [← C140.index_eq]; exact equation_clause hs C140.rel false (by decide) (by decide +kernel)),
    (by rw [← C141.index_eq]; exact equation_clause hs C141.rel false (by decide) (by decide +kernel)),
    (by rw [← C142.index_eq]; exact equation_clause hs C142.rel false (by decide) (by decide +kernel)),
    (by rw [← C143.index_eq]; exact equation_clause hs C143.rel false (by decide) (by decide +kernel)),
    (by rw [← C144.index_eq]; exact equation_clause hs C144.rel true (by decide) (by decide +kernel)),
    (by rw [← C145.index_eq]; exact equation_clause hs C145.rel false (by decide) (by decide +kernel)),
    (by rw [← C146.index_eq]; exact equation_clause hs C146.rel true (by decide) (by decide +kernel)),
    (by rw [← C147.index_eq]; exact equation_clause hs C147.rel true (by decide) (by decide +kernel)),
    (by rw [← C148.index_eq]; exact equation_clause hs C148.rel false (by decide) (by decide +kernel)),
    (by rw [← C149.index_eq]; exact equation_clause hs C149.rel false (by decide) (by decide +kernel)),
    (by rw [← C150.index_eq]; exact equation_clause hs C150.rel false (by decide) (by decide +kernel)),
    (by rw [← C151.index_eq]; exact equation_clause hs C151.rel false (by decide) (by decide +kernel)),
    (by rw [← C152.index_eq]; exact equation_clause hs C152.rel false (by decide) (by decide +kernel)),
    (by rw [← C153.index_eq]; exact equation_clause hs C153.rel true (by decide) (by decide +kernel)),
    (by rw [← C154.index_eq]; exact equation_clause hs C154.rel true (by decide) (by decide +kernel)),
    (by rw [← C155.index_eq]; exact equation_clause hs C155.rel true (by decide) (by decide +kernel)),
    (by rw [← C156.index_eq]; exact equation_clause hs C156.rel true (by decide) (by decide +kernel)),
    (by rw [← C157.index_eq]; exact equation_clause hs C157.rel false (by decide) (by decide +kernel)),
    (by rw [← C158.index_eq]; exact equation_clause hs C158.rel false (by decide) (by decide +kernel)),
    (by rw [← C159.index_eq]; exact equation_clause hs C159.rel true (by decide) (by decide +kernel)),
    (by rw [← C160.index_eq]; exact equation_clause hs C160.rel true (by decide) (by decide +kernel)),
    (by rw [← C161.index_eq]; exact equation_clause hs C161.rel false (by decide) (by decide +kernel)),
    (by rw [← C162.index_eq]; exact equation_clause hs C162.rel false (by decide) (by decide +kernel)),
    (by rw [← C163.index_eq]; exact equation_clause hs C163.rel false (by decide) (by decide +kernel)),
    (by rw [← C164.index_eq]; exact equation_clause hs C164.rel true (by decide) (by decide +kernel)),
    (by rw [← C165.index_eq]; exact equation_clause hs C165.rel false (by decide) (by decide +kernel)),
    (by rw [← C166.index_eq]; exact equation_clause hs C166.rel false (by decide) (by decide +kernel)),
    (by rw [← C167.index_eq]; exact equation_clause hs C167.rel false (by decide) (by decide +kernel)),
    (by rw [← C168.index_eq]; exact equation_clause hs C168.rel false (by decide) (by decide +kernel)),
    (by rw [← C169.index_eq]; exact equation_clause hs C169.rel false (by decide) (by decide +kernel)),
    (by rw [← C170.index_eq]; exact equation_clause hs C170.rel false (by decide) (by decide +kernel)),
    (by rw [← C171.index_eq]; exact equation_clause hs C171.rel false (by decide) (by decide +kernel)),
    (by rw [← C172.index_eq]; exact equation_clause hs C172.rel true (by decide) (by decide +kernel)),
    (by rw [← C173.index_eq]; exact equation_clause hs C173.rel false (by decide) (by decide +kernel)),
    (by rw [← C174.index_eq]; exact equation_clause hs C174.rel false (by decide) (by decide +kernel)),
    (by rw [← C175.index_eq]; exact equation_clause hs C175.rel false (by decide) (by decide +kernel)),
    (by rw [← C176.index_eq]; exact equation_clause hs C176.rel true (by decide) (by decide +kernel)),
    (by rw [← C177.index_eq]; exact equation_clause hs C177.rel true (by decide) (by decide +kernel)),
    (by rw [← C178.index_eq]; exact equation_clause hs C178.rel false (by decide) (by decide +kernel)),
    (by rw [← C179.index_eq]; exact equation_clause hs C179.rel false (by decide) (by decide +kernel)),
    (by rw [← C180.index_eq]; exact equation_clause hs C180.rel false (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [13, 58, 44], ⟨237, false, (122301/250000)⟩⟩, ⟨.polynomial 1, [3, 39, 33], ⟨579, false, (177381/1000000)⟩⟩, ⟨.polynomial 2, [82, 72, 81, 74, 24], ⟨15, true, (15399/125000)⟩⟩, ⟨.polynomial 3, [80, 71, 78, 76, 23], ⟨56, true, (14973/100000)⟩⟩, ⟨.polynomial 4, [91, 47, 84, 68, 17], ⟨38, true, (54199/500000)⟩⟩, ⟨.polynomial 5, [85, 53, 0, 56, 30], ⟨358, true, (22811/200000)⟩⟩, ⟨.polynomial 6, [71, 54, 70, 56, 20], ⟨138, true, (29547/200000)⟩⟩, ⟨.polynomial 7, [71, 54, 70, 55, 21], ⟨389, true, (26497/250000)⟩⟩]
def state0 : List Endpoint := [⟨389, true, (26497/250000)⟩, ⟨138, true, (29547/200000)⟩, ⟨358, true, (22811/200000)⟩, ⟨38, true, (54199/500000)⟩, ⟨56, true, (14973/100000)⟩, ⟨15, true, (15399/125000)⟩, ⟨579, false, (177381/1000000)⟩, ⟨237, false, (122301/250000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [59, 43, 58, 46, 12], ⟨347, true, (131649/1000000)⟩⟩, ⟨.polynomial 9, [60, 43, 59, 45, 13], ⟨349, true, (335579/1000000)⟩⟩, ⟨.polynomial 10, [96, 54, 90, 68, 23], ⟨57, true, (137403/1000000)⟩⟩, ⟨.polynomial 11, [91, 47, 83, 62, 17], ⟨45, true, (307737/1000000)⟩⟩, ⟨.polynomial 11, [92, 48, 84, 63, 33], ⟨359, true, (361517/1000000)⟩⟩, ⟨.polynomial 12, [2, 7, 86, 57, 37], ⟨578, true, (94619/1000000)⟩⟩, ⟨.polynomial 13, [2, 43, 11, 50, 18], ⟨59, true, (33013/250000)⟩⟩, ⟨.polynomial 14, [88, 51, 0, 52, 36], ⟨589, true, (44781/125000)⟩⟩]
def state1 : List Endpoint := [⟨589, true, (44781/125000)⟩, ⟨59, true, (33013/250000)⟩, ⟨578, true, (94619/1000000)⟩, ⟨359, true, (361517/1000000)⟩, ⟨45, true, (307737/1000000)⟩, ⟨57, true, (137403/1000000)⟩, ⟨349, true, (335579/1000000)⟩, ⟨347, true, (131649/1000000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [13, 0, 89, 45, 17], ⟨59, true, (139357/1000000)⟩⟩, ⟨.polynomial 16, [77, 61, 75, 63, 30], ⟨157, true, (138183/1000000)⟩⟩, ⟨.polynomial 17, [76, 5, 75, 62, 16], ⟨235, true, (335819/1000000)⟩⟩, ⟨.polynomial 18, [81, 48, 79, 55, 23], ⟨259, true, (310771/1000000)⟩⟩, ⟨.polynomial 19, [58, 49, 56, 2, 24], ⟨579, true, (49477/500000)⟩⟩, ⟨.polynomial 19, [25, 19, 59, 50, 57], ⟨157, false, (27227/100000)⟩⟩, ⟨.polynomial 20, [101, 51, 92, 68, 27], ⟨15, true, (12697/100000)⟩⟩, ⟨.polynomial 20, [102, 52, 93, 69, 42], ⟨139, true, (35253/200000)⟩⟩]
def state2 : List Endpoint := [⟨139, true, (35253/200000)⟩, ⟨15, true, (12697/100000)⟩, ⟨157, false, (27227/100000)⟩, ⟨579, true, (49477/500000)⟩, ⟨259, true, (310771/1000000)⟩, ⟨235, true, (335819/1000000)⟩, ⟨157, true, (138183/1000000)⟩, ⟨59, true, (139357/1000000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 21, [85, 66, 80, 74, 36], ⟨146, true, (179879/1000000)⟩⟩, ⟨.polynomial 22, [86, 54, 80, 65, 34], ⟨149, true, (15351/125000)⟩⟩, ⟨.polynomial 23, [84, 58, 78, 64, 24], ⟨247, true, (195037/1000000)⟩⟩, ⟨.polynomial 24, [65, 53, 59, 9, 25], ⟨147, true, (15151/125000)⟩⟩, ⟨.polynomial 25, [111, 22, 101, 92, 36], ⟨38, true, (27381/250000)⟩⟩, ⟨.polynomial 26, [0, 66, 102, 77, 49], ⟨358, true, (122341/1000000)⟩⟩, ⟨.polynomial 27, [100, 14, 96, 59, 46], ⟨189, true, (1691/12500)⟩⟩, ⟨.polynomial 28, [73, 104, 72, 8, 24, 27, 55], ⟨168, true, (29039/250000)⟩⟩]
def state3 : List Endpoint := [⟨168, true, (29039/250000)⟩, ⟨189, true, (1691/12500)⟩, ⟨358, true, (122341/1000000)⟩, ⟨38, true, (27381/250000)⟩, ⟨147, true, (15151/125000)⟩, ⟨247, true, (195037/1000000)⟩, ⟨149, true, (15351/125000)⟩, ⟨146, true, (179879/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 29, [70, 102, 11, 108, 64, 9, 34], ⟨17, true, (105293/1000000)⟩⟩, ⟨.polynomial 30, [73, 101, 63, 108, 70, 104, 51], ⟨148, true, (195093/1000000)⟩⟩, ⟨.polynomial 31, [71, 101, 18, 109, 70, 102, 52], ⟨489, true, (192933/1000000)⟩⟩, ⟨.polynomial 32, [119, 11, 88, 114, 117, 77, 47], ⟨69, true, (24081/250000)⟩⟩, ⟨.polynomial 33, [111, 29, 104, 86, 110, 78, 59], ⟨468, true, (39673/200000)⟩⟩, ⟨.polynomial 34, [33, 30, 105, 83, 110, 79, 60], ⟨568, true, (19539/62500)⟩⟩, ⟨.polynomial 35, [97, 14, 91, 84, 18, 80, 50], ⟨569, true, (42003/250000)⟩⟩, ⟨.polynomial 36, [78, 15, 0, 89, 75, 81, 46], ⟨469, true, (192267/1000000)⟩⟩]
def state4 : List Endpoint := [⟨469, true, (192267/1000000)⟩, ⟨569, true, (42003/250000)⟩, ⟨568, true, (19539/62500)⟩, ⟨468, true, (39673/200000)⟩, ⟨69, true, (24081/250000)⟩, ⟨489, true, (192933/1000000)⟩, ⟨148, true, (195093/1000000)⟩, ⟨17, true, (105293/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 37, [21, 12, 84, 101, 98, 90, 44], ⟨237, true, (19057/62500)⟩⟩, ⟨.polynomial 38, [86, 13, 69, 91, 85, 16, 45], ⟨367, true, (25991/125000)⟩⟩, ⟨.polynomial 39, [88, 117, 19, 91, 121, 81, 66], ⟨146, true, (186693/1000000)⟩⟩, ⟨.polynomial 40, [116, 75, 109, 81, 26, 76, 43], ⟨47, true, (173231/1000000)⟩⟩, ⟨.polynomial 41, [72, 9, 30, 4, 6, 76, 46], ⟨678, true, (3589/20000)⟩⟩, ⟨.polynomial 42, [36, 74, 77, 91, 35, 27, 49], ⟨379, true, (233019/1000000)⟩⟩, ⟨.polynomial 43, [88, 25, 73, 90, 22, 74, 24], ⟨369, true, (125773/1000000)⟩⟩, ⟨.polynomial 44, [84, 14, 120, 19, 121, 29, 68], ⟨178, true, (230467/1000000)⟩⟩]
def state5 : List Endpoint := [⟨178, true, (230467/1000000)⟩, ⟨369, true, (125773/1000000)⟩, ⟨379, true, (233019/1000000)⟩, ⟨678, true, (3589/20000)⟩, ⟨47, true, (173231/1000000)⟩, ⟨146, true, (186693/1000000)⟩, ⟨367, true, (25991/125000)⟩, ⟨237, true, (19057/62500)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨178, true, (230467/1000000)⟩, ⟨369, true, (125773/1000000)⟩, ⟨379, true, (233019/1000000)⟩, ⟨678, true, (3589/20000)⟩, ⟨47, true, (173231/1000000)⟩, ⟨146, true, (186693/1000000)⟩, ⟨367, true, (25991/125000)⟩, ⟨237, true, (19057/62500)⟩, ⟨569, true, (42003/250000)⟩, ⟨468, true, (39673/200000)⟩, ⟨69, true, (24081/250000)⟩, ⟨148, true, (195093/1000000)⟩, ⟨168, true, (29039/250000)⟩, ⟨189, true, (1691/12500)⟩, ⟨358, true, (122341/1000000)⟩, ⟨38, true, (27381/250000)⟩, ⟨147, true, (15151/125000)⟩, ⟨247, true, (195037/1000000)⟩, ⟨149, true, (15351/125000)⟩, ⟨139, true, (35253/200000)⟩, ⟨15, true, (12697/100000)⟩, ⟨579, true, (49477/500000)⟩, ⟨157, true, (138183/1000000)⟩, ⟨59, true, (139357/1000000)⟩, ⟨578, true, (94619/1000000)⟩, ⟨57, true, (137403/1000000)⟩, ⟨347, true, (131649/1000000)⟩, ⟨389, true, (26497/250000)⟩, ⟨138, true, (29547/200000)⟩, ⟨56, true, (14973/100000)⟩, ⟨579, false, (177381/1000000)⟩, ⟨237, false, (122301/250000)⟩, ⟨589, false, (1180799727/1953125000)⟩, ⟨158, false, (1218485353/1562500000)⟩, ⟨459, false, (90845128647/250000000000)⟩, ⟨456, false, (3525908547/8000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨359, false, (168801/250000)⟩, ⟨135, false, (13246/15625)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨125, false, (197379307153/250000000000)⟩, ⟨249, false, (41373/50000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨89, false, (765369047321/1000000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨15, false, (217413221/488281250)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨39, false, (734533762457/1000000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨34, false, (2220585827/3125000000)⟩, ⟨179, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨156, true, (95961092813/500000000000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨456, true, (279/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨345, true, (2379/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5479118621/12500000000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 9, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 30, 31, 34, 37, 39, 40, 41, 44, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 65, 67, 68, 69, 70, 71, 72, 73, 74, 76, 77, 79, 80, 85, 86, 87, 90, 92, 94, 96, 98, 99, 101, 102, 103, 104, 106, 107, 108, 109, 112, 116, 117, 118, 119, 121, 122, 123, 126, 127, 128, 129, 131, 133, 135] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 45, [14, 10, 82, 1, 15, 8, 53], ⟨689, true, (13857/100000)⟩⟩, ⟨.polynomial 46, [88, 56, 21, 3, 87, 22, 39], ⟨79, true, (359/2500)⟩⟩, ⟨.polynomial 47, [62, 0, 84, 61, 85, 23, 52], ⟨789, true, (183563/1000000)⟩⟩, ⟨.polynomial 48, [71, 58, 68, 62, 70, 24, 39], ⟨379, true, (62079/250000)⟩⟩, ⟨.polynomial 49, [62, 63, 9, 25, 66, 59, 40], ⟨679, true, (65271/500000)⟩⟩, ⟨.polynomial 50, [90, 84, 11], ⟨37, true, (49241/125000)⟩⟩, ⟨.polynomial 51, [91, 16, 7], ⟨39, true, (315097/1000000)⟩⟩, ⟨.polynomial 52, [11, 32, 68], ⟨45, true, (201817/500000)⟩⟩]
def state6 : List Endpoint := [⟨45, true, (201817/500000)⟩, ⟨39, true, (315097/1000000)⟩, ⟨37, true, (49241/125000)⟩, ⟨679, true, (65271/500000)⟩, ⟨379, true, (62079/250000)⟩, ⟨789, true, (183563/1000000)⟩, ⟨79, true, (359/2500)⟩, ⟨689, true, (13857/100000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.polynomial 53, [92, 86, 17], ⟨48, true, (76873/200000)⟩⟩, ⟨.polynomial 54, [90, 87, 21], ⟨18, true, (75539/250000)⟩⟩, ⟨.polynomial 55, [88, 20, 9], ⟨89, true, (163947/500000)⟩⟩, ⟨.polynomial 56, [18, 84, 75], ⟨235, true, (15341/31250)⟩⟩, ⟨.polynomial 57, [29, 85, 73], ⟨245, true, (381037/1000000)⟩⟩, ⟨.polynomial 58, [87, 82, 21], ⟨259, true, (88503/250000)⟩⟩, ⟨.polynomial 59, [84, 83, 9], ⟨279, true, (158271/500000)⟩⟩, ⟨.polynomial 60, [79, 21, 71], ⟨356, true, (49241/125000)⟩⟩]
def state7 : List Endpoint := [⟨356, true, (49241/125000)⟩, ⟨279, true, (158271/500000)⟩, ⟨259, true, (88503/250000)⟩, ⟨245, true, (381037/1000000)⟩, ⟨235, true, (15341/31250)⟩, ⟨89, true, (163947/500000)⟩, ⟨18, true, (75539/250000)⟩, ⟨48, true, (76873/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.polynomial 61, [80, 12, 37], ⟨359, true, (44027/100000)⟩⟩, ⟨.polynomial 62, [78, 33, 39], ⟨145, true, (352391/1000000)⟩⟩, ⟨.polynomial 63, [79, 77, 39], ⟨459, true, (142477/500000)⟩⟩, ⟨.polynomial 64, [41, 43, 19], ⟨158, true, (463269/1000000)⟩⟩, ⟨.polynomial 65, [76, 44, 23], ⟨568, true, (367069/1000000)⟩⟩, ⟨.polynomial 66, [45, 42, 18], ⟨589, true, (23571/62500)⟩⟩, ⟨.polynomial 67, [6, 57], ⟨346, true, (56053/250000)⟩⟩, ⟨.polynomial 68, [7, 60], ⟨369, true, (66963/500000)⟩⟩]
def state8 : List Endpoint := [⟨369, true, (66963/500000)⟩, ⟨346, true, (56053/250000)⟩, ⟨589, true, (23571/62500)⟩, ⟨568, true, (367069/1000000)⟩, ⟨158, true, (463269/1000000)⟩, ⟨459, true, (142477/500000)⟩, ⟨145, true, (352391/1000000)⟩, ⟨359, true, (44027/100000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.polynomial 69, [6], ⟨134, false, (647609/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [79, 2, 109, 110, 45, 90, 7], ⟨156, true, (21379/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,9, false⟩, [80, 3, 110, 111, 49, 9, 7], ⟨569, true, (39559/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,9, true⟩, [81, 4, 111, 112, 107, 46, 45], ⟨169, true, (53899/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [81, 12, 57, 113, 19, 94, 88], ⟨468, true, (22839/100000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [82, 93, 54, 23, 20, 95, 89], ⟨478, true, (124963/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [83, 94, 55, 24, 112, 44], ⟨578, true, (47981/500000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 8,9, false⟩, [83, 94, 112, 116, 20, 58, 44], ⟨689, true, (79227/500000)⟩⟩]
def state9 : List Endpoint := [⟨689, true, (79227/500000)⟩, ⟨578, true, (47981/500000)⟩, ⟨478, true, (124963/1000000)⟩, ⟨468, true, (22839/100000)⟩, ⟨169, true, (53899/500000)⟩, ⟨569, true, (39559/200000)⟩, ⟨156, true, (21379/100000)⟩, ⟨134, false, (647609/1000000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [81, 3, 110, 116, 24, 114], ⟨56, true, (167121/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [82, 4, 111, 117, 86, 101, 47], ⟨356, false, (547787/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [83, 5, 112, 118, 81, 94], ⟨568, false, (564913/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [82, 14, 113, 2, 122, 50], ⟨36, true, (199/2000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [83, 15, 114, 3, 127, 24, 113], ⟨236, true, (27489/200000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 8,9, true⟩, [84, 16, 115, 4, 83, 15], ⟨689, false, (121033/250000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [82, 102, 111, 45, 129, 91], ⟨37, false, (120281/200000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [83, 103, 112, 46, 128, 54, 86], ⟨78, false, (563703/1000000)⟩⟩]
def state10 : List Endpoint := [⟨78, false, (563703/1000000)⟩, ⟨37, false, (120281/200000)⟩, ⟨689, false, (121033/250000)⟩, ⟨236, true, (27489/200000)⟩, ⟨36, true, (199/2000)⟩, ⟨568, false, (564913/1000000)⟩, ⟨356, false, (547787/1000000)⟩, ⟨56, true, (167121/1000000)⟩] ++ state9
theorem checked10 : replayWithCorners facts clauses state9 steps10 = some state10 := by
  decide +kernel

def kept11 : List Endpoint := [⟨78, false, (563703/1000000)⟩, ⟨37, false, (120281/200000)⟩, ⟨689, false, (121033/250000)⟩, ⟨236, true, (27489/200000)⟩, ⟨36, true, (199/2000)⟩, ⟨568, false, (564913/1000000)⟩, ⟨356, false, (547787/1000000)⟩, ⟨56, true, (167121/1000000)⟩, ⟨689, true, (79227/500000)⟩, ⟨578, true, (47981/500000)⟩, ⟨478, true, (124963/1000000)⟩, ⟨468, true, (22839/100000)⟩, ⟨169, true, (53899/500000)⟩, ⟨569, true, (39559/200000)⟩, ⟨156, true, (21379/100000)⟩, ⟨134, false, (647609/1000000)⟩, ⟨369, true, (66963/500000)⟩, ⟨346, true, (56053/250000)⟩, ⟨568, true, (367069/1000000)⟩, ⟨158, true, (463269/1000000)⟩, ⟨145, true, (352391/1000000)⟩, ⟨359, true, (44027/100000)⟩, ⟨356, true, (49241/125000)⟩, ⟨279, true, (158271/500000)⟩, ⟨259, true, (88503/250000)⟩, ⟨245, true, (381037/1000000)⟩, ⟨235, true, (15341/31250)⟩, ⟨18, true, (75539/250000)⟩, ⟨45, true, (201817/500000)⟩, ⟨39, true, (315097/1000000)⟩, ⟨379, true, (62079/250000)⟩, ⟨47, true, (173231/1000000)⟩, ⟨367, true, (25991/125000)⟩, ⟨237, true, (19057/62500)⟩, ⟨148, true, (195093/1000000)⟩, ⟨168, true, (29039/250000)⟩, ⟨189, true, (1691/12500)⟩, ⟨358, true, (122341/1000000)⟩, ⟨38, true, (27381/250000)⟩, ⟨147, true, (15151/125000)⟩, ⟨247, true, (195037/1000000)⟩, ⟨149, true, (15351/125000)⟩, ⟨139, true, (35253/200000)⟩, ⟨15, true, (12697/100000)⟩, ⟨157, true, (138183/1000000)⟩, ⟨347, true, (131649/1000000)⟩, ⟨138, true, (29547/200000)⟩, ⟨579, false, (177381/1000000)⟩, ⟨237, false, (122301/250000)⟩, ⟨589, false, (1180799727/1953125000)⟩, ⟨158, false, (1218485353/1562500000)⟩, ⟨459, false, (90845128647/250000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨359, false, (168801/250000)⟩, ⟨135, false, (13246/15625)⟩, ⟨258, false, (604883799/781250000)⟩, ⟨125, false, (197379307153/250000000000)⟩, ⟨249, false, (41373/50000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨15, false, (217413221/488281250)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨39, false, (734533762457/1000000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨34, false, (2220585827/3125000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (564919067529/1000000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨345, true, (2379/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5479118621/12500000000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (214729549773/500000000000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked11 : references state10 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 36, 44, 46, 47, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 66, 68, 70, 71, 72, 73, 74, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 87, 88, 89, 90, 91, 92, 93, 94, 96, 97, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 122, 124, 126, 127, 128, 129, 130, 131] = some kept11 := by decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [60, 76, 85, 33, 59, 56], ⟨127, false, (65223/100000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,8, true⟩, [61, 77, 86, 34, 90, 56], ⟨278, false, (274079/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 4,1, false⟩, [62, 78, 87, 35, 90, 81, 54], ⟨147, false, (2381/12500)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 5,9, false⟩, [63, 79, 88, 36, 27, 24], ⟨579, true, (109401/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 1,9, true⟩, [64, 80, 89, 37, 87, 46, 75], ⟨179, true, (27957/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [64, 80, 89, 8, 45, 50, 44], ⟨467, true, (134667/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [65, 81, 90, 9, 29, 36, 1], ⟨679, true, (83161/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 23, 88, 10, 105, 101, 98], ⟨16, true, (59309/500000)⟩⟩]
def state11 : List Endpoint := [⟨16, true, (59309/500000)⟩, ⟨679, true, (83161/500000)⟩, ⟨467, true, (134667/1000000)⟩, ⟨179, true, (27957/250000)⟩, ⟨579, true, (109401/1000000)⟩, ⟨147, false, (2381/12500)⟩, ⟨278, false, (274079/500000)⟩, ⟨127, false, (65223/100000)⟩] ++ kept11
theorem checked11 : replayWithCorners facts clauses kept11 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.barycentric ⟨(2,5,1), 6, 3,8, false⟩, [64, 22, 92, 94, 97, 45, 54], ⟨368, true, (102903/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [15, 79, 41, 85, 105, 74, 102], ⟨47, false, (145451/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [16, 80, 42, 86, 105, 17], ⟨57, true, (29239/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [17, 81, 43, 87, 65, 86], ⟨137, false, (272053/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [64, 56, 51, 86, 105, 19, 4], ⟨67, true, (29207/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 2,4, false⟩, [65, 57, 52, 87, 38, 101], ⟨247, true, (214437/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [66, 58, 53, 88, 92, 51, 60], ⟨378, true, (55563/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [66, 11, 87, 89, 111, 110, 44], ⟨37, true, (893/2000)⟩⟩]
def state12 : List Endpoint := [⟨37, true, (893/2000)⟩, ⟨378, true, (55563/500000)⟩, ⟨247, true, (214437/1000000)⟩, ⟨67, true, (29207/250000)⟩, ⟨137, false, (272053/500000)⟩, ⟨57, true, (29239/200000)⟩, ⟨47, false, (145451/500000)⟩, ⟨368, true, (102903/1000000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [67, 12, 88, 90, 95, 93, 58], ⟨137, true, (9503/25000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [68, 13, 89, 91, 34, 39, 33], ⟨367, true, (4553/20000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 4,1, true⟩, [69, 14, 90, 92, 38, 59], ⟨147, true, (121617/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 5,1, true⟩, [70, 15, 91, 93, 71, 90], ⟨157, false, (104523/500000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,8, false⟩, [71, 16, 92, 94, 54, 39, 56], ⟨178, true, (237229/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [72, 17, 93, 95, 32, 39, 29], ⟨678, true, (2329/10000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [27, 0, 31, 92, 65, 14, 49], ⟨17, true, (38069/250000)⟩⟩, ⟨.polynomial 70, [44, 91], ⟨59, true, (3021/20000)⟩⟩]
def state13 : List Endpoint := [⟨59, true, (3021/20000)⟩, ⟨17, true, (38069/250000)⟩, ⟨678, true, (2329/10000)⟩, ⟨178, true, (237229/1000000)⟩, ⟨157, false, (104523/500000)⟩, ⟨147, true, (121617/1000000)⟩, ⟨367, true, (4553/20000)⟩, ⟨137, true, (9503/25000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 71, [52, 75], ⟨49, true, (66479/250000)⟩⟩, ⟨.polynomial 72, [117, 74], ⟨89, true, (92219/250000)⟩⟩, ⟨.polynomial 73, [13, 96], ⟨35, true, (358339/500000)⟩⟩, ⟨.polynomial 74, [14, 97], ⟨58, true, (358339/500000)⟩⟩, ⟨.polynomial 75, [32, 20, 103], ⟨13, true, (155559/500000)⟩⟩, ⟨.polynomial 76, [60, 18, 103], ⟨45, true, (206213/500000)⟩⟩, ⟨.polynomial 77, [123, 120, 41], ⟨48, true, (41439/100000)⟩⟩, ⟨.polynomial 78, [23, 121, 66], ⟨18, true, (163887/500000)⟩⟩]
def state14 : List Endpoint := [⟨18, true, (163887/500000)⟩, ⟨48, true, (41439/100000)⟩, ⟨45, true, (206213/500000)⟩, ⟨13, true, (155559/500000)⟩, ⟨58, true, (358339/500000)⟩, ⟨35, true, (358339/500000)⟩, ⟨89, true, (92219/250000)⟩, ⟨49, true, (66479/250000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨18, true, (163887/500000)⟩, ⟨48, true, (41439/100000)⟩, ⟨45, true, (206213/500000)⟩, ⟨13, true, (155559/500000)⟩, ⟨58, true, (358339/500000)⟩, ⟨35, true, (358339/500000)⟩, ⟨89, true, (92219/250000)⟩, ⟨49, true, (66479/250000)⟩, ⟨59, true, (3021/20000)⟩, ⟨17, true, (38069/250000)⟩, ⟨678, true, (2329/10000)⟩, ⟨178, true, (237229/1000000)⟩, ⟨157, false, (104523/500000)⟩, ⟨147, true, (121617/1000000)⟩, ⟨367, true, (4553/20000)⟩, ⟨137, true, (9503/25000)⟩, ⟨37, true, (893/2000)⟩, ⟨378, true, (55563/500000)⟩, ⟨247, true, (214437/1000000)⟩, ⟨67, true, (29207/250000)⟩, ⟨137, false, (272053/500000)⟩, ⟨57, true, (29239/200000)⟩, ⟨47, false, (145451/500000)⟩, ⟨368, true, (102903/1000000)⟩, ⟨16, true, (59309/500000)⟩, ⟨679, true, (83161/500000)⟩, ⟨467, true, (134667/1000000)⟩, ⟨179, true, (27957/250000)⟩, ⟨579, true, (109401/1000000)⟩, ⟨147, false, (2381/12500)⟩, ⟨278, false, (274079/500000)⟩, ⟨127, false, (65223/100000)⟩, ⟨78, false, (563703/1000000)⟩, ⟨37, false, (120281/200000)⟩, ⟨689, false, (121033/250000)⟩, ⟨236, true, (27489/200000)⟩, ⟨356, false, (547787/1000000)⟩, ⟨56, true, (167121/1000000)⟩, ⟨578, true, (47981/500000)⟩, ⟨478, true, (124963/1000000)⟩, ⟨169, true, (53899/500000)⟩, ⟨569, true, (39559/200000)⟩, ⟨134, false, (647609/1000000)⟩, ⟨369, true, (66963/500000)⟩, ⟨235, true, (15341/31250)⟩, ⟨379, true, (62079/250000)⟩, ⟨358, true, (122341/1000000)⟩, ⟨38, true, (27381/250000)⟩, ⟨149, true, (15351/125000)⟩, ⟨157, true, (138183/1000000)⟩, ⟨579, false, (177381/1000000)⟩, ⟨237, false, (122301/250000)⟩, ⟨589, false, (1180799727/1953125000)⟩, ⟨158, false, (1218485353/1562500000)⟩, ⟨459, false, (90845128647/250000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨359, false, (168801/250000)⟩, ⟨135, false, (13246/15625)⟩, ⟨249, false, (41373/50000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨234, false, (126214026909/250000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨15, false, (217413221/488281250)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨39, false, (734533762457/1000000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨34, false, (2220585827/3125000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨345, true, (2379/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (5479118621/12500000000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 41, 42, 44, 45, 47, 48, 58, 62, 69, 70, 73, 76, 79, 80, 81, 82, 83, 84, 85, 86, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 125, 129, 130, 131] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 79, [19, 90, 10], ⟨78, true, (55341/125000)⟩⟩, ⟨.polynomial 80, [36, 85, 77], ⟨123, true, (64689/200000)⟩⟩, ⟨.polynomial 81, [37, 83, 45], ⟨239, true, (364371/1000000)⟩⟩, ⟨.polynomial 82, [21, 88, 78], ⟨245, true, (400437/1000000)⟩⟩, ⟨.polynomial 83, [90, 85, 45], ⟨259, true, (76759/200000)⟩⟩, ⟨.polynomial 84, [87, 86, 30], ⟨279, true, (176161/500000)⟩⟩, ⟨.polynomial 85, [83, 21, 55], ⟨135, true, (611303/1000000)⟩⟩, ⟨.polynomial 86, [84, 21, 78], ⟨356, true, (8273/20000)⟩⟩]
def state15 : List Endpoint := [⟨356, true, (8273/20000)⟩, ⟨135, true, (611303/1000000)⟩, ⟨279, true, (176161/500000)⟩, ⟨259, true, (76759/200000)⟩, ⟨245, true, (400437/1000000)⟩, ⟨239, true, (364371/1000000)⟩, ⟨123, true, (64689/200000)⟩, ⟨78, true, (55341/125000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 87, [83, 21, 57], ⟨145, true, (441/1250)⟩⟩, ⟨.polynomial 88, [84, 35, 80], ⟨456, true, (320667/1000000)⟩⟩, ⟨.polynomial 1, [85, 83, 38], ⟨459, true, (295401/1000000)⟩⟩, ⟨.polynomial 89, [60, 49, 22], ⟨158, true, (235687/500000)⟩⟩, ⟨.polynomial 90, [83, 50, 22], ⟨568, true, (210931/500000)⟩⟩, ⟨.polynomial 2, [18, 104, 16, 21, 80], ⟨15, true, (154717/1000000)⟩⟩, ⟨.polynomial 91, [19, 104, 61, 51, 77], ⟨36, true, (51017/500000)⟩⟩, ⟨.polynomial 92, [17, 15, 16, 1, 78], ⟨14, true, (239361/1000000)⟩⟩]
def state16 : List Endpoint := [⟨14, true, (239361/1000000)⟩, ⟨36, true, (51017/500000)⟩, ⟨15, true, (154717/1000000)⟩, ⟨568, true, (210931/500000)⟩, ⟨158, true, (235687/500000)⟩, ⟨459, true, (295401/1000000)⟩, ⟨456, true, (320667/1000000)⟩, ⟨145, true, (441/1250)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 93, [37, 106, 20, 35, 48], ⟨56, true, (172651/1000000)⟩⟩, ⟨.polynomial 4, [112, 63, 22, 106, 78], ⟨38, true, (115563/1000000)⟩⟩, ⟨.polynomial 6, [16, 96, 107, 97, 80], ⟨138, true, (77961/500000)⟩⟩, ⟨.polynomial 94, [108, 64, 16, 36, 70], ⟨389, true, (5199/40000)⟩⟩, ⟨.polynomial 95, [100, 1, 98, 13, 62], ⟨358, true, (31111/250000)⟩⟩, ⟨.polynomial 96, [23, 94, 28, 96, 75], ⟨47, true, (21701/125000)⟩⟩, ⟨.polynomial 8, [102, 35, 101, 97, 77], ⟨347, true, (140783/1000000)⟩⟩, ⟨.polynomial 9, [103, 71, 102, 12, 78], ⟨349, true, (14523/40000)⟩⟩]
def state17 : List Endpoint := [⟨349, true, (14523/40000)⟩, ⟨347, true, (140783/1000000)⟩, ⟨47, true, (21701/125000)⟩, ⟨358, true, (31111/250000)⟩, ⟨389, true, (5199/40000)⟩, ⟨138, true, (77961/500000)⟩, ⟨38, true, (115563/1000000)⟩, ⟨56, true, (172651/1000000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 97, [15, 97, 99, 72, 78], ⟨147, true, (60861/500000)⟩⟩, ⟨.polynomial 98, [30, 96, 8, 102, 61], ⟨57, true, (18873/125000)⟩⟩, ⟨.polynomial 12, [0, 5, 30, 103, 95], ⟨578, true, (20157/200000)⟩⟩, ⟨.polynomial 13, [29, 99, 13, 16, 82], ⟨59, true, (176221/1000000)⟩⟩, ⟨.polynomial 14, [32, 17, 0, 102, 94], ⟨589, true, (198427/500000)⟩⟩, ⟨.polynomial 16, [116, 106, 114, 22, 90], ⟨157, true, (36143/250000)⟩⟩, ⟨.polynomial 20, [33, 102, 121, 23, 94], ⟨139, true, (96331/500000)⟩⟩, ⟨.polynomial 99, [31, 103, 122, 19, 95], ⟨189, true, (83457/500000)⟩⟩]
def state18 : List Endpoint := [⟨189, true, (83457/500000)⟩, ⟨139, true, (96331/500000)⟩, ⟨157, true, (36143/250000)⟩, ⟨589, true, (198427/500000)⟩, ⟨59, true, (176221/1000000)⟩, ⟨578, true, (20157/200000)⟩, ⟨57, true, (18873/125000)⟩, ⟨147, true, (60861/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def kept19 : List Endpoint := [⟨189, true, (83457/500000)⟩, ⟨139, true, (96331/500000)⟩, ⟨157, true, (36143/250000)⟩, ⟨589, true, (198427/500000)⟩, ⟨59, true, (176221/1000000)⟩, ⟨578, true, (20157/200000)⟩, ⟨57, true, (18873/125000)⟩, ⟨147, true, (60861/500000)⟩, ⟨349, true, (14523/40000)⟩, ⟨347, true, (140783/1000000)⟩, ⟨47, true, (21701/125000)⟩, ⟨389, true, (5199/40000)⟩, ⟨138, true, (77961/500000)⟩, ⟨38, true, (115563/1000000)⟩, ⟨56, true, (172651/1000000)⟩, ⟨14, true, (239361/1000000)⟩, ⟨36, true, (51017/500000)⟩, ⟨15, true, (154717/1000000)⟩, ⟨568, true, (210931/500000)⟩, ⟨456, true, (320667/1000000)⟩, ⟨356, true, (8273/20000)⟩, ⟨135, true, (611303/1000000)⟩, ⟨279, true, (176161/500000)⟩, ⟨259, true, (76759/200000)⟩, ⟨245, true, (400437/1000000)⟩, ⟨78, true, (55341/125000)⟩, ⟨18, true, (163887/500000)⟩, ⟨48, true, (41439/100000)⟩, ⟨45, true, (206213/500000)⟩, ⟨13, true, (155559/500000)⟩, ⟨58, true, (358339/500000)⟩, ⟨35, true, (358339/500000)⟩, ⟨89, true, (92219/250000)⟩, ⟨17, true, (38069/250000)⟩, ⟨157, false, (104523/500000)⟩, ⟨137, true, (9503/25000)⟩, ⟨37, true, (893/2000)⟩, ⟨378, true, (55563/500000)⟩, ⟨67, true, (29207/250000)⟩, ⟨137, false, (272053/500000)⟩, ⟨47, false, (145451/500000)⟩, ⟨368, true, (102903/1000000)⟩, ⟨16, true, (59309/500000)⟩, ⟨679, true, (83161/500000)⟩, ⟨179, true, (27957/250000)⟩, ⟨147, false, (2381/12500)⟩, ⟨278, false, (274079/500000)⟩, ⟨127, false, (65223/100000)⟩, ⟨78, false, (563703/1000000)⟩, ⟨37, false, (120281/200000)⟩, ⟨689, false, (121033/250000)⟩, ⟨478, true, (124963/1000000)⟩, ⟨169, true, (53899/500000)⟩, ⟨235, true, (15341/31250)⟩, ⟨379, true, (62079/250000)⟩, ⟨579, false, (177381/1000000)⟩, ⟨237, false, (122301/250000)⟩, ⟨589, false, (1180799727/1953125000)⟩, ⟨158, false, (1218485353/1562500000)⟩, ⟨459, false, (90845128647/250000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨359, false, (168801/250000)⟩, ⟨135, false, (13246/15625)⟩, ⟨249, false, (41373/50000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨34, false, (2220585827/3125000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨345, true, (2379/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked19 : references state18 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 22, 24, 25, 26, 27, 28, 31, 32, 33, 34, 35, 36, 37, 38, 41, 44, 47, 48, 49, 51, 52, 54, 55, 56, 57, 59, 61, 62, 63, 64, 65, 66, 71, 72, 76, 77, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 95, 97, 98, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127] = some kept19 := by decide +kernel

def steps19 : List Step := [⟨.polynomial 100, [81, 44, 1, 7, 39], ⟨149, true, (37647/250000)⟩⟩, ⟨.polynomial 101, [41, 56, 7, 76, 78], ⟨79, false, (20193/50000)⟩⟩, ⟨.polynomial 102, [12, 46, 35, 77, 47], ⟨79, true, (176269/1000000)⟩⟩, ⟨.polynomial 103, [28, 78, 0, 54, 43], ⟨789, true, (108629/500000)⟩⟩, ⟨.polynomial 104, [60, 59, 90, 58, 26], ⟨357, false, (723/4000)⟩⟩, ⟨.polynomial 105, [51, 60, 91, 1, 27], ⟨578, false, (21863/100000)⟩⟩, ⟨.polynomial 106, [15, 50, 41, 81, 51], ⟨379, true, (268241/1000000)⟩⟩, ⟨.polynomial 24, [84, 51, 82, 9, 62], ⟨147, true, (134429/1000000)⟩⟩]
def state19 : List Endpoint := [⟨147, true, (134429/1000000)⟩, ⟨379, true, (268241/1000000)⟩, ⟨578, false, (21863/100000)⟩, ⟨357, false, (723/4000)⟩, ⟨789, true, (108629/500000)⟩, ⟨79, true, (176269/1000000)⟩, ⟨79, false, (20193/50000)⟩, ⟨149, true, (37647/250000)⟩] ++ kept19
theorem checked19 : replayWithCorners facts clauses kept19 steps19 = some state19 := by
  decide +kernel

def steps20 : List Step := [⟨.polynomial 24, [85, 52, 83, 10, 53], ⟨579, true, (1956/15625)⟩⟩, ⟨.polynomial 107, [86, 52, 84, 82, 64], ⟨467, true, (135961/1000000)⟩⟩, ⟨.polynomial 26, [23, 86, 40, 90, 78], ⟨358, true, (126713/1000000)⟩⟩, ⟨.polynomial 28, [89, 41, 52, 28, 23, 25, 82], ⟨168, true, (32289/250000)⟩⟩, ⟨.polynomial 108, [56, 28, 5, 54, 13, 50, 51], ⟨69, true, (7551/62500)⟩⟩, ⟨.polynomial 109, [37, 103, 32, 106, 100, 40, 80], ⟨246, true, (159417/1000000)⟩⟩, ⟨.polynomial 110, [35, 97, 92, 37, 34, 99, 78], ⟨156, true, (56693/250000)⟩⟩, ⟨.polynomial 111, [107, 4, 105, 97, 42, 35, 86], ⟨468, true, (116401/500000)⟩⟩]
def state20 : List Endpoint := [⟨468, true, (116401/500000)⟩, ⟨156, true, (56693/250000)⟩, ⟨246, true, (159417/1000000)⟩, ⟨69, true, (7551/62500)⟩, ⟨168, true, (32289/250000)⟩, ⟨358, true, (126713/1000000)⟩, ⟨467, true, (135961/1000000)⟩, ⟨579, true, (1956/15625)⟩] ++ state19
theorem checked20 : replayWithCorners facts clauses state19 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.polynomial 112, [93, 17, 7, 97, 91, 37, 75], ⟨137, true, (48241/125000)⟩⟩, ⟨.polynomial 113, [45, 58, 93, 33, 44, 37, 84], ⟨346, true, (268241/1000000)⟩⟩, ⟨.polynomial 114, [46, 55, 94, 54, 45, 97, 85], ⟨347, true, (151203/1000000)⟩⟩, ⟨.polynomial 37, [72, 11, 98, 107, 105, 100, 79], ⟨237, true, (44741/125000)⟩⟩, ⟨.polynomial 39, [41, 112, 37, 2, 49, 39, 91], ⟨146, true, (2337/10000)⟩⟩, ⟨.polynomial 115, [24, 113, 53, 40, 25, 5, 88], ⟨469, true, (47133/200000)⟩⟩, ⟨.polynomial 116, [39, 73, 48, 99, 52, 14, 80], ⟨47, true, (5857/31250)⟩⟩, ⟨.polynomial 117, [40, 98, 97, 0, 114, 100, 68], ⟨59, true, (212453/1000000)⟩⟩]
def state21 : List Endpoint := [⟨59, true, (212453/1000000)⟩, ⟨47, true, (5857/31250)⟩, ⟨469, true, (47133/200000)⟩, ⟨146, true, (2337/10000)⟩, ⟨237, true, (44741/125000)⟩, ⟨347, true, (151203/1000000)⟩, ⟨346, true, (268241/1000000)⟩, ⟨137, true, (48241/125000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.polynomial 40, [54, 99, 56, 101, 0, 75, 81], ⟨47, true, (105451/500000)⟩⟩, ⟨.polynomial 118, [10, 100, 77, 102, 99, 15, 70], ⟨569, true, (57433/250000)⟩⟩, ⟨.polynomial 119, [46, 101, 99, 34, 105, 4, 85], ⟨367, true, (259101/1000000)⟩⟩, ⟨.polynomial 43, [105, 18, 79, 106, 28, 100, 61], ⟨369, true, (189359/1000000)⟩⟩, ⟨.polynomial 120, [7, 19, 80, 105, 27, 101, 62], ⟨469, true, (254897/1000000)⟩⟩, ⟨.polynomial 121, [17, 20, 29, 102, 81, 34, 63], ⟨689, true, (20357/100000)⟩⟩, ⟨.polynomial 122, [104, 120, 121, 48, 6, 18, 80], ⟨15, true, (155581/1000000)⟩⟩, ⟨.polynomial 123, [108, 1, 22, 15, 106, 49, 90], ⟨678, true, (120133/500000)⟩⟩]
def state22 : List Endpoint := [⟨678, true, (120133/500000)⟩, ⟨15, true, (155581/1000000)⟩, ⟨689, true, (20357/100000)⟩, ⟨469, true, (254897/1000000)⟩, ⟨369, true, (189359/1000000)⟩, ⟨367, true, (259101/1000000)⟩, ⟨569, true, (57433/250000)⟩, ⟨47, true, (105451/500000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def kept23 : List Endpoint := [⟨678, true, (120133/500000)⟩, ⟨15, true, (155581/1000000)⟩, ⟨469, true, (254897/1000000)⟩, ⟨369, true, (189359/1000000)⟩, ⟨367, true, (259101/1000000)⟩, ⟨569, true, (57433/250000)⟩, ⟨47, true, (105451/500000)⟩, ⟨59, true, (212453/1000000)⟩, ⟨146, true, (2337/10000)⟩, ⟨237, true, (44741/125000)⟩, ⟨347, true, (151203/1000000)⟩, ⟨346, true, (268241/1000000)⟩, ⟨137, true, (48241/125000)⟩, ⟨468, true, (116401/500000)⟩, ⟨246, true, (159417/1000000)⟩, ⟨69, true, (7551/62500)⟩, ⟨168, true, (32289/250000)⟩, ⟨358, true, (126713/1000000)⟩, ⟨579, true, (1956/15625)⟩, ⟨147, true, (134429/1000000)⟩, ⟨578, false, (21863/100000)⟩, ⟨357, false, (723/4000)⟩, ⟨79, false, (20193/50000)⟩, ⟨149, true, (37647/250000)⟩, ⟨139, true, (96331/500000)⟩, ⟨157, true, (36143/250000)⟩, ⟨578, true, (20157/200000)⟩, ⟨57, true, (18873/125000)⟩, ⟨389, true, (5199/40000)⟩, ⟨138, true, (77961/500000)⟩, ⟨38, true, (115563/1000000)⟩, ⟨56, true, (172651/1000000)⟩, ⟨14, true, (239361/1000000)⟩, ⟨36, true, (51017/500000)⟩, ⟨135, true, (611303/1000000)⟩, ⟨18, true, (163887/500000)⟩, ⟨48, true, (41439/100000)⟩, ⟨45, true, (206213/500000)⟩, ⟨58, true, (358339/500000)⟩, ⟨35, true, (358339/500000)⟩, ⟨157, false, (104523/500000)⟩, ⟨378, true, (55563/500000)⟩, ⟨67, true, (29207/250000)⟩, ⟨47, false, (145451/500000)⟩, ⟨16, true, (59309/500000)⟩, ⟨179, true, (27957/250000)⟩, ⟨278, false, (274079/500000)⟩, ⟨127, false, (65223/100000)⟩, ⟨78, false, (563703/1000000)⟩, ⟨37, false, (120281/200000)⟩, ⟨579, false, (177381/1000000)⟩, ⟨237, false, (122301/250000)⟩, ⟨589, false, (1180799727/1953125000)⟩, ⟨158, false, (1218485353/1562500000)⟩, ⟨459, false, (90845128647/250000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨359, false, (168801/250000)⟩, ⟨135, false, (13246/15625)⟩, ⟨249, false, (41373/50000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨48, false, (610813/1000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨13, false, (217413221/488281250)⟩, ⟨35, false, (13246/15625)⟩, ⟨34, false, (2220585827/3125000000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨345, true, (2379/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked23 : references state22 [0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23, 24, 26, 27, 30, 31, 33, 34, 37, 38, 43, 44, 45, 46, 47, 48, 53, 58, 59, 60, 62, 63, 66, 69, 70, 72, 74, 76, 78, 79, 80, 81, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 123, 124, 125, 126, 127] = some kept23 := by decide +kernel

def steps23 : List Step := [⟨.polynomial 45, [17, 15, 38, 3, 30, 5, 66], ⟨689, true, (104729/500000)⟩⟩, ⟨.polynomial 124, [38, 46, 2, 71, 33, 19, 56], ⟨79, true, (189837/1000000)⟩⟩, ⟨.polynomial 47, [73, 0, 40, 72, 38, 20, 66], ⟨789, true, (47387/200000)⟩⟩, ⟨.polynomial 125, [4, 0, 38, 21, 41, 48, 56], ⟨79, true, (101329/500000)⟩⟩, ⟨.polynomial 48, [81, 49, 38, 74, 80, 22, 59], ⟨379, true, (9129/31250)⟩⟩, ⟨.polynomial 126, [38, 91, 16], ⟨34, true, (18531/40000)⟩⟩, ⟨.polynomial 127, [39, 50, 79], ⟨13, true, (78413/250000)⟩⟩, ⟨.polynomial 50, [56, 49, 11], ⟨36, false, (56369/250000)⟩⟩]
def state23 : List Endpoint := [⟨36, false, (56369/250000)⟩, ⟨13, true, (78413/250000)⟩, ⟨34, true, (18531/40000)⟩, ⟨379, true, (9129/31250)⟩, ⟨79, true, (101329/500000)⟩, ⟨789, true, (47387/200000)⟩, ⟨79, true, (189837/1000000)⟩, ⟨689, true, (104729/500000)⟩] ++ kept23
theorem checked23 : replayWithCorners facts clauses kept23 steps23 = some state23 := by
  decide +kernel

def steps24 : List Step := [⟨.polynomial 50, [41, 50, 12], ⟨37, true, (477963/1000000)⟩⟩, ⟨.polynomial 51, [42, 24, 12], ⟨39, true, (412209/1000000)⟩⟩, ⟨.polynomial 128, [59, 32, 5], ⟨39, false, (713137/1000000)⟩⟩, ⟨.polynomial 52, [17, 38, 83], ⟨45, true, (227443/500000)⟩⟩, ⟨.polynomial 53, [98, 96, 25], ⟨48, true, (209401/500000)⟩⟩, ⟨.polynomial 55, [97, 28, 12], ⟨89, true, (211637/500000)⟩⟩, ⟨.polynomial 129, [62, 36, 11], ⟨89, false, (182657/250000)⟩⟩, ⟨.polynomial 56, [24, 96, 89], ⟨235, true, (67991/125000)⟩⟩]
def state24 : List Endpoint := [⟨235, true, (67991/125000)⟩, ⟨89, false, (182657/250000)⟩, ⟨89, true, (211637/500000)⟩, ⟨48, true, (209401/500000)⟩, ⟨45, true, (227443/500000)⟩, ⟨39, false, (713137/1000000)⟩, ⟨39, true, (412209/1000000)⟩, ⟨37, true, (477963/1000000)⟩] ++ state23
theorem checked24 : replayWithCorners facts clauses state23 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 130, [97, 63, 56], ⟨125, false, (192069/250000)⟩⟩, ⟨.polynomial 131, [91, 29, 42], ⟨135, true, (1247/2000)⟩⟩, ⟨.polynomial 60, [92, 22, 86], ⟨356, true, (445101/1000000)⟩⟩, ⟨.polynomial 61, [93, 14, 37], ⟨359, true, (63789/125000)⟩⟩, ⟨.polynomial 62, [92, 39, 45], ⟨145, true, (372001/1000000)⟩⟩, ⟨.polynomial 63, [93, 91, 39], ⟨459, true, (19449/62500)⟩⟩, ⟨.polynomial 65, [90, 48, 22], ⟨568, true, (434051/1000000)⟩⟩, ⟨.polynomial 66, [49, 41, 20], ⟨589, true, (57863/125000)⟩⟩]
def state25 : List Endpoint := [⟨589, true, (57863/125000)⟩, ⟨568, true, (434051/1000000)⟩, ⟨459, true, (19449/62500)⟩, ⟨145, true, (372001/1000000)⟩, ⟨359, true, (63789/125000)⟩, ⟨356, true, (445101/1000000)⟩, ⟨135, true, (1247/2000)⟩, ⟨125, false, (192069/250000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 132, [56, 67], ⟨17, true, (34259/200000)⟩⟩, ⟨.polynomial 69, [4], ⟨134, false, (627999/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [93, 37, 112, 59, 27, 8, 5], ⟨156, true, (247897/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 1,7, true⟩, [94, 38, 113, 60, 2, 39, 46], ⟨167, true, (181261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [94, 9, 59, 61, 15, 103, 99], ⟨468, true, (264059/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 4,8, true⟩, [95, 103, 56, 20, 16, 104, 100], ⟨478, true, (128741/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 7, 5,8, true⟩, [96, 104, 57, 21, 68, 47], ⟨578, true, (101189/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,1), 6, 4,7, false⟩, [96, 104, 75, 64, 37, 41, 50], ⟨467, true, (15487/100000)⟩⟩]
def state26 : List Endpoint := [⟨467, true, (15487/100000)⟩, ⟨578, true, (101189/1000000)⟩, ⟨478, true, (128741/1000000)⟩, ⟨468, true, (264059/1000000)⟩, ⟨167, true, (181261/1000000)⟩, ⟨156, true, (247897/1000000)⟩, ⟨134, false, (627999/1000000)⟩, ⟨17, true, (34259/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [81, 36, 74, 65, 62, 80], ⟨68, false, (47223/250000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 1,9, true⟩, [82, 37, 75, 66, 118, 57, 78], ⟨169, true, (57777/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [97, 5, 118, 120, 22, 72], ⟨56, true, (178377/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,9, false⟩, [98, 6, 119, 121, 42, 13, 11], ⟨569, true, (132809/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 0,3, false⟩, [98, 13, 120, 1, 75, 66], ⟨36, true, (13101/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [99, 14, 121, 2, 126, 21, 120], ⟨236, true, (143367/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 0,9, true⟩, [86, 38, 122, 80, 34, 24], ⟨69, true, (60579/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,5, true⟩, [87, 39, 123, 81, 105, 60, 56], ⟨356, false, (267873/500000)⟩⟩]
def state27 : List Endpoint := [⟨356, false, (267873/500000)⟩, ⟨69, true, (60579/500000)⟩, ⟨236, true, (143367/1000000)⟩, ⟨36, true, (13101/125000)⟩, ⟨569, true, (132809/500000)⟩, ⟨56, true, (178377/1000000)⟩, ⟨169, true, (57777/500000)⟩, ⟨68, false, (47223/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨356, false, (267873/500000)⟩, ⟨69, true, (60579/500000)⟩, ⟨236, true, (143367/1000000)⟩, ⟨36, true, (13101/125000)⟩, ⟨569, true, (132809/500000)⟩, ⟨56, true, (178377/1000000)⟩, ⟨169, true, (57777/500000)⟩, ⟨68, false, (47223/250000)⟩, ⟨467, true, (15487/100000)⟩, ⟨578, true, (101189/1000000)⟩, ⟨478, true, (128741/1000000)⟩, ⟨468, true, (264059/1000000)⟩, ⟨167, true, (181261/1000000)⟩, ⟨156, true, (247897/1000000)⟩, ⟨134, false, (627999/1000000)⟩, ⟨568, true, (434051/1000000)⟩, ⟨359, true, (63789/125000)⟩, ⟨356, true, (445101/1000000)⟩, ⟨135, true, (1247/2000)⟩, ⟨125, false, (192069/250000)⟩, ⟨89, false, (182657/250000)⟩, ⟨89, true, (211637/500000)⟩, ⟨48, true, (209401/500000)⟩, ⟨39, false, (713137/1000000)⟩, ⟨39, true, (412209/1000000)⟩, ⟨36, false, (56369/250000)⟩, ⟨13, true, (78413/250000)⟩, ⟨34, true, (18531/40000)⟩, ⟨379, true, (9129/31250)⟩, ⟨689, true, (104729/500000)⟩, ⟨678, true, (120133/500000)⟩, ⟨469, true, (254897/1000000)⟩, ⟨369, true, (189359/1000000)⟩, ⟨367, true, (259101/1000000)⟩, ⟨47, true, (105451/500000)⟩, ⟨59, true, (212453/1000000)⟩, ⟨146, true, (2337/10000)⟩, ⟨237, true, (44741/125000)⟩, ⟨346, true, (268241/1000000)⟩, ⟨246, true, (159417/1000000)⟩, ⟨168, true, (32289/250000)⟩, ⟨358, true, (126713/1000000)⟩, ⟨147, true, (134429/1000000)⟩, ⟨578, false, (21863/100000)⟩, ⟨149, true, (37647/250000)⟩, ⟨139, true, (96331/500000)⟩, ⟨389, true, (5199/40000)⟩, ⟨138, true, (77961/500000)⟩, ⟨38, true, (115563/1000000)⟩, ⟨58, true, (358339/500000)⟩, ⟨35, true, (358339/500000)⟩, ⟨378, true, (55563/500000)⟩, ⟨67, true, (29207/250000)⟩, ⟨278, false, (274079/500000)⟩, ⟨78, false, (563703/1000000)⟩, ⟨579, false, (177381/1000000)⟩, ⟨237, false, (122301/250000)⟩, ⟨589, false, (1180799727/1953125000)⟩, ⟨158, false, (1218485353/1562500000)⟩, ⟨459, false, (90845128647/250000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨359, false, (168801/250000)⟩, ⟨135, false, (13246/15625)⟩, ⟨249, false, (41373/50000)⟩, ⟨239, false, (168801/250000)⟩, ⟨123, false, (145572463191/250000000000)⟩, ⟨235, false, (168801/250000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (2042934221/3906250000)⟩, ⟨345, true, (2379/15625)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (18304565629/125000000000)⟩, ⟨257, true, (93/1000)⟩, ⟨124, true, (150817046687/250000000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 21, 22, 23, 25, 26, 27, 29, 30, 32, 33, 34, 35, 39, 40, 42, 43, 44, 46, 47, 48, 49, 51, 54, 56, 57, 59, 60, 63, 64, 68, 69, 70, 78, 79, 81, 82, 86, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 104, 106, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,9, true⟩, [54, 30, 86, 52, 23, 28, 46], ⟨369, false, (372553/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 5,8, false⟩, [55, 31, 87, 53, 68, 44], ⟨568, false, (279379/500000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 2,1, false⟩, [68, 78, 85, 39, 67, 21], ⟨127, false, (15921/25000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [67, 35, 83, 5, 93, 29, 90], ⟨16, true, (123391/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,1, true⟩, [67, 35, 84, 43, 88, 86], ⟨126, true, (48007/500000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,8, false⟩, [2, 17, 86, 0, 90, 52, 56], ⟨368, true, (104921/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [6, 76, 39, 82, 75, 31], ⟨37, false, (296283/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [7, 77, 40, 83, 34, 75, 95], ⟨47, false, (69663/250000)⟩⟩]
def state28 : List Endpoint := [⟨47, false, (69663/250000)⟩, ⟨37, false, (296283/500000)⟩, ⟨368, true, (104921/1000000)⟩, ⟨126, true, (48007/500000)⟩, ⟨16, true, (123391/1000000)⟩, ⟨127, false, (15921/25000)⟩, ⟨568, false, (279379/500000)⟩, ⟨369, false, (372553/1000000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [8, 78, 41, 84, 58, 13], ⟨57, true, (38843/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [9, 79, 42, 85, 57, 76, 16], ⟨78, false, (139069/250000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,1, false⟩, [10, 80, 43, 86, 72, 85], ⟨137, false, (537281/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [11, 81, 44, 87, 11], ⟨367, false, (174873/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,9, false⟩, [12, 82, 45, 88, 73, 44], ⟨379, false, (407917/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 4,1, false⟩, [13, 83, 46, 89, 91, 73, 49], ⟨147, false, (11253/62500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [14, 84, 47, 90, 32, 27], ⟨157, true, (30253/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,9, false⟩, [15, 85, 48, 91, 31, 19], ⟨579, true, (134693/1000000)⟩⟩]
def state29 : List Endpoint := [⟨579, true, (134693/1000000)⟩, ⟨157, true, (30253/200000)⟩, ⟨147, false, (11253/62500)⟩, ⟨379, false, (407917/1000000)⟩, ⟨367, false, (174873/500000)⟩, ⟨137, false, (537281/1000000)⟩, ⟨78, false, (139069/250000)⟩, ⟨57, true, (38843/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 1,8, true⟩, [16, 86, 49, 92, 63, 74, 56], ⟨178, false, (459603/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 1,9, true⟩, [17, 87, 50, 93, 62, 88, 23], ⟨179, true, (22843/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 8,9, false⟩, [18, 88, 51, 94, 64, 75, 47], ⟨789, false, (167877/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [79, 4, 61, 93, 107, 24, 15], ⟨67, true, (24597/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 3,8, false⟩, [80, 5, 62, 94, 97, 61, 67], ⟨378, true, (7173/62500)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,3, false⟩, [80, 5, 93, 95, 48, 71, 45], ⟨37, true, (25453/50000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 0,8, false⟩, [81, 6, 94, 96, 44, 71, 43], ⟨78, true, (496181/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 3,1, true⟩, [82, 7, 95, 97, 101, 41, 68], ⟨137, true, (53171/125000)⟩⟩]
def state30 : List Endpoint := [⟨137, true, (53171/125000)⟩, ⟨78, true, (496181/1000000)⟩, ⟨37, true, (25453/50000)⟩, ⟨378, true, (7173/62500)⟩, ⟨67, true, (24597/200000)⟩, ⟨789, false, (167877/500000)⟩, ⟨179, true, (22843/200000)⟩, ⟨178, false, (459603/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def kept31 : List Endpoint := [⟨137, true, (53171/125000)⟩, ⟨78, true, (496181/1000000)⟩, ⟨37, true, (25453/50000)⟩, ⟨378, true, (7173/62500)⟩, ⟨67, true, (24597/200000)⟩, ⟨789, false, (167877/500000)⟩, ⟨179, true, (22843/200000)⟩, ⟨178, false, (459603/1000000)⟩, ⟨579, true, (134693/1000000)⟩, ⟨157, true, (30253/200000)⟩, ⟨147, false, (11253/62500)⟩, ⟨379, false, (407917/1000000)⟩, ⟨367, false, (174873/500000)⟩, ⟨137, false, (537281/1000000)⟩, ⟨78, false, (139069/250000)⟩, ⟨57, true, (38843/250000)⟩, ⟨47, false, (69663/250000)⟩, ⟨37, false, (296283/500000)⟩, ⟨368, true, (104921/1000000)⟩, ⟨126, true, (48007/500000)⟩, ⟨16, true, (123391/1000000)⟩, ⟨568, false, (279379/500000)⟩, ⟨369, false, (372553/1000000)⟩, ⟨356, false, (267873/500000)⟩, ⟨69, true, (60579/500000)⟩, ⟨236, true, (143367/1000000)⟩, ⟨36, true, (13101/125000)⟩, ⟨569, true, (132809/500000)⟩, ⟨169, true, (57777/500000)⟩, ⟨467, true, (15487/100000)⟩, ⟨578, true, (101189/1000000)⟩, ⟨478, true, (128741/1000000)⟩, ⟨468, true, (264059/1000000)⟩, ⟨156, true, (247897/1000000)⟩, ⟨134, false, (627999/1000000)⟩, ⟨568, true, (434051/1000000)⟩, ⟨356, true, (445101/1000000)⟩, ⟨89, false, (182657/250000)⟩, ⟨39, false, (713137/1000000)⟩, ⟨689, true, (104729/500000)⟩, ⟨369, true, (189359/1000000)⟩, ⟨47, true, (105451/500000)⟩, ⟨59, true, (212453/1000000)⟩, ⟨146, true, (2337/10000)⟩, ⟨346, true, (268241/1000000)⟩, ⟨168, true, (32289/250000)⟩, ⟨147, true, (134429/1000000)⟩, ⟨149, true, (37647/250000)⟩, ⟨278, false, (274079/500000)⟩, ⟨579, false, (177381/1000000)⟩, ⟨237, false, (122301/250000)⟩, ⟨589, false, (1180799727/1953125000)⟩, ⟨459, false, (90845128647/250000000000)⟩, ⟨145, false, (1863315779/3906250000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨45, false, (14368994147/25000000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨345, true, (2379/15625)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩]
theorem retainChecked31 : references state30 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 25, 26, 27, 28, 30, 32, 33, 34, 35, 37, 38, 39, 41, 44, 47, 53, 56, 58, 59, 60, 62, 64, 66, 68, 77, 79, 80, 81, 83, 84, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 109, 110, 111, 112, 113] = some kept31 := by decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(4,5,9), 7, 3,6, true⟩, [52, 8, 59, 61, 44, 36, 40], ⟨367, true, (284049/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 1,6, false⟩, [53, 9, 60, 62, 44, 34, 29], ⟨167, true, (193217/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,9), 7, 6,8, false⟩, [54, 10, 61, 63, 34, 37, 41], ⟨678, true, (35897/125000)⟩⟩, ⟨.polynomial 133, [5, 18, 66], ⟨35, true, (94679/125000)⟩⟩, ⟨.polynomial 75, [30, 24, 66], ⟨13, true, (321199/1000000)⟩⟩, ⟨.polynomial 134, [31, 9, 4], ⟨37, true, (255921/500000)⟩⟩, ⟨.polynomial 135, [32, 30, 46], ⟨39, true, (16613/40000)⟩⟩, ⟨.polynomial 76, [48, 22, 68], ⟨45, true, (229637/500000)⟩⟩]
def state31 : List Endpoint := [⟨45, true, (229637/500000)⟩, ⟨39, true, (16613/40000)⟩, ⟨37, true, (255921/500000)⟩, ⟨13, true, (321199/1000000)⟩, ⟨35, true, (94679/125000)⟩, ⟨678, true, (35897/125000)⟩, ⟨167, true, (193217/1000000)⟩, ⟨367, true, (284049/1000000)⟩] ++ kept31
theorem checked31 : replayWithCorners facts clauses kept31 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.polynomial 77, [77, 75, 40], ⟨48, true, (450059/1000000)⟩⟩, ⟨.polynomial 136, [24, 10, 39], ⟨58, true, (376371/500000)⟩⟩, ⟨.polynomial 78, [30, 77, 55], ⟨18, true, (345547/1000000)⟩⟩, ⟨.polynomial 79, [15, 78, 8], ⟨78, true, (503161/1000000)⟩⟩, ⟨.polynomial 79, [26, 16, 79], ⟨678, false, (340291/1000000)⟩⟩, ⟨.polynomial 137, [80, 37, 52], ⟨89, true, (6619/15625)⟩⟩, ⟨.polynomial 80, [39, 33, 76], ⟨123, true, (332381/1000000)⟩⟩, ⟨.polynomial 85, [78, 15, 24], ⟨135, true, (669633/1000000)⟩⟩]
def state32 : List Endpoint := [⟨135, true, (669633/1000000)⟩, ⟨123, true, (332381/1000000)⟩, ⟨89, true, (6619/15625)⟩, ⟨678, false, (340291/1000000)⟩, ⟨78, true, (503161/1000000)⟩, ⟨18, true, (345547/1000000)⟩, ⟨58, true, (376371/500000)⟩, ⟨48, true, (450059/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def steps33 : List Step := [⟨.polynomial 86, [79, 15, 73], ⟨356, true, (470049/1000000)⟩⟩, ⟨.polynomial 87, [78, 63, 26], ⟨145, true, (189347/500000)⟩⟩, ⟨.polynomial 88, [79, 47, 75], ⟨456, true, (34087/100000)⟩⟩, ⟨.polynomial 1, [80, 78, 27], ⟨459, true, (320693/1000000)⟩⟩, ⟨.polynomial 90, [77, 50, 17], ⟨568, true, (96273/200000)⟩⟩, ⟨.polynomial 2, [17, 89, 16, 63, 59], ⟨15, true, (38893/200000)⟩⟩, ⟨.polynomial 92, [14, 11, 13, 0, 76], ⟨14, true, (295721/1000000)⟩⟩, ⟨.polynomial 138, [1, 11, 38, 12, 77], ⟨17, true, (91/500)⟩⟩]
def state33 : List Endpoint := [⟨17, true, (91/500)⟩, ⟨14, true, (295721/1000000)⟩, ⟨15, true, (38893/200000)⟩, ⟨568, true, (96273/200000)⟩, ⟨459, true, (320693/1000000)⟩, ⟨456, true, (34087/100000)⟩, ⟨145, true, (189347/500000)⟩, ⟨356, true, (470049/1000000)⟩] ++ state32
theorem checked33 : replayWithCorners facts clauses state32 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 139, [14, 92, 66, 13, 61], ⟨15, true, (196293/1000000)⟩⟩, ⟨.polynomial 140, [10, 28, 91, 25, 75], ⟨138, true, (158841/1000000)⟩⟩, ⟨.polynomial 95, [91, 0, 90, 10, 60], ⟨358, true, (5507/40000)⟩⟩, ⟨.polynomial 141, [4, 8, 96, 9, 82], ⟨146, true, (236657/1000000)⟩⟩, ⟨.polynomial 142, [9, 75, 8, 0, 81], ⟨469, true, (133357/500000)⟩⟩, ⟨.polynomial 143, [10, 88, 90, 0, 81], ⟨467, true, (155499/1000000)⟩⟩, ⟨.polynomial 13, [22, 88, 5, 10, 83], ⟨59, true, (22151/100000)⟩⟩, ⟨.polynomial 144, [14, 91, 4, 12, 52], ⟨345, true, (162223/1000000)⟩⟩]
def state34 : List Endpoint := [⟨345, true, (162223/1000000)⟩, ⟨59, true, (22151/100000)⟩, ⟨467, true, (155499/1000000)⟩, ⟨469, true, (133357/500000)⟩, ⟨146, true, (236657/1000000)⟩, ⟨358, true, (5507/40000)⟩, ⟨138, true, (158841/1000000)⟩, ⟨15, true, (196293/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def kept35 : List Endpoint := [⟨345, true, (162223/1000000)⟩, ⟨59, true, (22151/100000)⟩, ⟨467, true, (155499/1000000)⟩, ⟨358, true, (5507/40000)⟩, ⟨17, true, (91/500)⟩, ⟨568, true, (96273/200000)⟩, ⟨456, true, (34087/100000)⟩, ⟨145, true, (189347/500000)⟩, ⟨356, true, (470049/1000000)⟩, ⟨135, true, (669633/1000000)⟩, ⟨89, true, (6619/15625)⟩, ⟨678, false, (340291/1000000)⟩, ⟨78, true, (503161/1000000)⟩, ⟨18, true, (345547/1000000)⟩, ⟨58, true, (376371/500000)⟩, ⟨48, true, (450059/1000000)⟩, ⟨39, true, (16613/40000)⟩, ⟨37, true, (255921/500000)⟩, ⟨167, true, (193217/1000000)⟩, ⟨367, true, (284049/1000000)⟩, ⟨137, true, (53171/125000)⟩, ⟨378, true, (7173/62500)⟩, ⟨67, true, (24597/200000)⟩, ⟨789, false, (167877/500000)⟩, ⟨179, true, (22843/200000)⟩, ⟨178, false, (459603/1000000)⟩, ⟨147, false, (11253/62500)⟩, ⟨379, false, (407917/1000000)⟩, ⟨367, false, (174873/500000)⟩, ⟨137, false, (537281/1000000)⟩, ⟨78, false, (139069/250000)⟩, ⟨47, false, (69663/250000)⟩, ⟨37, false, (296283/500000)⟩, ⟨368, true, (104921/1000000)⟩, ⟨16, true, (123391/1000000)⟩, ⟨369, false, (372553/1000000)⟩, ⟨356, false, (267873/500000)⟩, ⟨569, true, (132809/500000)⟩, ⟨478, true, (128741/1000000)⟩, ⟨134, false, (627999/1000000)⟩, ⟨369, true, (189359/1000000)⟩, ⟨47, true, (105451/500000)⟩, ⟨278, false, (274079/500000)⟩, ⟨579, false, (177381/1000000)⟩, ⟨589, false, (1180799727/1953125000)⟩, ⟨459, false, (90845128647/250000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨28, true, (177611776567/1000000000000)⟩]
theorem retainChecked35 : references state34 [0, 1, 2, 5, 8, 11, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 25, 26, 30, 31, 32, 35, 36, 37, 38, 39, 42, 43, 44, 45, 46, 48, 49, 50, 52, 54, 55, 59, 63, 66, 72, 73, 80, 81, 83, 84, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 98, 99, 100, 101, 102] = some kept35 := by decide +kernel

def steps35 : List Step := [⟨.polynomial 145, [22, 33, 57, 19, 11], ⟨36, true, (28887/250000)⟩⟩, ⟨.polynomial 146, [34, 38, 41, 6, 37], ⟨689, true, (55539/250000)⟩⟩, ⟨.polynomial 147, [19, 40, 43, 23, 32], ⟨347, true, (161969/1000000)⟩⟩, ⟨.polynomial 148, [20, 51, 25, 57, 31], ⟨57, true, (33761/200000)⟩⟩, ⟨.polynomial 149, [0, 25, 16, 58, 36], ⟨578, true, (55831/500000)⟩⟩, ⟨.polynomial 101, [36, 48, 1, 55, 57], ⟨79, false, (14507/40000)⟩⟩, ⟨.polynomial 102, [47, 30, 10, 56, 32], ⟨79, true, (45559/200000)⟩⟩, ⟨.polynomial 103, [19, 57, 0, 45, 30], ⟨47, true, (45343/200000)⟩⟩]
def state35 : List Endpoint := [⟨47, true, (45343/200000)⟩, ⟨79, true, (45559/200000)⟩, ⟨79, false, (14507/40000)⟩, ⟨578, true, (55831/500000)⟩, ⟨57, true, (33761/200000)⟩, ⟨347, true, (161969/1000000)⟩, ⟨689, true, (55539/250000)⟩, ⟨36, true, (28887/250000)⟩] ++ kept35
theorem checked35 : replayWithCorners facts clauses kept35 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 103, [20, 58, 1, 46, 39], ⟨789, true, (136587/500000)⟩⟩, ⟨.polynomial 103, [40, 32, 21, 59, 2], ⟨478, false, (205293/1000000)⟩⟩, ⟨.polynomial 150, [32, 5, 22, 58, 21], ⟨57, true, (177867/1000000)⟩⟩, ⟨.polynomial 151, [15, 2, 23, 35, 36], ⟨79, true, (116607/500000)⟩⟩, ⟨.polynomial 106, [9, 36, 32, 62, 38], ⟨379, true, (322461/1000000)⟩⟩, ⟨.polynomial 106, [40, 39, 33, 63, 37], ⟨347, false, (296681/1000000)⟩⟩, ⟨.polynomial 152, [68, 32, 34, 62, 42], ⟨157, true, (82243/500000)⟩⟩, ⟨.polynomial 24, [67, 39, 65, 0, 41], ⟨579, true, (143957/1000000)⟩⟩]
def state36 : List Endpoint := [⟨579, true, (143957/1000000)⟩, ⟨157, true, (82243/500000)⟩, ⟨347, false, (296681/1000000)⟩, ⟨379, true, (322461/1000000)⟩, ⟨79, true, (116607/500000)⟩, ⟨57, true, (177867/1000000)⟩, ⟨478, false, (205293/1000000)⟩, ⟨789, true, (136587/500000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 153, [18, 40, 66, 34, 42], ⟨679, true, (49611/250000)⟩⟩, ⟨.polynomial 154, [77, 38, 29, 73, 59], ⟨38, true, (15319/125000)⟩⟩, ⟨.polynomial 155, [33, 9, 28, 56, 48], ⟨489, true, (79763/250000)⟩⟩, ⟨.polynomial 156, [52, 10, 40, 17, 30], ⟨389, true, (9947/62500)⟩⟩, ⟨.polynomial 157, [36, 44, 78, 7, 14], ⟨139, true, (213483/1000000)⟩⟩, ⟨.polynomial 158, [79, 12, 31, 45, 15], ⟨189, true, (3179/15625)⟩⟩, ⟨.polynomial 159, [72, 0, 3, 46, 45], ⟨149, true, (20611/125000)⟩⟩, ⟨.polynomial 160, [71, 38, 18, 82, 28, 15, 34], ⟨45, true, (474219/1000000)⟩⟩]
def state37 : List Endpoint := [⟨45, true, (474219/1000000)⟩, ⟨149, true, (20611/125000)⟩, ⟨189, true, (3179/15625)⟩, ⟨139, true, (213483/1000000)⟩, ⟨389, true, (9947/62500)⟩, ⟨489, true, (79763/250000)⟩, ⟨38, true, (15319/125000)⟩, ⟨679, true, (49611/250000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def steps38 : List Step := [⟨.polynomial 161, [24, 58, 31, 23, 33, 83, 63], ⟨56, true, (50179/250000)⟩⟩, ⟨.polynomial 108, [49, 24, 12, 59, 4, 47, 54], ⟨69, true, (29497/200000)⟩⟩, ⟨.polynomial 162, [78, 0, 10, 85, 76, 1, 71], ⟨67, true, (62979/500000)⟩⟩, ⟨.polynomial 163, [78, 44, 30, 19, 82, 16, 57], ⟨345, true, (85709/500000)⟩⟩, ⟨.polynomial 164, [61, 16, 8, 1, 68, 40, 60], ⟨689, true, (29489/125000)⟩⟩, ⟨.polynomial 165, [1, 86, 35, 11, 37, 44, 75], ⟨346, true, (161699/500000)⟩⟩, ⟨.polynomial 166, [2, 42, 82, 12, 84, 45, 76], ⟨347, true, (167549/1000000)⟩⟩, ⟨.polynomial 167, [55, 13, 18, 44, 10, 43, 60], ⟨89, true, (86673/200000)⟩⟩]
def state38 : List Endpoint := [⟨89, true, (86673/200000)⟩, ⟨347, true, (167549/1000000)⟩, ⟨346, true, (161699/500000)⟩, ⟨689, true, (29489/125000)⟩, ⟨345, true, (85709/500000)⟩, ⟨67, true, (62979/500000)⟩, ⟨69, true, (29497/200000)⟩, ⟨56, true, (50179/250000)⟩] ++ state37
theorem checked38 : replayWithCorners facts clauses state37 steps38 = some state38 := by
  decide +kernel

def kept39 : List Endpoint := [⟨89, true, (86673/200000)⟩, ⟨347, true, (167549/1000000)⟩, ⟨346, true, (161699/500000)⟩, ⟨689, true, (29489/125000)⟩, ⟨345, true, (85709/500000)⟩, ⟨67, true, (62979/500000)⟩, ⟨56, true, (50179/250000)⟩, ⟨45, true, (474219/1000000)⟩, ⟨149, true, (20611/125000)⟩, ⟨389, true, (9947/62500)⟩, ⟨489, true, (79763/250000)⟩, ⟨679, true, (49611/250000)⟩, ⟨347, false, (296681/1000000)⟩, ⟨379, true, (322461/1000000)⟩, ⟨57, true, (177867/1000000)⟩, ⟨478, false, (205293/1000000)⟩, ⟨789, true, (136587/500000)⟩, ⟨47, true, (45343/200000)⟩, ⟨578, true, (55831/500000)⟩, ⟨36, true, (28887/250000)⟩, ⟨59, true, (22151/100000)⟩, ⟨568, true, (96273/200000)⟩, ⟨456, true, (34087/100000)⟩, ⟨356, true, (470049/1000000)⟩, ⟨135, true, (669633/1000000)⟩, ⟨678, false, (340291/1000000)⟩, ⟨78, true, (503161/1000000)⟩, ⟨58, true, (376371/500000)⟩, ⟨48, true, (450059/1000000)⟩, ⟨37, true, (255921/500000)⟩, ⟨179, true, (22843/200000)⟩, ⟨147, false, (11253/62500)⟩, ⟨137, false, (537281/1000000)⟩, ⟨78, false, (139069/250000)⟩, ⟨37, false, (296283/500000)⟩, ⟨368, true, (104921/1000000)⟩, ⟨369, false, (372553/1000000)⟩, ⟨478, true, (128741/1000000)⟩, ⟨369, true, (189359/1000000)⟩, ⟨589, false, (1180799727/1953125000)⟩, ⟨459, false, (90845128647/250000000000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked39 : references state38 [0, 1, 2, 3, 4, 5, 7, 8, 9, 12, 13, 15, 18, 19, 21, 22, 23, 24, 27, 31, 33, 37, 38, 40, 41, 43, 44, 46, 47, 49, 56, 58, 61, 62, 64, 65, 67, 70, 72, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91] = some kept39 := by decide +kernel

def steps39 : List Step := [⟨.polynomial 168, [16, 2, 3, 1, 11, 50, 25], ⟨349, true, (215001/500000)⟩⟩, ⟨.polynomial 169, [31, 5, 46, 25, 9, 50, 32], ⟨359, true, (269897/500000)⟩⟩, ⟨.polynomial 113, [9, 37, 48, 21, 30, 25, 43], ⟨346, true, (40843/125000)⟩⟩, ⟨.polynomial 170, [47, 22, 55, 26, 23, 51, 39], ⟨15, true, (201477/1000000)⟩⟩, ⟨.polynomial 171, [0, 17, 48, 33, 56, 53, 36], ⟨59, true, (45123/200000)⟩⟩, ⟨.polynomial 172, [10, 14, 31, 43, 56, 18, 30], ⟨39, true, (213513/500000)⟩⟩, ⟨.polynomial 173, [4, 59, 1, 3, 0, 28, 48], ⟨469, true, (158939/500000)⟩⟩, ⟨.polynomial 117, [3, 52, 51, 24, 59, 54, 38], ⟨59, true, (26921/100000)⟩⟩]
def state39 : List Endpoint := [⟨59, true, (26921/100000)⟩, ⟨469, true, (158939/500000)⟩, ⟨39, true, (213513/500000)⟩, ⟨59, true, (45123/200000)⟩, ⟨15, true, (201477/1000000)⟩, ⟨346, true, (40843/125000)⟩, ⟨359, true, (269897/500000)⟩, ⟨349, true, (215001/500000)⟩] ++ kept39
theorem checked39 : replayWithCorners facts clauses kept39 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 40, [35, 53, 8, 55, 0, 45, 47], ⟨47, true, (29973/125000)⟩⟩, ⟨.polynomial 174, [32, 37, 15, 59, 28, 55, 51], ⟨468, true, (284239/1000000)⟩⟩, ⟨.polynomial 119, [33, 55, 53, 9, 59, 3, 50], ⟨367, true, (38963/125000)⟩⟩, ⟨.polynomial 41, [54, 21, 29, 4, 32, 56, 51], ⟨678, true, (30253/100000)⟩⟩, ⟨.polynomial 175, [46, 3, 24], ⟨34, false, (649463/1000000)⟩⟩, ⟨.polynomial 176, [32, 19, 36], ⟨35, true, (786313/1000000)⟩⟩, ⟨.polynomial 177, [56, 28, 63], ⟨37, false, (576877/1000000)⟩⟩, ⟨.polynomial 52, [6, 29, 62], ⟨45, true, (510651/1000000)⟩⟩]
def state40 : List Endpoint := [⟨45, true, (510651/1000000)⟩, ⟨37, false, (576877/1000000)⟩, ⟨35, true, (786313/1000000)⟩, ⟨34, false, (649463/1000000)⟩, ⟨678, true, (30253/100000)⟩, ⟨367, true, (38963/125000)⟩, ⟨468, true, (284239/1000000)⟩, ⟨47, true, (29973/125000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def kept41 : List Endpoint := [⟨45, true, (510651/1000000)⟩, ⟨37, false, (576877/1000000)⟩, ⟨35, true, (786313/1000000)⟩, ⟨34, false, (649463/1000000)⟩, ⟨678, true, (30253/100000)⟩, ⟨367, true, (38963/125000)⟩, ⟨468, true, (284239/1000000)⟩, ⟨47, true, (29973/125000)⟩, ⟨346, true, (40843/125000)⟩, ⟨67, true, (62979/500000)⟩, ⟨57, true, (177867/1000000)⟩, ⟨478, false, (205293/1000000)⟩, ⟨36, true, (28887/250000)⟩, ⟨48, true, (450059/1000000)⟩, ⟨78, false, (139069/250000)⟩, ⟨58, false, (13009574323/15625000000)⟩, ⟨35, false, (13246/15625)⟩, ⟨567, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩]
theorem retainChecked41 : references state40 [0, 1, 2, 3, 4, 5, 6, 7, 13, 21, 30, 31, 35, 44, 49, 57, 58, 59, 65, 66, 67, 69] = some kept41 := by decide +kernel

def steps41 : List Step := [⟨.polynomial 178, [0, 13, 15], ⟨458, true, (128097/1000000)⟩⟩, ⟨.polynomial 53, [22, 21, 7], ⟨48, true, (470239/1000000)⟩⟩, ⟨.polynomial 179, [9, 16, 13], ⟨48, false, (104357/200000)⟩⟩, ⟨.polynomial 180, [12, 23, 7], ⟨78, true, (32593/62500)⟩⟩, ⟨.polynomial 60, [22, 9, 21], ⟨356, true, (62213/125000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 0,5, true⟩, [8, 13, 26, 17, 7, 5], ⟨56, true, (203447/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 0,7, false⟩, [22, 1, 0, 18, 7, 16], ⟨67, false, (5413/40000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [23, 2, 1, 19, 5, 26, 6], ⟨468, true, (319257/1000000)⟩⟩]
def state41 : List Endpoint := [⟨468, true, (319257/1000000)⟩, ⟨67, false, (5413/40000)⟩, ⟨56, true, (203447/1000000)⟩, ⟨356, true, (62213/125000)⟩, ⟨78, true, (32593/62500)⟩, ⟨48, false, (104357/200000)⟩, ⟨48, true, (470239/1000000)⟩, ⟨458, true, (128097/1000000)⟩] ++ kept41
theorem checked41 : replayWithCorners facts clauses kept41 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 0,7, true⟩, [5, 0, 28, 29, 15, 4], ⟨67, true, (33921/250000)⟩⟩]
def state42 : List Endpoint := [⟨67, true, (33921/250000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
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
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS
  have hx := p.domain.area_vars
  have hr := clauses_hold p hbox hs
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
  have hstate18 := replayWithCorners_sound hs hx hr hstate17 checked18
  have hkept19 := retain_endpoints hstate18 retainChecked19
  have hstate19 := replayWithCorners_sound hs hx hr hkept19 checked19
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
  have hkept41 := retain_endpoints hstate40 retainChecked41
  have hstate41 := replayWithCorners_sound hs hx hr hkept41 checked41
  have hstate42 := replayWithCorners_sound hs hx hr hstate41 checked42
  exact false_of_endpoints (index := areaIndex (0,6,7))
    (l := 0) (u := 2) (low := (33921/250000)) (high := (5413/40000))
    hstate42 (by decide +kernel) (by decide +kernel) (by norm_num)


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .lowy a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hEQS : OrientHolds true (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmmp.bounds_hold p hc  hEHQ hACP hAPR hBHP hBPS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBHP hBPS hCFQ hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionLowy.Rmpmmppp
