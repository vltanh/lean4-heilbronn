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
public import Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.ABEFgoodBoundsRmpmpmppp

/-! The scalar contradiction of the AB/EF route Rmpmpmpppm. -/

@[expose] public section

noncomputable section
namespace Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmpppm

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

def facts : List SFact := [Bracket.fact (2,5,7) false, Bracket.fact (0,4,6) false, Bracket.fact (6,9,3) false, Bracket.fact (7,8,5) true, Bracket.fact (6,8,1) true, Bracket.fact (6,8,9) true, Bracket.fact (1,7,8) false, Bracket.fact (5,6,8) true, Bracket.fact (4,6,9) false, Bracket.fact (4,1,6) true, Bracket.fact (3,5,6) true, Bracket.fact (2,7,9) true, Bracket.fact (2,7,8) false, Bracket.fact (2,6,8) false, Bracket.fact (2,1,7) false, Bracket.fact (0,7,9) true, Bracket.fact (0,7,8) false, Bracket.fact (0,6,9) true, Bracket.fact (0,4,7) true, Bracket.fact (0,3,7) true, Bracket.fact (4,1,7) false, Bracket.fact (0,3,6) true, Bracket.fact (0,6,8) false, Bracket.fact (2,5,6) true, Bracket.fact (2,1,6) false, Bracket.fact (2,6,9) true, Bracket.fact (3,5,7) true, Bracket.fact (3,7,9) true, Bracket.fact (4,7,9) false] ++ base

theorem signs_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : AllHold (SFact.Holds W) facts := by
  have hP := p.lower_in_radial_octagon
  have hQ := p.upper_in_radial_octagon
  let tb0 := Bracket.fact (4,1,7) false :: Bracket.fact (0,3,6) true :: Bracket.fact (0,6,8) false :: Bracket.fact (2,5,6) true :: Bracket.fact (2,1,6) false :: Bracket.fact (2,6,9) true :: Bracket.fact (3,5,7) true :: Bracket.fact (3,7,9) true :: Bracket.fact (4,7,9) false :: base
  have ht0 : AllHold (SFact.Holds W) tb0 := by
    exact List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,1,7) false hEHQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,3,6) true hACP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (0,6,8) false hAPR, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,5,6) true hBFP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,1,6) false hBHP, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (2,6,9) true hBPS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,5,7) true hCFQ, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (3,7,9) true hCQS, List.forall_mem_cons.mpr ⟨Bracket.fact_intro (4,7,9) false hEQS, base_holds p.toMixedPlacement hc⟩⟩⟩⟩⟩⟩⟩⟩⟩
  have hf0 : SFact.Holds W (Bracket.fact (0,3,7) true) := by
    apply Bracket.fact_intro (0,3,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 3) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 7 false
            [(-1,[2, 9]), (1,[0, 2]), (-1,[0, 8])] ((-346206256651/1000000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb1 := (Bracket.fact (0,3,7) true) :: tb0
  have ht1 : AllHold (SFact.Holds W) tb1 :=
    List.forall_mem_cons.mpr ⟨hf0,ht0⟩
  have hf1 : SFact.Holds W (Bracket.fact (0,4,7) true) := by
    apply Bracket.fact_intro (0,4,7) true
    have hl := p.domain.abs_clearance (a := 0) (b := 4) (c := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 4 7 false
            [(-1,[9]), (1,[0]), (1,[3, 8]), (-1,[0, 8])] ((18109732907/250000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb2 := (Bracket.fact (0,4,7) true) :: tb1
  have ht2 : AllHold (SFact.Holds W) tb2 :=
    List.forall_mem_cons.mpr ⟨hf1,ht1⟩
  have hf2 : SFact.Holds W (Bracket.fact (0,6,9) true) := by
    apply Bracket.fact_intro (0,6,9) true
    have hl := p.domain.abs_clearance (a := 0) (b := 6) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 6 9 false
            [(-1,[6, 13]), (1,[0, 6]), (1,[7, 12]), (-1,[0, 12])] ((8576989273/100000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 7 8 true
            [(1,[8, 11]), (-1,[0, 8]), (-1,[9, 10]), (1,[0, 10])] ((-38400639251/200000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 7 9 false
            [(-1,[8, 13]), (1,[0, 8]), (1,[9, 12]), (-1,[0, 12])] ((10432109103939/125500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 1 7 true
            [(-1,[1, 9]), (-1,[5, 8]), (1,[1, 5])] ((-296802401227/1000000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 6 8 true
            [(1,[6, 11]), (-1,[1, 11]), (-1,[7, 10]), (1,[1, 7])] ((-1772227651/62500000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 7 8 true
            [(1,[8, 11]), (-1,[1, 11]), (-1,[9, 10]), (1,[1, 9])] ((-66330201987/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 7 9 false
            [(-1,[8, 13]), (1,[1, 13]), (1,[9, 12]), (-1,[1, 9])] ((844005119739/12550000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 5 6 false
            [(-1,[4, 7]), (1,[2, 7]), (1,[6]), (-1,[2])] ((-4021578113/31250000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb10 := (Bracket.fact (3,5,6) true) :: tb9
  have ht10 : AllHold (SFact.Holds W) tb10 :=
    List.forall_mem_cons.mpr ⟨hf9,ht9⟩
  have hf10 : SFact.Holds W (Bracket.fact (4,1,6) true) := by
    apply Bracket.fact_intro (4,1,6) true
    have hl := p.domain.abs_clearance (a := 4) (b := 1) (c := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 1 6 false
            [(1,[7]), (1,[5, 6]), (-1,[5]), (-1,[3, 6])] ((-771/40000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 6 9 true
            [(1,[6, 13]), (-1,[3, 6]), (-1,[13]), (-1,[7, 12]), (1,[7]), (1,[3, 12])] ((-36424684361/500000000000))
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
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 5 6 8 false
            [(-1,[6, 11]), (1,[6]), (1,[4, 11]), (1,[7, 10]), (-1,[4, 7]), (-1,[10])] ((-21510909089/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb13 := (Bracket.fact (5,6,8) true) :: tb12
  have ht13 : AllHold (SFact.Holds W) tb13 :=
    List.forall_mem_cons.mpr ⟨hf12,ht12⟩
  have hf13 : SFact.Holds W (Bracket.fact (1,7,8) false) := by
    apply Bracket.fact_intro (1,7,8) false
    have hl := p.domain.abs_clearance (a := 1) (b := 7) (c := 8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 1 7 8 true
            [(1,[8, 11]), (-1,[5, 8]), (-1,[9, 10]), (1,[5, 10])] ((-4567675729/100000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling false hl hu (by norm_num)
  let tb14 := (Bracket.fact (1,7,8) false) :: tb13
  have ht14 : AllHold (SFact.Holds W) tb14 :=
    List.forall_mem_cons.mpr ⟨hf13,ht13⟩
  have hf14 : SFact.Holds W (Bracket.fact (6,8,9) true) := by
    apply Bracket.fact_intro (6,8,9) true
    have hl := p.domain.abs_clearance (a := 6) (b := 8) (c := 9)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hu := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 6 8 9 false
            [(-1,[10, 13]), (1,[7, 10]), (1,[6, 13]), (1,[11, 12]), (-1,[6, 11]), (-1,[7, 12])] ((9504823391/125000000000))
            (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
            (by decide +kernel) (by decide +kernel) hbox
    exact orient_of_opposite_ceiling true hl hu (by norm_num)
  let tb15 := (Bracket.fact (6,8,9) true) :: tb14
  have ht15 : AllHold (SFact.Holds W) tb15 :=
    List.forall_mem_cons.mpr ⟨hf14,ht14⟩
  let tb18 := (Bracket.fact (6,9,3) false) :: (Bracket.fact (7,8,5) true) :: (Bracket.fact (6,8,1) true) :: tb15
  have ht18 : AllHold (SFact.Holds W) tb18 :=
    applyExtremeSteps_sound p.toMixedPlacement.toPlacement hP hQ (steps := [⟨7, .hull 4, .central false, .hull 3, false, true⟩, ⟨5, .hull 6, .central true, .hull 5, false, true⟩, ⟨2, .central false, .hull 4, .hull 5, false, false⟩]) ht15 (by rfl)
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
  exact ht20

def seeds : List Endpoint := [⟨149, false, (435629/1000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨456, false, (491227893641/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨129, false, (125512046917/250000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨14, false, (9341/12500)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨13, false, (2009258441/3125000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨29, false, (225365840309/500000000000)⟩, ⟨27, false, (133694198536951/251000000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨169, true, (93/1000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨478, true, (93/1000)⟩, ⟨149, true, (279/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨368, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨358, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨356, true, (279/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨347, true, (131076491161/1000000000000)⟩, ⟨346, true, (172143193987/1000000000000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨289, true, (279/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨129, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨259, true, (279/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨125, true, (4659113629/12500000000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨123, true, (279/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨16, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨48, true, (279/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨45, true, (279/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (25169419/64000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨25, true, (279/1000)⟩, ⟨24, true, (279/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem seeds_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X)) (hs : AllHold (SFact.Holds W) facts) :
    ∀ v ∈ seeds, Endpoint.Holds (areaVars W) v := by
  simp only [seeds,List.forall_mem_cons]
  exact ⟨cap_seed hs (4,1,9) false (435629/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 1 9 false
              [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12])] ((435629/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,9) true (357739193317/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 5 9 true
              [(1,[4, 13]), (-1,[3, 4]), (-1,[13]), (-1,[12]), (1,[]), (1,[3, 12])] ((357739193317/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,7) true (202519829707/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 5 7 true
              [(1,[4, 9]), (-1,[3, 4]), (-1,[9]), (-1,[8]), (1,[]), (1,[3, 8])] ((202519829707/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,6) true (491227893641/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 5 6 true
              [(1,[4, 7]), (-1,[3, 4]), (-1,[7]), (-1,[6]), (1,[]), (1,[3, 6])] ((491227893641/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (4,5,1) true (435629/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 4 5 1 true
              [(1,[4, 5]), (-1,[3, 4]), (-1,[5]), (1,[])] ((435629/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,1,9) false (668476660917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 1 9 false
              [(1,[2, 13]), (1,[5, 12]), (-1,[2, 5])] ((668476660917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (3,5,1) true (215101/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 5 1 true
              [(1,[4, 5]), (-1,[2, 5]), (1,[2])] ((215101/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,1,9) false (125512046917/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 1 9 false
              [(1,[1, 13]), (1,[5, 12]), (-1,[1, 5])] ((125512046917/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,9) true (875549/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 4 9 true
              [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3])] ((875549/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,1) true (215887002681/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 4 1 true
              [(1,[5]), (-1,[1, 5]), (1,[1, 3])] ((215887002681/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,4,5) true (7840886371/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 4 5 true
              [(1,[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])] ((7840886371/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,9) true (735953/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 3 9 true
              [(1,[2, 13]), (-1,[1, 13])] ((735953/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,1) true (321478253507/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 3 1 true
              [(1,[2, 5]), (-1,[1, 5])] ((321478253507/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,5) true (735953/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 3 5 true
              [(1,[2]), (-1,[1])] ((735953/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (2,3,4) true (291644190793/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 3 4 true
              [(1,[2, 3]), (-1,[1, 3])] ((291644190793/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,5,8) false (436821/500000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 5 8 false
              [(-1,[4, 11]), (1,[0, 4]), (1,[10]), (-1,[0, 10])] ((436821/500000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,9) true (819130844137/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 4 9 true
              [(1,[13]), (-1,[0]), (-1,[3, 12]), (1,[0, 12])] ((819130844137/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,8) false (166551/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 4 8 false
              [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10])] ((166551/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,1) true (9341/12500) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 4 1 true
              [(1,[5]), (-1,[0])] ((9341/12500))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,4,5) true (626440165177/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 4 5 true
              [(1,[]), (-1,[0]), (-1,[3, 4]), (1,[0, 4])] ((626440165177/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,9) true (408716527933/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 9 true
              [(1,[2, 13]), (-1,[0, 2]), (1,[0, 12])] ((408716527933/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,1) true (2009258441/3125000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 1 true
              [(1,[2, 5]), (-1,[0, 2])] ((2009258441/3125000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,5) true (215101/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 5 true
              [(1,[2]), (-1,[0, 2]), (1,[0, 4])] ((215101/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,3,4) true (188592168499/250000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 4 true
              [(1,[2, 3]), (-1,[0, 2]), (1,[0])] ((188592168499/250000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,9) true (225365840309/500000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 2 9 true
              [(1,[1, 13]), (-1,[0, 1]), (1,[0, 12])] ((225365840309/500000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,7) true (133694198536951/251000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 2 7 true
              [(1,[1, 9]), (-1,[0, 1]), (1,[0, 8])] ((133694198536951/251000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,5) true (627216984917/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 2 5 true
              [(1,[1]), (-1,[0, 1]), (1,[0, 4])] ((627216984917/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cap_seed hs (0,2,4) true (124347819271/200000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 2 4 true
              [(1,[1, 3]), (-1,[0, 1]), (1,[0])] ((124347819271/200000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      exact hh),
    cost_seed p.domain hs (1,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,6,7) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (5,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (4,7,8) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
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
    floor_seed hs (3,5,1) true (71257224431/125000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 5 1 false
              [(-1,[4, 5]), (1,[2, 5]), (-1,[2])] ((-71257224431/125000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (3,4,8) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (3,4,7) true (131076491161/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 4 7 false
              [(-1,[9]), (1,[2, 9]), (1,[3, 8]), (-1,[2, 3])] ((-131076491161/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,6) true (172143193987/1000000000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 4 6 false
              [(-1,[7]), (1,[2, 7]), (1,[3, 6]), (-1,[2, 3])] ((-172143193987/1000000000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,1) true (564371/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 4 1 false
              [(-1,[5]), (1,[2, 5]), (-1,[2, 3])] ((-564371/1000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    floor_seed hs (3,4,5) true (34899/250000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 3 4 5 false
              [(-1,[]), (1,[2]), (1,[3, 4]), (-1,[2, 3])] ((-34899/250000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,8,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,9) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,6,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,9) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,1,6) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,9) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,7) false [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (2,5,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,5,1) true (4659113629/12500000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 5 1 false
              [(-1,[4, 5]), (1,[1, 5]), (-1,[1])] ((-4659113629/12500000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (2,4,9) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (2,4,1) true (564371/1000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 2 4 1 false
              [(-1,[5]), (1,[1, 5]), (-1,[1, 3])] ((-564371/1000000))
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
    cost_seed p.domain hs (0,4,5) true [7] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,1) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,3,5) true [6, 7] (347/500) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    floor_seed hs (0,3,4) true (25169419/64000000) (by decide) (by decide +kernel) (by
      have hh := unsigned_le_of_corners (a := a) (h := h) (b := b) (c := c) (e := e) (f := f) (X := X) BoundsRmpmpmppp.Stage1.terminalBox 0 3 4 false
              [(-1,[2, 3]), (1,[0, 2]), (-1,[0])] ((-25169419/64000000))
              (by norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sixConfig,nConfig,sarea]; ring)
              (by decide +kernel) (by decide +kernel) hbox
      norm_num [sgArea,Bracket.eval,vertices,sixConfig,nConfig] at hh ⊢
      linarith only [hh]),
    cost_seed p.domain hs (0,2,7) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,6) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,1) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,5) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,4) true [6] (279/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    cost_seed p.domain hs (0,2,3) true [] (93/1000) (by decide +kernel) (by decide) (by decide +kernel) (by norm_num [OneCorner.Pentagon.triangleCost,OneCorner.Pentagon.σ]),
    List.forall_mem_nil _⟩

namespace C0
def rel : Relation := Relation.fan (2,4,5) 7
def clause : Clause := [[(1,[245]), (-1,[247]), (-1,[457]), (-1,[257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C0

namespace C1
def rel : Relation := Relation.fan (3,4,9) 7
def clause : Clause := [[(1,[349]), (-1,[347]), (-1,[479]), (-1,[379])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C1

namespace C2
def rel : Relation := Relation.fan (4,5,1) 7
def clause : Clause := [[(1,[145]), (-1,[457]), (-1,[157]), (-1,[147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C2

namespace C3
def rel : Relation := Relation.fan (4,1,9) 7
def clause : Clause := [[(1,[149]), (-1,[147]), (-1,[179]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C3

namespace C4
def rel : Relation := Relation.plucker ⟨0,4,5,6,8⟩
def clause : Clause := [[(-1,[45, 68]), (-1,[46, 58]), (1,[48, 56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C4

namespace C5
def rel : Relation := Relation.plucker ⟨2,0,4,1,9⟩
def clause : Clause := [[(-1,[24, 129]), (-1,[12, 249]), (1,[29, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.plucker ⟨4,2,1,7,9⟩
def clause : Clause := [[(-1,[124, 479]), (1,[247, 149]), (-1,[249, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C8

namespace C9
def rel : Relation := Relation.plucker ⟨4,3,1,7,9⟩
def clause : Clause := [[(-1,[134, 479]), (1,[347, 149]), (-1,[349, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C9

namespace C10
def rel : Relation := Relation.plucker ⟨5,0,2,3,7⟩
def clause : Clause := [[(-1,[25, 357]), (-1,[35, 257]), (1,[57, 235])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C10

namespace C11
def rel : Relation := Relation.plucker ⟨5,2,3,1,7⟩
def clause : Clause := [[(1,[235, 157]), (-1,[125, 357]), (-1,[257, 135])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C11

namespace C12
def rel : Relation := Relation.plucker ⟨1,0,3,4,9⟩
def clause : Clause := [[(-1,[13, 149]), (1,[14, 139]), (-1,[19, 134])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C12

namespace C13
def rel : Relation := Relation.plucker ⟨1,0,3,5,9⟩
def clause : Clause := [[(-1,[13, 159]), (1,[15, 139]), (-1,[19, 135])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C13

namespace C14
def rel : Relation := Relation.plucker ⟨8,0,3,4,5⟩
def clause : Clause := [[(-1,[38, 458]), (1,[48, 358]), (-1,[58, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C14

namespace C15
def rel : Relation := Relation.plucker ⟨9,0,2,4,1⟩
def clause : Clause := [[(-1,[29, 149]), (1,[49, 129]), (-1,[19, 249])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C15

namespace C16
def rel : Relation := Relation.six 0 5 2 3 1 8
def clause : Clause := [[(-1,[123, 58]), (-1,[138, 25]), (1,[128, 35]), (-1,[238, 15])]]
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
def rel : Relation := Relation.six 2 5 4 1 7 9
def clause : Clause := [[(-1,[147, 259]), (1,[179, 245]), (-1,[479, 125]), (-1,[149, 257])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C19

namespace C20
def rel : Relation := Relation.six 2 6 4 1 7 9
def clause : Clause := [[(-1,[147, 269]), (1,[179, 246]), (-1,[479, 126]), (-1,[149, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C20

namespace C21
def rel : Relation := Relation.six 2 9 3 4 1 6
def clause : Clause := [[(-1,[134, 269]), (1,[146, 239]), (-1,[136, 249]), (-1,[346, 129])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C21

namespace C22
def rel : Relation := Relation.six 3 1 0 4 6 8
def clause : Clause := [[(-1,[46, 138]), (1,[468, 13]), (-1,[68, 134]), (-1,[48, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C22

namespace C23
def rel : Relation := Relation.six 3 1 2 5 6 9
def clause : Clause := [[(-1,[256, 139]), (1,[569, 123]), (-1,[269, 135]), (-1,[259, 136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C23

namespace C24
def rel : Relation := Relation.six 4 1 2 3 5 7
def clause : Clause := [[(-1,[235, 147]), (-1,[357, 124]), (-1,[257, 134]), (1,[237, 145])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C24

namespace C25
def rel : Relation := Relation.six 4 1 3 5 6 7
def clause : Clause := [[(-1,[356, 147]), (-1,[567, 134]), (1,[367, 145]), (-1,[357, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C25

namespace C26
def rel : Relation := Relation.six 4 1 5 6 7 9
def clause : Clause := [[(-1,[567, 149]), (1,[679, 145]), (-1,[579, 146]), (-1,[569, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C26

namespace C27
def rel : Relation := Relation.six 4 7 0 3 5 1
def clause : Clause := [[(-1,[35, 147]), (1,[135, 47]), (-1,[15, 347]), (-1,[13, 457])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C27

namespace C28
def rel : Relation := Relation.six 4 7 2 1 8 9
def clause : Clause := [[(-1,[128, 479]), (1,[189, 247]), (-1,[289, 147]), (-1,[129, 478])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C28

namespace C29
def rel : Relation := Relation.six 5 7 3 1 6 9
def clause : Clause := [[(-1,[136, 579]), (-1,[169, 357]), (1,[369, 157]), (-1,[139, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C29

namespace C30
def rel : Relation := Relation.six 6 7 0 3 5 1
def clause : Clause := [[(1,[35, 167]), (-1,[135, 67]), (-1,[15, 367]), (-1,[13, 567])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C30

namespace C31
def rel : Relation := Relation.six 7 9 0 3 5 1
def clause : Clause := [[(-1,[35, 179]), (1,[135, 79]), (-1,[15, 379]), (-1,[13, 579])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C31

namespace C32
def rel : Relation := Relation.affine (0,2,4,6)
def clause : Clause := [[(1,[24]), (-1,[46]), (-1,[26]), (-1,[246])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C32

namespace C33
def rel : Relation := Relation.affine (0,3,5,7)
def clause : Clause := [[(1,[35]), (-1,[57]), (-1,[37]), (-1,[357])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (2,4,7,9)
def clause : Clause := [[(-1,[247]), (-1,[279]), (1,[249]), (-1,[479])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C39

namespace C40
def rel : Relation := Relation.affine (2,5,6,9)
def clause : Clause := [[(-1,[256]), (-1,[269]), (1,[259]), (-1,[569])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C40

namespace C41
def rel : Relation := Relation.affine (2,1,6,7)
def clause : Clause := [[(-1,[126]), (-1,[267]), (1,[127]), (-1,[167])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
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
def rel : Relation := Relation.affine (4,5,1,7)
def clause : Clause := [[(1,[145]), (-1,[147]), (-1,[457]), (-1,[157])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C45

namespace C46
def rel : Relation := Relation.affine (4,1,7,9)
def clause : Clause := [[(-1,[147]), (-1,[479]), (1,[149]), (-1,[179])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C46

namespace C47
def rel : Relation := Relation.supportPent (0,2,3,8,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C47

namespace C48
def rel : Relation := Relation.supportPent (5,9,1,0,2) true
def clause : Clause := [(rel.index facts true).getD []]
end C48

namespace C49
def rel : Relation := Relation.supportPent (2,0,1,9,7) false
def clause : Clause := [(rel.index facts true).getD []]
end C49

namespace C50
def rel : Relation := Relation.supportPent (0,1,9,7,3) false
def clause : Clause := [(rel.index facts true).getD []]
end C50

namespace C51
def rel : Relation := Relation.supportPent (2,3,8,4,5) true
def clause : Clause := [(rel.index facts true).getD []]
end C51

namespace C52
def rel : Relation := Relation.fan (0,2,4) 6
def clause : Clause := [[(1,[24]), (-1,[26]), (-1,[246]), (-1,[46])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C52

namespace C53
def rel : Relation := Relation.fan (0,2,5) 6
def clause : Clause := [[(1,[25]), (-1,[26]), (-1,[256]), (-1,[56])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C53

namespace C54
def rel : Relation := Relation.fan (0,2,7) 6
def clause : Clause := [[(1,[27]), (-1,[26]), (-1,[267]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C54

namespace C55
def rel : Relation := Relation.fan (0,3,4) 6
def clause : Clause := [[(1,[34]), (-1,[36]), (-1,[346]), (-1,[46])]]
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
def rel : Relation := Relation.fan (2,5,1) 6
def clause : Clause := [[(1,[125]), (-1,[256]), (-1,[156]), (-1,[126])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C61

namespace C62
def rel : Relation := Relation.fan (2,5,9) 6
def clause : Clause := [[(1,[259]), (-1,[256]), (-1,[569]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C62

namespace C63
def rel : Relation := Relation.fan (4,5,6) 7
def clause : Clause := [[(1,[456]), (-1,[457]), (-1,[567]), (-1,[467])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C63

namespace C64
def rel : Relation := Relation.fan (5,6,8) 7
def clause : Clause := [[(1,[568]), (-1,[567]), (-1,[678]), (-1,[578])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C64

namespace C65
def rel : Relation := Relation.plucker ⟨0,3,5,1,9⟩
def clause : Clause := [[(-1,[35, 19]), (-1,[13, 59]), (1,[39, 15])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C65

namespace C66
def rel : Relation := Relation.plucker ⟨5,0,3,6,7⟩
def clause : Clause := [[(-1,[35, 567]), (-1,[56, 357]), (1,[57, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C66

namespace C67
def rel : Relation := Relation.plucker ⟨1,3,4,6,9⟩
def clause : Clause := [[(-1,[134, 169]), (-1,[136, 149]), (1,[139, 146])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C67

namespace C68
def rel : Relation := Relation.plucker ⟨6,2,4,5,9⟩
def clause : Clause := [[(1,[246, 569]), (-1,[256, 469]), (-1,[269, 456])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C68

namespace C69
def rel : Relation := Relation.six 2 4 0 3 1 9
def clause : Clause := [[(-1,[13, 249]), (-1,[139, 24]), (-1,[19, 234]), (1,[39, 124])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C69

namespace C70
def rel : Relation := Relation.six 2 5 0 4 7 9
def clause : Clause := [[(-1,[47, 259]), (-1,[479, 25]), (1,[79, 245]), (-1,[49, 257])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C70

namespace C71
def rel : Relation := Relation.six 3 5 0 4 6 8
def clause : Clause := [[(-1,[46, 358]), (1,[468, 35]), (-1,[68, 345]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C71

namespace C72
def rel : Relation := Relation.six 3 6 0 5 1 9
def clause : Clause := [[(1,[15, 369]), (-1,[159, 36]), (-1,[19, 356]), (-1,[59, 136])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C72

namespace C73
def rel : Relation := Relation.six 4 7 0 3 1 9
def clause : Clause := [[(-1,[13, 479]), (1,[139, 47]), (-1,[19, 347]), (-1,[39, 147])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C73

namespace C74
def rel : Relation := Relation.affine (0,3,6,7)
def clause : Clause := [[(-1,[36]), (-1,[67]), (1,[37]), (-1,[367])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C74

namespace C75
def rel : Relation := Relation.affine (2,3,6,9)
def clause : Clause := [[(-1,[236]), (-1,[269]), (1,[239]), (-1,[369])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C75

namespace C76
def rel : Relation := Relation.affine (2,4,6,9)
def clause : Clause := [[(-1,[246]), (-1,[269]), (1,[249]), (-1,[469])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C76

namespace C77
def rel : Relation := Relation.supportPent (9,1,0,6,4) true
def clause : Clause := [(rel.index facts true).getD []]
end C77

namespace C78
def rel : Relation := Relation.supportPent (4,6,0,1,9) false
def clause : Clause := [(rel.index facts true).getD []]
end C78

namespace C79
def rel : Relation := Relation.fan (2,3,9) 6
def clause : Clause := [[(1,[239]), (-1,[236]), (-1,[369]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C79

namespace C80
def rel : Relation := Relation.fan (2,4,9) 7
def clause : Clause := [[(1,[249]), (-1,[247]), (-1,[479]), (-1,[279])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C80

namespace C81
def rel : Relation := Relation.fan (2,7,9) 6
def clause : Clause := [[(1,[279]), (-1,[267]), (-1,[679]), (-1,[269])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C81

namespace C82
def rel : Relation := Relation.plucker ⟨2,3,6,7,9⟩
def clause : Clause := [[(1,[236, 279]), (-1,[237, 269]), (-1,[239, 267])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C82

namespace C83
def rel : Relation := Relation.plucker ⟨4,0,1,7,9⟩
def clause : Clause := [[(-1,[14, 479]), (1,[47, 149]), (-1,[49, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C83

namespace C84
def rel : Relation := Relation.plucker ⟨6,2,1,7,9⟩
def clause : Clause := [[(1,[126, 679]), (-1,[267, 169]), (-1,[269, 167])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C84

namespace C85
def rel : Relation := Relation.six 3 6 0 4 5 8
def clause : Clause := [[(-1,[45, 368]), (-1,[458, 36]), (1,[58, 346]), (-1,[48, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C85

namespace C86
def rel : Relation := Relation.fan (0,3,7) 6
def clause : Clause := [[(1,[37]), (-1,[36]), (-1,[367]), (-1,[67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C86

namespace C87
def rel : Relation := Relation.plucker ⟨3,2,4,8,9⟩
def clause : Clause := [[(1,[234, 389]), (-1,[238, 349]), (-1,[239, 348])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C87

namespace C88
def rel : Relation := Relation.plucker ⟨7,0,3,5,6⟩
def clause : Clause := [[(-1,[37, 567]), (1,[57, 367]), (-1,[67, 357])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C88

namespace C89
def rel : Relation := Relation.six 4 1 2 5 7 9
def clause : Clause := [[(-1,[257, 149]), (-1,[579, 124]), (1,[279, 145]), (-1,[259, 147])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C89

namespace C90
def rel : Relation := Relation.six 4 6 0 2 1 9
def clause : Clause := [[(-1,[12, 469]), (-1,[129, 46]), (-1,[19, 246]), (1,[29, 146])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C90

namespace C91
def rel : Relation := Relation.affine (4,5,7,9)
def clause : Clause := [[(1,[457]), (-1,[479]), (-1,[459]), (1,[579])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C91

namespace C92
def terms : SignedPoly := [(1,[]),(-1,[(1,3,4)]),(-1,[(1,4,5)])]
def clause : Clause := [(terms.index facts).getD []]
end C92

namespace C93
def rel : Relation := Relation.fan (0,3,5) 7
def clause : Clause := [[(1,[35]), (-1,[37]), (-1,[357]), (-1,[57])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C93

namespace C94
def rel : Relation := Relation.plucker ⟨6,0,3,5,8⟩
def clause : Clause := [[(1,[36, 568]), (-1,[56, 368]), (-1,[68, 356])]]
theorem index_eq : ([(rel.index facts false).getD []] : Clause) = clause := by decide +kernel
end C94

namespace C95
def rel : Relation := Relation.six 0 6 3 4 1 9
def clause : Clause := [[(1,[134, 69]), (-1,[149, 36]), (-1,[139, 46]), (-1,[349, 16])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C95

namespace C96
def rel : Relation := Relation.six 0 7 3 1 6 8
def clause : Clause := [[(-1,[136, 78]), (1,[168, 37]), (-1,[368, 17]), (-1,[138, 67])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C96

namespace C97
def rel : Relation := Relation.affine (0,3,1,6)
def clause : Clause := [[(1,[13]), (-1,[16]), (-1,[36]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C97

namespace C98
def rel : Relation := Relation.plucker ⟨6,0,3,5,7⟩
def clause : Clause := [[(-1,[36, 567]), (1,[56, 367]), (-1,[67, 356])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C98

namespace C99
def rel : Relation := Relation.affine (2,3,1,6)
def clause : Clause := [[(1,[123]), (-1,[126]), (-1,[236]), (-1,[136])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C99

namespace C100
def rel : Relation := Relation.affine (2,4,5,7)
def clause : Clause := [[(1,[245]), (-1,[257]), (-1,[247]), (-1,[457])]]
theorem index_eq : ([(rel.index facts true).getD []] : Clause) = clause := by decide +kernel
end C100

def clauses : List Clause := [C0.clause, C1.clause, C2.clause, C3.clause, C4.clause, C5.clause, C6.clause, C7.clause, C8.clause, C9.clause, C10.clause, C11.clause, C12.clause, C13.clause, C14.clause, C15.clause, C16.clause, C17.clause, C18.clause, C19.clause, C20.clause, C21.clause, C22.clause, C23.clause, C24.clause, C25.clause, C26.clause, C27.clause, C28.clause, C29.clause, C30.clause, C31.clause, C32.clause, C33.clause, C34.clause, C35.clause, C36.clause, C37.clause, C38.clause, C39.clause, C40.clause, C41.clause, C42.clause, C43.clause, C44.clause, C45.clause, C46.clause, C47.clause, C48.clause, C49.clause, C50.clause, C51.clause, C52.clause, C53.clause, C54.clause, C55.clause, C56.clause, C57.clause, C58.clause, C59.clause, C60.clause, C61.clause, C62.clause, C63.clause, C64.clause, C65.clause, C66.clause, C67.clause, C68.clause, C69.clause, C70.clause, C71.clause, C72.clause, C73.clause, C74.clause, C75.clause, C76.clause, C77.clause, C78.clause, C79.clause, C80.clause, C81.clause, C82.clause, C83.clause, C84.clause, C85.clause, C86.clause, C87.clause, C88.clause, C89.clause, C90.clause, C91.clause, C92.clause, C93.clause, C94.clause, C95.clause, C96.clause, C97.clause, C98.clause, C99.clause, C100.clause]
theorem clauses_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hs : AllHold (SFact.Holds W) facts) :
    ∀ c ∈ clauses, c.Holds (areaVars W) := by
  simp only [clauses,List.forall_mem_cons]
  exact ⟨(by rw [← C0.index_eq]; exact equation_clause hs C0.rel true (by decide) (by decide +kernel)),
    (by rw [← C1.index_eq]; exact equation_clause hs C1.rel true (by decide) (by decide +kernel)),
    (by rw [← C2.index_eq]; exact equation_clause hs C2.rel true (by decide) (by decide +kernel)),
    (by rw [← C3.index_eq]; exact equation_clause hs C3.rel false (by decide) (by decide +kernel)),
    (by rw [← C4.index_eq]; exact equation_clause hs C4.rel true (by decide) (by decide +kernel)),
    (by rw [← C5.index_eq]; exact equation_clause hs C5.rel false (by decide) (by decide +kernel)),
    (by rw [← C6.index_eq]; exact equation_clause hs C6.rel true (by decide) (by decide +kernel)),
    (by rw [← C7.index_eq]; exact equation_clause hs C7.rel true (by decide) (by decide +kernel)),
    (by rw [← C8.index_eq]; exact equation_clause hs C8.rel false (by decide) (by decide +kernel)),
    (by rw [← C9.index_eq]; exact equation_clause hs C9.rel false (by decide) (by decide +kernel)),
    (by rw [← C10.index_eq]; exact equation_clause hs C10.rel true (by decide) (by decide +kernel)),
    (by rw [← C11.index_eq]; exact equation_clause hs C11.rel true (by decide) (by decide +kernel)),
    (by rw [← C12.index_eq]; exact equation_clause hs C12.rel false (by decide) (by decide +kernel)),
    (by rw [← C13.index_eq]; exact equation_clause hs C13.rel false (by decide) (by decide +kernel)),
    (by rw [← C14.index_eq]; exact equation_clause hs C14.rel false (by decide) (by decide +kernel)),
    (by rw [← C15.index_eq]; exact equation_clause hs C15.rel true (by decide) (by decide +kernel)),
    (by rw [← C16.index_eq]; exact equation_clause hs C16.rel true (by decide) (by decide +kernel)),
    (by rw [← C17.index_eq]; exact equation_clause hs C17.rel true (by decide) (by decide +kernel)),
    (by rw [← C18.index_eq]; exact equation_clause hs C18.rel true (by decide) (by decide +kernel)),
    (by rw [← C19.index_eq]; exact equation_clause hs C19.rel true (by decide) (by decide +kernel)),
    (by rw [← C20.index_eq]; exact equation_clause hs C20.rel true (by decide) (by decide +kernel)),
    (by rw [← C21.index_eq]; exact equation_clause hs C21.rel true (by decide) (by decide +kernel)),
    (by rw [← C22.index_eq]; exact equation_clause hs C22.rel false (by decide) (by decide +kernel)),
    (by rw [← C23.index_eq]; exact equation_clause hs C23.rel true (by decide) (by decide +kernel)),
    (by rw [← C24.index_eq]; exact equation_clause hs C24.rel true (by decide) (by decide +kernel)),
    (by rw [← C25.index_eq]; exact equation_clause hs C25.rel true (by decide) (by decide +kernel)),
    (by rw [← C26.index_eq]; exact equation_clause hs C26.rel true (by decide) (by decide +kernel)),
    (by rw [← C27.index_eq]; exact equation_clause hs C27.rel false (by decide) (by decide +kernel)),
    (by rw [← C28.index_eq]; exact equation_clause hs C28.rel false (by decide) (by decide +kernel)),
    (by rw [← C29.index_eq]; exact equation_clause hs C29.rel true (by decide) (by decide +kernel)),
    (by rw [← C30.index_eq]; exact equation_clause hs C30.rel true (by decide) (by decide +kernel)),
    (by rw [← C31.index_eq]; exact equation_clause hs C31.rel false (by decide) (by decide +kernel)),
    (by rw [← C32.index_eq]; exact equation_clause hs C32.rel true (by decide) (by decide +kernel)),
    (by rw [← C33.index_eq]; exact equation_clause hs C33.rel true (by decide) (by decide +kernel)),
    (by rw [← C34.index_eq]; exact equation_clause hs C34.rel true (by decide) (by decide +kernel)),
    (by rw [← C35.index_eq]; exact equation_clause hs C35.rel true (by decide) (by decide +kernel)),
    (by rw [← C36.index_eq]; exact equation_clause hs C36.rel false (by decide) (by decide +kernel)),
    (by rw [← C37.index_eq]; exact equation_clause hs C37.rel true (by decide) (by decide +kernel)),
    (by rw [← C38.index_eq]; exact equation_clause hs C38.rel true (by decide) (by decide +kernel)),
    (by rw [← C39.index_eq]; exact equation_clause hs C39.rel false (by decide) (by decide +kernel)),
    (by rw [← C40.index_eq]; exact equation_clause hs C40.rel false (by decide) (by decide +kernel)),
    (by rw [← C41.index_eq]; exact equation_clause hs C41.rel true (by decide) (by decide +kernel)),
    (by rw [← C42.index_eq]; exact equation_clause hs C42.rel true (by decide) (by decide +kernel)),
    (by rw [← C43.index_eq]; exact equation_clause hs C43.rel false (by decide) (by decide +kernel)),
    (by rw [← C44.index_eq]; exact equation_clause hs C44.rel true (by decide) (by decide +kernel)),
    (by rw [← C45.index_eq]; exact equation_clause hs C45.rel true (by decide) (by decide +kernel)),
    (by rw [← C46.index_eq]; exact equation_clause hs C46.rel true (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (0,2,3,8,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (5,9,1,0,2) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,0,1,9,7) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (0,1,9,7,3) false (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (2,3,8,4,5) true (by decide +kernel) (by decide +kernel),
    (by rw [← C52.index_eq]; exact equation_clause hs C52.rel true (by decide) (by decide +kernel)),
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
    (by rw [← C66.index_eq]; exact equation_clause hs C66.rel false (by decide) (by decide +kernel)),
    (by rw [← C67.index_eq]; exact equation_clause hs C67.rel false (by decide) (by decide +kernel)),
    (by rw [← C68.index_eq]; exact equation_clause hs C68.rel true (by decide) (by decide +kernel)),
    (by rw [← C69.index_eq]; exact equation_clause hs C69.rel false (by decide) (by decide +kernel)),
    (by rw [← C70.index_eq]; exact equation_clause hs C70.rel false (by decide) (by decide +kernel)),
    (by rw [← C71.index_eq]; exact equation_clause hs C71.rel false (by decide) (by decide +kernel)),
    (by rw [← C72.index_eq]; exact equation_clause hs C72.rel false (by decide) (by decide +kernel)),
    (by rw [← C73.index_eq]; exact equation_clause hs C73.rel true (by decide) (by decide +kernel)),
    (by rw [← C74.index_eq]; exact equation_clause hs C74.rel false (by decide) (by decide +kernel)),
    (by rw [← C75.index_eq]; exact equation_clause hs C75.rel false (by decide) (by decide +kernel)),
    (by rw [← C76.index_eq]; exact equation_clause hs C76.rel false (by decide) (by decide +kernel)),
    support_pent_clause p.domain hs (9,1,0,6,4) true (by decide +kernel) (by decide +kernel),
    support_pent_clause p.domain hs (4,6,0,1,9) false (by decide +kernel) (by decide +kernel),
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
    (by rw [← C90.index_eq]; exact equation_clause hs C90.rel true (by decide) (by decide +kernel)),
    (by rw [← C91.index_eq]; exact equation_clause hs C91.rel true (by decide) (by decide +kernel)),
    signed_clause hs C92.terms (by
      have h := p.upper_area.1
      norm_num [C92.terms,SignedPoly.evaluate,Bracket.eval,vertices,sixConfig,nConfig]
      linarith only [h]) (by decide +kernel),
    (by rw [← C93.index_eq]; exact equation_clause hs C93.rel true (by decide) (by decide +kernel)),
    (by rw [← C94.index_eq]; exact equation_clause hs C94.rel false (by decide) (by decide +kernel)),
    (by rw [← C95.index_eq]; exact equation_clause hs C95.rel true (by decide) (by decide +kernel)),
    (by rw [← C96.index_eq]; exact equation_clause hs C96.rel true (by decide) (by decide +kernel)),
    (by rw [← C97.index_eq]; exact equation_clause hs C97.rel true (by decide) (by decide +kernel)),
    (by rw [← C98.index_eq]; exact equation_clause hs C98.rel true (by decide) (by decide +kernel)),
    (by rw [← C99.index_eq]; exact equation_clause hs C99.rel true (by decide) (by decide +kernel)),
    (by rw [← C100.index_eq]; exact equation_clause hs C100.rel true (by decide) (by decide +kernel)),
    List.forall_mem_nil _⟩

def steps0 : List Step := [⟨.polynomial 0, [10, 58, 39], ⟨247, false, (441271/1000000)⟩⟩, ⟨.polynomial 1, [49, 41, 34], ⟨349, true, (79269/250000)⟩⟩, ⟨.polynomial 2, [6, 41, 38], ⟨157, false, (249629/1000000)⟩⟩, ⟨.polynomial 3, [3, 39, 36], ⟨179, false, (249629/1000000)⟩⟩, ⟨.polynomial 4, [76, 69, 75, 73, 21], ⟨56, true, (135827/1000000)⟩⟩, ⟨.polynomial 5, [86, 60, 84, 66, 14], ⟨29, true, (104787/1000000)⟩⟩, ⟨.polynomial 6, [88, 49, 81, 69, 19], ⟨38, true, (1989/20000)⟩⟩, ⟨.polynomial 7, [71, 54, 70, 57, 21], ⟨138, true, (134467/1000000)⟩⟩]
def state0 : List Endpoint := [⟨138, true, (134467/1000000)⟩, ⟨38, true, (1989/20000)⟩, ⟨29, true, (104787/1000000)⟩, ⟨56, true, (135827/1000000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨157, false, (249629/1000000)⟩, ⟨349, true, (79269/250000)⟩, ⟨247, false, (441271/1000000)⟩] ++ seeds
theorem checked0 : replayWithCorners facts clauses seeds steps0 = some state0 := by
  decide +kernel

def steps1 : List Step := [⟨.polynomial 8, [70, 41, 69, 44, 8], ⟨247, true, (134321/500000)⟩⟩, ⟨.polynomial 9, [59, 42, 7, 45, 9], ⟨347, true, (7527/40000)⟩⟩, ⟨.polynomial 10, [90, 54, 85, 68, 23], ⟨57, true, (61477/500000)⟩⟩, ⟨.polynomial 11, [71, 55, 69, 57, 8], ⟨235, true, (351237/1000000)⟩⟩, ⟨.polynomial 11, [72, 56, 70, 58, 25], ⟨157, true, (3723/31250)⟩⟩, ⟨.polynomial 12, [87, 48, 80, 63, 31], ⟨139, true, (87201/500000)⟩⟩, ⟨.polynomial 13, [88, 46, 81, 60, 19], ⟨15, true, (59061/500000)⟩⟩, ⟨.polynomial 14, [8, 53, 84, 62, 32], ⟨358, true, (110763/1000000)⟩⟩]
def state1 : List Endpoint := [⟨358, true, (110763/1000000)⟩, ⟨15, true, (59061/500000)⟩, ⟨139, true, (87201/500000)⟩, ⟨157, true, (3723/31250)⟩, ⟨235, true, (351237/1000000)⟩, ⟨57, true, (61477/500000)⟩, ⟨347, true, (7527/40000)⟩, ⟨247, true, (134321/500000)⟩] ++ state0
theorem checked1 : replayWithCorners facts clauses state0 steps1 = some state1 := by
  decide +kernel

def steps2 : List Step := [⟨.polynomial 15, [10, 51, 83, 77, 32], ⟨129, true, (28621/250000)⟩⟩, ⟨.polynomial 16, [81, 86, 9, 97, 80, 2, 39], ⟨128, true, (281411/1000000)⟩⟩, ⟨.polynomial 17, [60, 87, 59, 3, 10, 13, 40], ⟨168, true, (6813/62500)⟩⟩, ⟨.polynomial 18, [54, 97, 2, 90, 80, 87, 28], ⟨69, true, (29279/250000)⟩⟩, ⟨.polynomial 19, [56, 77, 53, 80, 55, 78, 30], ⟨179, true, (137991/1000000)⟩⟩, ⟨.polynomial 20, [57, 74, 54, 77, 56, 75, 17], ⟨246, true, (173237/1000000)⟩⟩, ⟨.polynomial 21, [72, 75, 64, 83, 71, 5, 33], ⟨146, true, (92897/500000)⟩⟩, ⟨.polynomial 22, [94, 15, 88, 73, 93, 65, 44], ⟨468, true, (141437/1000000)⟩⟩]
def state2 : List Endpoint := [⟨468, true, (141437/1000000)⟩, ⟨146, true, (92897/500000)⟩, ⟨246, true, (173237/1000000)⟩, ⟨179, true, (137991/1000000)⟩, ⟨69, true, (29279/250000)⟩, ⟨168, true, (6813/62500)⟩, ⟨128, true, (281411/1000000)⟩, ⟨129, true, (28621/250000)⟩] ++ state1
theorem checked2 : replayWithCorners facts clauses state1 steps2 = some state2 := by
  decide +kernel

def steps3 : List Step := [⟨.polynomial 23, [83, 10, 77, 70, 81, 66, 36], ⟨569, true, (148037/1000000)⟩⟩, ⟨.polynomial 24, [13, 61, 69, 87, 83, 75, 29], ⟨237, true, (19747/62500)⟩⟩, ⟨.polynomial 25, [71, 62, 57, 76, 70, 3, 30], ⟨367, true, (21971/100000)⟩⟩, ⟨.polynomial 26, [58, 62, 56, 4, 2, 63, 31], ⟨679, true, (130829/1000000)⟩⟩, ⟨.polynomial 27, [103, 64, 13, 18, 102, 67, 34], ⟨47, true, (32751/250000)⟩⟩, ⟨.polynomial 28, [11, 62, 81, 65, 12, 63, 28], ⟨189, true, (142237/1000000)⟩⟩, ⟨.polynomial 29, [72, 59, 58, 74, 16, 61, 27], ⟨369, true, (33567/250000)⟩⟩, ⟨.polynomial 30, [77, 97, 16, 4, 105, 62, 53], ⟨167, true, (7621/62500)⟩⟩]
def state3 : List Endpoint := [⟨167, true, (7621/62500)⟩, ⟨369, true, (33567/250000)⟩, ⟨189, true, (142237/1000000)⟩, ⟨47, true, (32751/250000)⟩, ⟨679, true, (130829/1000000)⟩, ⟨367, true, (21971/100000)⟩, ⟨237, true, (19747/62500)⟩, ⟨569, true, (148037/1000000)⟩] ++ state2
theorem checked3 : replayWithCorners facts clauses state2 steps3 = some state3 := by
  decide +kernel

def steps4 : List Step := [⟨.polynomial 31, [107, 11, 17, 72, 106, 61, 38], ⟨79, true, (154227/1000000)⟩⟩, ⟨.polynomial 32, [111, 104, 11], ⟨24, true, (359237/1000000)⟩⟩, ⟨.polynomial 33, [56, 23, 78], ⟨37, false, (12889/20000)⟩⟩, ⟨.polynomial 34, [6, 24, 74], ⟨45, true, (173479/500000)⟩⟩, ⟨.polynomial 35, [107, 101, 12], ⟨48, true, (327437/1000000)⟩⟩, ⟨.polynomial 36, [8, 4, 70], ⟨49, true, (378231/1000000)⟩⟩, ⟨.polynomial 37, [106, 103, 19], ⟨18, true, (9219/31250)⟩⟩, ⟨.polynomial 38, [13, 97, 83], ⟨235, true, (7843/15625)⟩⟩]
def state4 : List Endpoint := [⟨235, true, (7843/15625)⟩, ⟨18, true, (9219/31250)⟩, ⟨49, true, (378231/1000000)⟩, ⟨48, true, (327437/1000000)⟩, ⟨45, true, (173479/500000)⟩, ⟨37, false, (12889/20000)⟩, ⟨24, true, (359237/1000000)⟩, ⟨79, true, (154227/1000000)⟩] ++ state3
theorem checked4 : replayWithCorners facts clauses state3 steps4 = some state4 := by
  decide +kernel

def steps5 : List Step := [⟨.polynomial 39, [31, 48, 73], ⟨279, false, (513907/1000000)⟩⟩, ⟨.polynomial 40, [100, 94, 16], ⟨259, true, (334037/1000000)⟩⟩, ⟨.polynomial 41, [98, 96, 10], ⟨127, true, (9623/31250)⟩⟩, ⟨.polynomial 42, [97, 96, 15], ⟨279, true, (316829/1000000)⟩⟩, ⟨.polynomial 43, [34, 84, 77], ⟨349, true, (14967/40000)⟩⟩, ⟨.polynomial 44, [89, 18, 76], ⟨356, true, (40571/100000)⟩⟩, ⟨.polynomial 45, [85, 82, 33], ⟨145, true, (19071/62500)⟩⟩, ⟨.polynomial 46, [83, 80, 26], ⟨149, true, (323991/1000000)⟩⟩]
def state5 : List Endpoint := [⟨149, true, (323991/1000000)⟩, ⟨145, true, (19071/62500)⟩, ⟨356, true, (40571/100000)⟩, ⟨349, true, (14967/40000)⟩, ⟨279, true, (316829/1000000)⟩, ⟨127, true, (9623/31250)⟩, ⟨259, true, (334037/1000000)⟩, ⟨279, false, (513907/1000000)⟩] ++ state4
theorem checked5 : replayWithCorners facts clauses state4 steps5 = some state5 := by
  decide +kernel

def kept6 : List Endpoint := [⟨149, true, (323991/1000000)⟩, ⟨145, true, (19071/62500)⟩, ⟨356, true, (40571/100000)⟩, ⟨349, true, (14967/40000)⟩, ⟨279, true, (316829/1000000)⟩, ⟨127, true, (9623/31250)⟩, ⟨259, true, (334037/1000000)⟩, ⟨279, false, (513907/1000000)⟩, ⟨235, true, (7843/15625)⟩, ⟨18, true, (9219/31250)⟩, ⟨49, true, (378231/1000000)⟩, ⟨48, true, (327437/1000000)⟩, ⟨45, true, (173479/500000)⟩, ⟨37, false, (12889/20000)⟩, ⟨24, true, (359237/1000000)⟩, ⟨369, true, (33567/250000)⟩, ⟨189, true, (142237/1000000)⟩, ⟨47, true, (32751/250000)⟩, ⟨367, true, (21971/100000)⟩, ⟨237, true, (19747/62500)⟩, ⟨146, true, (92897/500000)⟩, ⟨246, true, (173237/1000000)⟩, ⟨69, true, (29279/250000)⟩, ⟨168, true, (6813/62500)⟩, ⟨129, true, (28621/250000)⟩, ⟨358, true, (110763/1000000)⟩, ⟨15, true, (59061/500000)⟩, ⟨57, true, (61477/500000)⟩, ⟨347, true, (7527/40000)⟩, ⟨247, true, (134321/500000)⟩, ⟨138, true, (134467/1000000)⟩, ⟨38, true, (1989/20000)⟩, ⟨56, true, (135827/1000000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨456, false, (491227893641/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨129, false, (125512046917/250000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨45, false, (626440165177/1000000000000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨29, false, (225365840309/500000000000)⟩, ⟨27, false, (133694198536951/251000000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨67, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨13, true, (279/1000)⟩, ⟨35, true, (347/500)⟩, ⟨34, true, (25169419/64000000)⟩, ⟨27, true, (279/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked6 : references state5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 18, 19, 21, 22, 25, 26, 28, 29, 31, 32, 33, 37, 38, 39, 40, 41, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 67, 68, 70, 71, 72, 73, 74, 75, 77, 78, 79, 80, 81, 84, 85, 86, 87, 88, 90, 92, 94, 95, 98, 99, 101, 102, 104, 106, 107, 109, 110, 111, 113, 114, 115, 117, 119, 121, 122, 123, 124, 125, 126, 127, 130] = some kept6 := by decide +kernel

def steps6 : List Step := [⟨.polynomial 47, [14, 51], ⟨28, true, (31323/250000)⟩⟩, ⟨.polynomial 48, [7, 59], ⟨59, true, (129233/1000000)⟩⟩, ⟨.polynomial 49, [95, 9], ⟨29, true, (138843/1000000)⟩⟩, ⟨.polynomial 50, [93, 16], ⟨17, true, (2581/25000)⟩⟩, ⟨.polynomial 51, [12, 48], ⟨234, true, (194171/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [64, 26, 93, 99, 1, 10, 70], ⟨167, true, (128003/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [63, 83, 91, 100, 98, 1, 34], ⟨346, true, (225031/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [62, 0, 95, 96, 33, 79, 8], ⟨156, true, (49223/250000)⟩⟩]
def state6 : List Endpoint := [⟨156, true, (49223/250000)⟩, ⟨346, true, (225031/1000000)⟩, ⟨167, true, (128003/1000000)⟩, ⟨234, true, (194171/1000000)⟩, ⟨17, true, (2581/25000)⟩, ⟨29, true, (138843/1000000)⟩, ⟨59, true, (129233/1000000)⟩, ⟨28, true, (31323/250000)⟩] ++ kept6
theorem checked6 : replayWithCorners facts clauses kept6 steps6 = some state6 := by
  decide +kernel

def steps7 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [62, 10, 40, 97, 19, 81, 75], ⟨468, true, (40709/200000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 5,8, true⟩, [63, 11, 41, 98, 96, 34], ⟨568, true, (34473/100000)⟩⟩, ⟨.barycentric ⟨(0,4,5), 7, 1,9, true⟩, [62, 78, 37, 27, 96, 10, 73], ⟨179, true, (138337/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [62, 2, 95, 99, 23, 98], ⟨56, true, (72657/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [63, 3, 96, 100, 66, 87, 37], ⟨356, false, (146309/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 5,8, false⟩, [64, 4, 97, 101, 62, 80], ⟨568, false, (123349/200000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 1,9, true⟩, [65, 5, 98, 102, 100, 14, 30], ⟨169, true, (66059/500000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [64, 5, 99, 3, 111, 23, 98], ⟨236, true, (136533/1000000)⟩⟩]
def state7 : List Endpoint := [⟨236, true, (136533/1000000)⟩, ⟨169, true, (66059/500000)⟩, ⟨568, false, (123349/200000)⟩, ⟨356, false, (146309/250000)⟩, ⟨56, true, (72657/500000)⟩, ⟨179, true, (138337/1000000)⟩, ⟨568, true, (34473/100000)⟩, ⟨468, true, (40709/200000)⟩] ++ state6
theorem checked7 : replayWithCorners facts clauses state6 steps7 = some state7 := by
  decide +kernel

def steps8 : List Step := [⟨.barycentric ⟨(2,3,5), 7, 0,3, true⟩, [63, 87, 95, 35, 112, 70], ⟨37, false, (631199/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,5), 7, 0,8, true⟩, [64, 88, 96, 36, 16, 48, 66], ⟨78, false, (156111/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [64, 88, 96, 2, 47, 46, 83], ⟨467, true, (33043/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 89, 97, 3, 100, 22, 19], ⟨469, true, (384769/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 7,9, false⟩, [66, 90, 98, 4, 24, 89, 9], ⟨679, true, (67501/500000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [66, 36, 97, 5, 116, 111, 107], ⟨16, true, (14563/125000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [65, 42, 100, 43, 105, 95, 52], ⟨368, true, (50659/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [65, 3, 99, 44, 65], ⟨246, false, (19889/50000)⟩⟩]
def state8 : List Endpoint := [⟨246, false, (19889/50000)⟩, ⟨368, true, (50659/500000)⟩, ⟨16, true, (14563/125000)⟩, ⟨679, true, (67501/500000)⟩, ⟨469, true, (384769/1000000)⟩, ⟨467, true, (33043/250000)⟩, ⟨78, false, (156111/250000)⟩, ⟨37, false, (631199/1000000)⟩] ++ state7
theorem checked8 : replayWithCorners facts clauses state7 steps8 = some state8 := by
  decide +kernel

def steps9 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [66, 4, 100, 45, 30, 90], ⟨569, true, (78337/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 0,2, true⟩, [67, 89, 29, 54, 84, 81], ⟨27, false, (503229/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 7, 2,1, false⟩, [68, 90, 30, 55, 69, 67], ⟨127, false, (132181/200000)⟩⟩, ⟨.barycentric ⟨(2,7,1), 6, 3,4, false⟩, [0, 21, 104, 105, 22, 101, 55], ⟨346, true, (242273/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,4, false⟩, [35, 7, 104, 105, 57, 109], ⟨246, true, (87103/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [36, 8, 105, 106, 74, 98], ⟨369, false, (226379/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [37, 9, 106, 107, 73, 95, 30], ⟨146, false, (23777/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,4, true⟩, [18, 93, 49, 102, 123, 83, 119], ⟨47, false, (43759/125000)⟩⟩]
def state9 : List Endpoint := [⟨47, false, (43759/125000)⟩, ⟨146, false, (23777/50000)⟩, ⟨369, false, (226379/500000)⟩, ⟨246, true, (87103/500000)⟩, ⟨346, true, (242273/1000000)⟩, ⟨127, false, (132181/200000)⟩, ⟨27, false, (503229/1000000)⟩, ⟨569, true, (78337/500000)⟩] ++ state8
theorem checked9 : replayWithCorners facts clauses state8 steps9 = some state9 := by
  decide +kernel

def kept10 : List Endpoint := [⟨47, false, (43759/125000)⟩, ⟨146, false, (23777/50000)⟩, ⟨369, false, (226379/500000)⟩, ⟨246, true, (87103/500000)⟩, ⟨346, true, (242273/1000000)⟩, ⟨27, false, (503229/1000000)⟩, ⟨569, true, (78337/500000)⟩, ⟨246, false, (19889/50000)⟩, ⟨368, true, (50659/500000)⟩, ⟨16, true, (14563/125000)⟩, ⟨469, true, (384769/1000000)⟩, ⟨467, true, (33043/250000)⟩, ⟨78, false, (156111/250000)⟩, ⟨37, false, (631199/1000000)⟩, ⟨236, true, (136533/1000000)⟩, ⟨169, true, (66059/500000)⟩, ⟨568, false, (123349/200000)⟩, ⟨356, false, (146309/250000)⟩, ⟨56, true, (72657/500000)⟩, ⟨568, true, (34473/100000)⟩, ⟨468, true, (40709/200000)⟩, ⟨156, true, (49223/250000)⟩, ⟨234, true, (194171/1000000)⟩, ⟨29, true, (138843/1000000)⟩, ⟨59, true, (129233/1000000)⟩, ⟨149, true, (323991/1000000)⟩, ⟨356, true, (40571/100000)⟩, ⟨349, true, (14967/40000)⟩, ⟨235, true, (7843/15625)⟩, ⟨18, true, (9219/31250)⟩, ⟨49, true, (378231/1000000)⟩, ⟨47, true, (32751/250000)⟩, ⟨367, true, (21971/100000)⟩, ⟨69, true, (29279/250000)⟩, ⟨168, true, (6813/62500)⟩, ⟨129, true, (28621/250000)⟩, ⟨358, true, (110763/1000000)⟩, ⟨15, true, (59061/500000)⟩, ⟨247, true, (134321/500000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨456, false, (491227893641/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked10 : references state9 [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24, 27, 29, 30, 32, 34, 35, 40, 41, 42, 49, 50, 54, 55, 56, 57, 58, 61, 65, 66, 67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 118, 119, 120, 121, 123, 126, 127, 128] = some kept10 := by decide +kernel

def steps10 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [17, 64, 32, 73, 91, 18], ⟨57, true, (1067/8000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [18, 65, 33, 74, 75, 22], ⟨157, true, (30469/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [46, 0, 69, 72, 91, 20, 11], ⟨67, true, (21837/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [47, 1, 70, 73, 23, 22, 37], ⟨678, true, (185779/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [47, 68, 15, 74, 34, 28, 37], ⟨79, true, (16981/100000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 1,9, true⟩, [48, 69, 16, 75, 30, 70, 20], ⟨179, true, (144137/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [46, 0, 72, 73, 53, 41], ⟨279, false, (477277/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [47, 1, 73, 74, 83, 34], ⟨347, true, (50091/250000)⟩⟩]
def state10 : List Endpoint := [⟨347, true, (50091/250000)⟩, ⟨279, false, (477277/1000000)⟩, ⟨179, true, (144137/1000000)⟩, ⟨79, true, (16981/100000)⟩, ⟨678, true, (185779/1000000)⟩, ⟨67, true, (21837/200000)⟩, ⟨157, true, (30469/250000)⟩, ⟨57, true, (1067/8000)⟩] ++ kept10
theorem checked10 : replayWithCorners facts clauses kept10 steps10 = some state10 := by
  decide +kernel

def steps11 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 5,1, true⟩, [48, 2, 74, 75, 52, 73], ⟨157, false, (9191/40000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [25, 5, 72, 73, 46, 18, 38], ⟨17, true, (35977/250000)⟩⟩, ⟨.polynomial 52, [102, 99, 13], ⟨24, true, (180103/500000)⟩⟩, ⟨.polynomial 53, [103, 29, 93], ⟨25, true, (165657/500000)⟩⟩, ⟨.polynomial 54, [104, 9, 91], ⟨27, true, (59037/200000)⟩⟩, ⟨.polynomial 55, [103, 102, 17], ⟨34, true, (428273/1000000)⟩⟩, ⟨.polynomial 56, [104, 23, 86], ⟨13, true, (37813/125000)⟩⟩, ⟨.polynomial 57, [46, 14, 85], ⟨45, true, (357379/1000000)⟩⟩]
def state11 : List Endpoint := [⟨45, true, (357379/1000000)⟩, ⟨13, true, (37813/125000)⟩, ⟨34, true, (428273/1000000)⟩, ⟨27, true, (59037/200000)⟩, ⟨25, true, (165657/500000)⟩, ⟨24, true, (180103/500000)⟩, ⟨17, true, (35977/250000)⟩, ⟨157, false, (9191/40000)⟩] ++ state10
theorem checked11 : replayWithCorners facts clauses state10 steps11 = some state11 := by
  decide +kernel

def steps12 : List Step := [⟨.polynomial 58, [105, 102, 36], ⟨48, true, (77909/200000)⟩⟩, ⟨.polynomial 59, [48, 12, 83], ⟨49, true, (196907/500000)⟩⟩, ⟨.polynomial 60, [32, 98, 90], ⟨123, true, (322533/1000000)⟩⟩, ⟨.polynomial 61, [101, 99, 40], ⟨125, true, (95723/250000)⟩⟩, ⟨.polynomial 62, [102, 98, 26], ⟨259, true, (171337/500000)⟩⟩, ⟨.polynomial 1, [13, 92, 87], ⟨349, true, (96591/250000)⟩⟩, ⟨.polynomial 2, [92, 89, 20], ⟨145, true, (76969/250000)⟩⟩, ⟨.polynomial 63, [93, 34, 87], ⟨456, true, (79543/250000)⟩⟩]
def state12 : List Endpoint := [⟨456, true, (79543/250000)⟩, ⟨145, true, (76969/250000)⟩, ⟨349, true, (96591/250000)⟩, ⟨259, true, (171337/500000)⟩, ⟨125, true, (95723/250000)⟩, ⟨123, true, (322533/1000000)⟩, ⟨49, true, (196907/500000)⟩, ⟨48, true, (77909/200000)⟩] ++ state11
theorem checked12 : replayWithCorners facts clauses state11 steps12 = some state12 := by
  decide +kernel

def steps13 : List Step := [⟨.polynomial 3, [91, 90, 18], ⟨149, true, (330137/1000000)⟩⟩, ⟨.polynomial 64, [89, 88, 21], ⟨568, true, (371779/1000000)⟩⟩, ⟨.polynomial 65, [117, 113, 11, 50, 83], ⟨15, true, (126781/1000000)⟩⟩, ⟨.polynomial 4, [11, 113, 116, 115, 83], ⟨56, true, (146769/1000000)⟩⟩, ⟨.polynomial 6, [122, 64, 119, 113, 80], ⟨38, true, (20339/200000)⟩⟩, ⟨.polynomial 7, [10, 104, 114, 105, 82], ⟨138, true, (4419/31250)⟩⟩, ⟨.polynomial 9, [106, 96, 8, 97, 70], ⟨347, true, (202967/1000000)⟩⟩, ⟨.polynomial 66, [122, 95, 3, 104, 48], ⟨57, true, (66803/500000)⟩⟩]
def state13 : List Endpoint := [⟨57, true, (66803/500000)⟩, ⟨347, true, (202967/1000000)⟩, ⟨138, true, (4419/31250)⟩, ⟨38, true, (20339/200000)⟩, ⟨56, true, (146769/1000000)⟩, ⟨15, true, (126781/1000000)⟩, ⟨568, true, (371779/1000000)⟩, ⟨149, true, (330137/1000000)⟩] ++ state12
theorem checked13 : replayWithCorners facts clauses state12 steps13 = some state13 := by
  decide +kernel

def steps14 : List Step := [⟨.polynomial 12, [17, 7, 119, 108, 77], ⟨14, true, (28489/125000)⟩⟩, ⟨.polynomial 67, [109, 48, 105, 8, 34], ⟨139, true, (221361/1000000)⟩⟩, ⟨.polynomial 68, [116, 44, 112, 10, 41], ⟨569, true, (32869/200000)⟩⟩, ⟨.polynomial 14, [6, 104, 123, 110, 91], ⟨358, true, (27769/250000)⟩⟩, ⟨.polynomial 15, [59, 11, 123, 119, 91], ⟨129, true, (134751/1000000)⟩⟩, ⟨.polynomial 17, [109, 125, 45, 10, 7, 9, 95], ⟨168, true, (7129/62500)⟩⟩, ⟨.polynomial 18, [13, 130, 1, 127, 121, 47, 86], ⟨69, true, (28739/200000)⟩⟩, ⟨.polynomial 69, [24, 122, 5, 28, 126, 61, 87], ⟨39, true, (89089/250000)⟩⟩]
def state14 : List Endpoint := [⟨39, true, (89089/250000)⟩, ⟨69, true, (28739/200000)⟩, ⟨168, true, (7129/62500)⟩, ⟨129, true, (134751/1000000)⟩, ⟨358, true, (27769/250000)⟩, ⟨569, true, (32869/200000)⟩, ⟨139, true, (221361/1000000)⟩, ⟨14, true, (28489/125000)⟩] ++ state13
theorem checked14 : replayWithCorners facts clauses state13 steps14 = some state14 := by
  decide +kernel

def kept15 : List Endpoint := [⟨39, true, (89089/250000)⟩, ⟨69, true, (28739/200000)⟩, ⟨168, true, (7129/62500)⟩, ⟨129, true, (134751/1000000)⟩, ⟨358, true, (27769/250000)⟩, ⟨569, true, (32869/200000)⟩, ⟨14, true, (28489/125000)⟩, ⟨57, true, (66803/500000)⟩, ⟨347, true, (202967/1000000)⟩, ⟨138, true, (4419/31250)⟩, ⟨38, true, (20339/200000)⟩, ⟨56, true, (146769/1000000)⟩, ⟨568, true, (371779/1000000)⟩, ⟨149, true, (330137/1000000)⟩, ⟨145, true, (76969/250000)⟩, ⟨259, true, (171337/500000)⟩, ⟨125, true, (95723/250000)⟩, ⟨49, true, (196907/500000)⟩, ⟨48, true, (77909/200000)⟩, ⟨13, true, (37813/125000)⟩, ⟨34, true, (428273/1000000)⟩, ⟨27, true, (59037/200000)⟩, ⟨25, true, (165657/500000)⟩, ⟨17, true, (35977/250000)⟩, ⟨157, false, (9191/40000)⟩, ⟨279, false, (477277/1000000)⟩, ⟨67, true, (21837/200000)⟩, ⟨47, false, (43759/125000)⟩, ⟨369, false, (226379/500000)⟩, ⟨346, true, (242273/1000000)⟩, ⟨27, false, (503229/1000000)⟩, ⟨469, true, (384769/1000000)⟩, ⟨78, false, (156111/250000)⟩, ⟨37, false, (631199/1000000)⟩, ⟨236, true, (136533/1000000)⟩, ⟨169, true, (66059/500000)⟩, ⟨568, false, (123349/200000)⟩, ⟨59, true, (129233/1000000)⟩, ⟨356, true, (40571/100000)⟩, ⟨235, true, (7843/15625)⟩, ⟨47, true, (32751/250000)⟩, ⟨247, true, (134321/500000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨456, false, (491227893641/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked15 : references state14 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 17, 19, 20, 22, 23, 25, 26, 27, 28, 30, 31, 33, 37, 40, 42, 44, 45, 50, 52, 53, 54, 55, 56, 64, 66, 68, 71, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept15 := by decide +kernel

def steps15 : List Step := [⟨.polynomial 70, [40, 15, 69, 22, 17, 84, 52], ⟨79, true, (7163/40000)⟩⟩, ⟨.polynomial 19, [71, 16, 70, 17, 14, 85, 53], ⟨179, true, (156519/1000000)⟩⟩, ⟨.polynomial 20, [72, 83, 71, 85, 15, 84, 44], ⟨246, true, (6009/31250)⟩⟩, ⟨.polynomial 21, [82, 84, 78, 89, 32, 6, 56], ⟨146, true, (1627/8000)⟩⟩, ⟨.polynomial 71, [96, 8, 93, 84, 22, 42, 65], ⟨468, true, (105389/500000)⟩⟩, ⟨.polynomial 72, [73, 98, 95, 43, 42, 80, 33], ⟨15, true, (16123/125000)⟩⟩, ⟨.polynomial 24, [45, 76, 82, 93, 90, 85, 53], ⟨237, true, (348127/1000000)⟩⟩, ⟨.polynomial 25, [45, 77, 74, 86, 83, 3, 54], ⟨367, true, (125257/500000)⟩⟩]
def state15 : List Endpoint := [⟨367, true, (125257/500000)⟩, ⟨237, true, (348127/1000000)⟩, ⟨15, true, (16123/125000)⟩, ⟨468, true, (105389/500000)⟩, ⟨146, true, (1627/8000)⟩, ⟨246, true, (6009/31250)⟩, ⟨179, true, (156519/1000000)⟩, ⟨79, true, (7163/40000)⟩] ++ kept15
theorem checked15 : replayWithCorners facts clauses kept15 steps15 = some state15 := by
  decide +kernel

def steps16 : List Step := [⟨.polynomial 26, [75, 21, 73, 4, 13, 78, 55], ⟨679, true, (148981/1000000)⟩⟩, ⟨.polynomial 27, [103, 79, 3, 17, 28, 82, 58], ⟨47, true, (138137/1000000)⟩⟩, ⟨.polynomial 73, [29, 79, 100, 18, 10, 80, 37], ⟨139, true, (28619/125000)⟩⟩, ⟨.polynomial 29, [86, 76, 46, 87, 0, 78, 35], ⟨369, true, (91891/500000)⟩⟩, ⟨.polynomial 30, [89, 38, 6, 4, 31, 79, 73], ⟨167, true, (2228/15625)⟩⟩, ⟨.polynomial 74, [46, 39, 5], ⟨36, false, (543/2000)⟩⟩, ⟨.polynomial 34, [4, 21, 87], ⟨45, true, (364743/1000000)⟩⟩, ⟨.polynomial 35, [107, 104, 10], ⟨48, true, (198389/500000)⟩⟩]
def state16 : List Endpoint := [⟨48, true, (198389/500000)⟩, ⟨45, true, (364743/1000000)⟩, ⟨36, false, (543/2000)⟩, ⟨167, true, (2228/15625)⟩, ⟨369, true, (91891/500000)⟩, ⟨139, true, (28619/125000)⟩, ⟨47, true, (138137/1000000)⟩, ⟨679, true, (148981/1000000)⟩] ++ state15
theorem checked16 : replayWithCorners facts clauses state15 steps16 = some state16 := by
  decide +kernel

def steps17 : List Step := [⟨.polynomial 36, [6, 15, 85], ⟨49, true, (102553/250000)⟩⟩, ⟨.polynomial 38, [10, 101, 93], ⟨235, true, (534127/1000000)⟩⟩, ⟨.polynomial 75, [52, 99, 6], ⟨239, true, (82663/200000)⟩⟩, ⟨.polynomial 76, [16, 69, 100], ⟨469, false, (590261/1000000)⟩⟩, ⟨.polynomial 40, [105, 101, 25], ⟨259, true, (70069/200000)⟩⟩, ⟨.polynomial 41, [104, 103, 8], ⟨127, true, (20537/62500)⟩⟩, ⟨.polynomial 42, [104, 103, 13], ⟨279, true, (334981/1000000)⟩⟩, ⟨.polynomial 43, [31, 97, 92], ⟨349, true, (388967/1000000)⟩⟩]
def state17 : List Endpoint := [⟨349, true, (388967/1000000)⟩, ⟨279, true, (334981/1000000)⟩, ⟨127, true, (20537/62500)⟩, ⟨259, true, (70069/200000)⟩, ⟨469, false, (590261/1000000)⟩, ⟨239, true, (82663/200000)⟩, ⟨235, true, (534127/1000000)⟩, ⟨49, true, (102553/250000)⟩] ++ state16
theorem checked17 : replayWithCorners facts clauses state16 steps17 = some state17 := by
  decide +kernel

def steps18 : List Step := [⟨.polynomial 44, [100, 16, 91], ⟨356, true, (218257/500000)⟩⟩, ⟨.polynomial 46, [95, 68, 23], ⟨479, false, (18611/100000)⟩⟩, ⟨.polynomial 46, [96, 95, 24], ⟨149, true, (342519/1000000)⟩⟩, ⟨.polynomial 48, [6, 90], ⟨59, true, (135543/1000000)⟩⟩, ⟨.polynomial 49, [49, 53], ⟨29, true, (157467/1000000)⟩⟩, ⟨.polynomial 77, [2, 9], ⟨169, true, (18111/125000)⟩⟩, ⟨.polynomial 78, [61, 73], ⟨146, true, (5523/25000)⟩⟩, ⟨.polynomial 51, [13, 83], ⟨234, true, (206617/1000000)⟩⟩]
def state18 : List Endpoint := [⟨234, true, (206617/1000000)⟩, ⟨146, true, (5523/25000)⟩, ⟨169, true, (18111/125000)⟩, ⟨29, true, (157467/1000000)⟩, ⟨59, true, (135543/1000000)⟩, ⟨149, true, (342519/1000000)⟩, ⟨479, false, (18611/100000)⟩, ⟨356, true, (218257/500000)⟩] ++ state17
theorem checked18 : replayWithCorners facts clauses state17 steps18 = some state18 := by
  decide +kernel

def steps19 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [96, 29, 124, 127, 55, 10, 102], ⟨167, true, (8999/62500)⟩⟩, ⟨.barycentric ⟨(0,2,7), 6, 3,4, false⟩, [63, 115, 59, 128, 53, 1, 41], ⟨346, true, (61349/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [96, 0, 126, 127, 28, 111, 48], ⟨156, true, (102707/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [96, 10, 46, 128, 19, 113, 107], ⟨468, true, (247117/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [69, 28, 62, 129, 46, 68], ⟨68, false, (62751/250000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [96, 1, 126, 129, 22, 128], ⟨56, true, (147797/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [97, 2, 127, 130, 99, 118, 42], ⟨356, false, (73149/125000)⟩⟩, ⟨.barycentric ⟨(0,8,5), 6, 2,3, false⟩, [96, 51, 128, 1, 136, 21, 127], ⟨236, true, (69979/500000)⟩⟩]
def state19 : List Endpoint := [⟨236, true, (69979/500000)⟩, ⟨356, false, (73149/125000)⟩, ⟨56, true, (147797/1000000)⟩, ⟨68, false, (62751/250000)⟩, ⟨468, true, (247117/1000000)⟩, ⟨156, true, (102707/500000)⟩, ⟨346, true, (61349/250000)⟩, ⟨167, true, (8999/62500)⟩] ++ state18
theorem checked19 : replayWithCorners facts clauses state18 steps19 = some state19 := by
  decide +kernel

def kept20 : List Endpoint := [⟨236, true, (69979/500000)⟩, ⟨356, false, (73149/125000)⟩, ⟨56, true, (147797/1000000)⟩, ⟨68, false, (62751/250000)⟩, ⟨468, true, (247117/1000000)⟩, ⟨156, true, (102707/500000)⟩, ⟨167, true, (8999/62500)⟩, ⟨146, true, (5523/25000)⟩, ⟨169, true, (18111/125000)⟩, ⟨29, true, (157467/1000000)⟩, ⟨59, true, (135543/1000000)⟩, ⟨149, true, (342519/1000000)⟩, ⟨479, false, (18611/100000)⟩, ⟨356, true, (218257/500000)⟩, ⟨349, true, (388967/1000000)⟩, ⟨279, true, (334981/1000000)⟩, ⟨259, true, (70069/200000)⟩, ⟨239, true, (82663/200000)⟩, ⟨235, true, (534127/1000000)⟩, ⟨49, true, (102553/250000)⟩, ⟨36, false, (543/2000)⟩, ⟨369, true, (91891/500000)⟩, ⟨47, true, (138137/1000000)⟩, ⟨679, true, (148981/1000000)⟩, ⟨367, true, (125257/500000)⟩, ⟨237, true, (348127/1000000)⟩, ⟨246, true, (6009/31250)⟩, ⟨179, true, (156519/1000000)⟩, ⟨69, true, (28739/200000)⟩, ⟨168, true, (7129/62500)⟩, ⟨129, true, (134751/1000000)⟩, ⟨358, true, (27769/250000)⟩, ⟨14, true, (28489/125000)⟩, ⟨347, true, (202967/1000000)⟩, ⟨138, true, (4419/31250)⟩, ⟨38, true, (20339/200000)⟩, ⟨568, true, (371779/1000000)⟩, ⟨13, true, (37813/125000)⟩, ⟨157, false, (9191/40000)⟩, ⟨279, false, (477277/1000000)⟩, ⟨568, false, (123349/200000)⟩, ⟨247, true, (134321/500000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨456, false, (491227893641/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨126, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨249, true, (347/500)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked20 : references state19 [0, 1, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 26, 28, 30, 31, 32, 33, 37, 38, 41, 42, 43, 44, 46, 48, 49, 50, 52, 59, 64, 65, 76, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137] = some kept20 := by decide +kernel

def steps20 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [54, 75, 83, 0, 41, 33, 70], ⟨467, true, (134311/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [55, 76, 84, 1, 87, 15, 12], ⟨469, true, (400077/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [55, 23, 83, 2, 98, 39, 92], ⟨16, true, (59737/500000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [54, 10, 86, 29, 91, 81, 37], ⟨368, true, (103779/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [54, 2, 85, 30, 54], ⟨246, false, (47809/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [55, 3, 86, 31, 21, 76], ⟨569, true, (84983/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [45, 29, 87, 88, 31, 23], ⟨236, true, (148371/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [46, 30, 88, 89, 60, 81], ⟨369, false, (431023/1000000)⟩⟩]
def state20 : List Endpoint := [⟨369, false, (431023/1000000)⟩, ⟨236, true, (148371/1000000)⟩, ⟨569, true, (84983/500000)⟩, ⟨246, false, (47809/125000)⟩, ⟨368, true, (103779/1000000)⟩, ⟨16, true, (59737/500000)⟩, ⟨469, true, (400077/1000000)⟩, ⟨467, true, (134311/1000000)⟩] ++ kept20
theorem checked20 : replayWithCorners facts clauses kept20 steps20 = some state20 := by
  decide +kernel

def steps21 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [47, 31, 89, 90, 59, 78, 19], ⟨146, false, (442151/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [48, 32, 90, 91, 59, 21], ⟨469, false, (570603/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [11, 77, 34, 86, 71, 30], ⟨37, false, (630077/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [12, 78, 35, 87, 105, 13], ⟨57, true, (6689/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 79, 36, 88, 47, 69, 15], ⟨78, false, (619689/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [14, 80, 37, 89, 90, 18], ⟨157, true, (123239/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,6, false⟩, [61, 0, 84, 87, 106, 16, 11], ⟨67, true, (2207/20000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [62, 1, 85, 88, 19, 51, 44], ⟨678, true, (103361/500000)⟩⟩]
def state21 : List Endpoint := [⟨678, true, (103361/500000)⟩, ⟨67, true, (2207/20000)⟩, ⟨157, true, (123239/1000000)⟩, ⟨78, false, (619689/1000000)⟩, ⟨57, true, (6689/50000)⟩, ⟨37, false, (630077/1000000)⟩, ⟨469, false, (570603/1000000)⟩, ⟨146, false, (442151/1000000)⟩] ++ state20
theorem checked21 : replayWithCorners facts clauses state20 steps21 = some state21 := by
  decide +kernel

def steps22 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [62, 83, 15, 89, 35, 26, 44], ⟨79, true, (189087/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [60, 44, 86, 87, 67, 47], ⟨279, false, (9459/20000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [61, 45, 87, 88, 97, 32], ⟨347, true, (101761/500000)⟩⟩, ⟨.polynomial 53, [114, 21, 104], ⟨25, true, (333797/1000000)⟩⟩, ⟨.polynomial 54, [115, 5, 102], ⟨27, true, (5927/20000)⟩⟩, ⟨.polynomial 56, [114, 18, 96], ⟨13, true, (152737/500000)⟩⟩, ⟨.polynomial 57, [44, 10, 95], ⟨45, true, (364917/1000000)⟩⟩, ⟨.polynomial 58, [115, 112, 27], ⟨48, true, (433117/1000000)⟩⟩]
def state22 : List Endpoint := [⟨48, true, (433117/1000000)⟩, ⟨45, true, (364917/1000000)⟩, ⟨13, true, (152737/500000)⟩, ⟨27, true, (5927/20000)⟩, ⟨25, true, (333797/1000000)⟩, ⟨347, true, (101761/500000)⟩, ⟨279, false, (9459/20000)⟩, ⟨79, true, (189087/1000000)⟩] ++ state21
theorem checked22 : replayWithCorners facts clauses state21 steps22 = some state22 := by
  decide +kernel

def steps23 : List Step := [⟨.polynomial 59, [46, 7, 93], ⟨49, true, (6566/15625)⟩⟩, ⟨.polynomial 60, [18, 108, 100], ⟨123, true, (334371/1000000)⟩⟩, ⟨.polynomial 79, [19, 107, 47], ⟨239, true, (425153/1000000)⟩⟩, ⟨.polynomial 80, [68, 42, 96], ⟨249, true, (696623/1000000)⟩⟩, ⟨.polynomial 61, [113, 111, 33], ⟨125, true, (195707/500000)⟩⟩, ⟨.polynomial 62, [114, 110, 23], ⟨259, true, (177983/500000)⟩⟩, ⟨.polynomial 81, [12, 112, 111], ⟨679, false, (5739/20000)⟩⟩, ⟨.polynomial 1, [12, 105, 100], ⟨349, true, (194761/500000)⟩⟩]
def state23 : List Endpoint := [⟨349, true, (194761/500000)⟩, ⟨679, false, (5739/20000)⟩, ⟨259, true, (177983/500000)⟩, ⟨125, true, (195707/500000)⟩, ⟨249, true, (696623/1000000)⟩, ⟨239, true, (425153/1000000)⟩, ⟨123, true, (334371/1000000)⟩, ⟨49, true, (6566/15625)⟩] ++ state22
theorem checked23 : replayWithCorners facts clauses state22 steps23 = some state23 := by
  decide +kernel

def kept24 : List Endpoint := [⟨349, true, (194761/500000)⟩, ⟨679, false, (5739/20000)⟩, ⟨259, true, (177983/500000)⟩, ⟨125, true, (195707/500000)⟩, ⟨249, true, (696623/1000000)⟩, ⟨239, true, (425153/1000000)⟩, ⟨123, true, (334371/1000000)⟩, ⟨49, true, (6566/15625)⟩, ⟨48, true, (433117/1000000)⟩, ⟨45, true, (364917/1000000)⟩, ⟨13, true, (152737/500000)⟩, ⟨27, true, (5927/20000)⟩, ⟨25, true, (333797/1000000)⟩, ⟨279, false, (9459/20000)⟩, ⟨678, true, (103361/500000)⟩, ⟨67, true, (2207/20000)⟩, ⟨157, true, (123239/1000000)⟩, ⟨78, false, (619689/1000000)⟩, ⟨37, false, (630077/1000000)⟩, ⟨469, false, (570603/1000000)⟩, ⟨146, false, (442151/1000000)⟩, ⟨369, false, (431023/1000000)⟩, ⟨246, false, (47809/125000)⟩, ⟨368, true, (103779/1000000)⟩, ⟨16, true, (59737/500000)⟩, ⟨469, true, (400077/1000000)⟩, ⟨467, true, (134311/1000000)⟩, ⟨356, false, (73149/125000)⟩, ⟨167, true, (8999/62500)⟩, ⟨146, true, (5523/25000)⟩, ⟨169, true, (18111/125000)⟩, ⟨29, true, (157467/1000000)⟩, ⟨59, true, (135543/1000000)⟩, ⟨149, true, (342519/1000000)⟩, ⟨356, true, (218257/500000)⟩, ⟨279, true, (334981/1000000)⟩, ⟨235, true, (534127/1000000)⟩, ⟨237, true, (348127/1000000)⟩, ⟨358, true, (27769/250000)⟩, ⟨14, true, (28489/125000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨39, false, (408716527933/500000000000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked24 : references state23 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 21, 22, 23, 24, 27, 28, 29, 30, 31, 33, 38, 39, 40, 41, 42, 43, 45, 47, 50, 57, 63, 64, 70, 72, 74, 75, 76, 77, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 116, 117, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept24 := by decide +kernel

def steps24 : List Step := [⟨.polynomial 2, [72, 69, 16], ⟨145, true, (309239/1000000)⟩⟩, ⟨.polynomial 63, [73, 27, 67], ⟨456, true, (320311/1000000)⟩⟩, ⟨.polynomial 64, [68, 67, 16], ⟨568, true, (196361/500000)⟩⟩, ⟨.polynomial 65, [94, 90, 13, 35, 62], ⟨15, true, (129609/1000000)⟩⟩, ⟨.polynomial 4, [13, 90, 93, 92, 62], ⟨56, true, (147821/1000000)⟩⟩, ⟨.polynomial 82, [42, 85, 10, 86, 18], ⟨236, true, (19007/125000)⟩⟩, ⟨.polynomial 6, [100, 44, 97, 91, 60], ⟨38, true, (50867/500000)⟩⟩, ⟨.polynomial 7, [13, 84, 92, 85, 62], ⟨138, true, (2239/15625)⟩⟩]
def state24 : List Endpoint := [⟨138, true, (2239/15625)⟩, ⟨38, true, (50867/500000)⟩, ⟨236, true, (19007/125000)⟩, ⟨56, true, (147821/1000000)⟩, ⟨15, true, (129609/1000000)⟩, ⟨568, true, (196361/500000)⟩, ⟨456, true, (320311/1000000)⟩, ⟨145, true, (309239/1000000)⟩] ++ kept24
theorem checked24 : replayWithCorners facts clauses kept24 steps24 = some state24 := by
  decide +kernel

def steps25 : List Step := [⟨.polynomial 83, [47, 76, 15, 77, 51], ⟨47, true, (69183/500000)⟩⟩, ⟨.polynomial 8, [93, 77, 13, 78, 52], ⟨247, true, (134601/500000)⟩⟩, ⟨.polynomial 9, [88, 78, 10, 79, 53], ⟨347, true, (203641/1000000)⟩⟩, ⟨.polynomial 66, [102, 77, 6, 86, 38], ⟨57, true, (16723/125000)⟩⟩, ⟨.polynomial 67, [90, 42, 86, 45, 32], ⟨139, true, (128491/500000)⟩⟩, ⟨.polynomial 68, [96, 38, 93, 11, 35], ⟨569, true, (35033/200000)⟩⟩, ⟨.polynomial 84, [95, 44, 94, 42, 15], ⟨126, true, (46811/500000)⟩⟩, ⟨.polynomial 14, [8, 86, 103, 92, 73], ⟨358, true, (111081/1000000)⟩⟩]
def state25 : List Endpoint := [⟨358, true, (111081/1000000)⟩, ⟨126, true, (46811/500000)⟩, ⟨569, true, (35033/200000)⟩, ⟨139, true, (128491/500000)⟩, ⟨57, true, (16723/125000)⟩, ⟨347, true, (203641/1000000)⟩, ⟨247, true, (134601/500000)⟩, ⟨47, true, (69183/500000)⟩] ++ state24
theorem checked25 : replayWithCorners facts clauses state24 steps25 = some state25 := by
  decide +kernel

def steps26 : List Step := [⟨.polynomial 15, [47, 49, 103, 20, 73], ⟨129, true, (28987/200000)⟩⟩, ⟨.polynomial 17, [91, 105, 40, 13, 9, 12, 77], ⟨168, true, (23053/200000)⟩⟩, ⟨.polynomial 18, [51, 110, 1, 107, 22, 42, 68], ⟨69, true, (1191/8000)⟩⟩, ⟨.polynomial 70, [10, 21, 87, 31, 26, 101, 70], ⟨79, true, (23789/125000)⟩⟩, ⟨.polynomial 19, [89, 22, 88, 23, 53, 102, 71], ⟨179, true, (161589/1000000)⟩⟩, ⟨.polynomial 20, [90, 101, 89, 6, 54, 102, 63], ⟨246, true, (49283/250000)⟩⟩, ⟨.polynomial 85, [31, 45, 93, 112, 30, 56, 78], ⟨346, true, (134827/500000)⟩⟩, ⟨.polynomial 72, [90, 113, 110, 57, 55, 97, 44], ⟨15, true, (17937/125000)⟩⟩]
def state26 : List Endpoint := [⟨15, true, (17937/125000)⟩, ⟨346, true, (134827/500000)⟩, ⟨246, true, (49283/250000)⟩, ⟨179, true, (161589/1000000)⟩, ⟨79, true, (23789/125000)⟩, ⟨69, true, (1191/8000)⟩, ⟨168, true, (23053/200000)⟩, ⟨129, true, (28987/200000)⟩] ++ state25
theorem checked26 : replayWithCorners facts clauses state25 steps26 = some state26 := by
  decide +kernel

def steps27 : List Step := [⟨.polynomial 24, [60, 93, 99, 108, 106, 102, 70], ⟨237, true, (88749/250000)⟩⟩, ⟨.polynomial 25, [59, 94, 91, 103, 100, 54, 71], ⟨367, true, (65209/250000)⟩⟩, ⟨.polynomial 26, [92, 59, 90, 55, 12, 95, 72], ⟨679, true, (1971/12500)⟩⟩, ⟨.polynomial 27, [118, 96, 3, 16, 37, 99, 75], ⟨47, true, (70997/500000)⟩⟩, ⟨.polynomial 29, [102, 92, 58, 103, 15, 94, 68], ⟨369, true, (40059/200000)⟩⟩, ⟨.polynomial 30, [105, 44, 5, 3, 39, 95, 89], ⟨167, true, (149631/1000000)⟩⟩, ⟨.polynomial 74, [48, 45, 4], ⟨36, false, (258891/1000000)⟩⟩, ⟨.polynomial 34, [3, 19, 103], ⟨45, true, (184389/500000)⟩⟩]
def state27 : List Endpoint := [⟨45, true, (184389/500000)⟩, ⟨36, false, (258891/1000000)⟩, ⟨167, true, (149631/1000000)⟩, ⟨369, true, (40059/200000)⟩, ⟨47, true, (70997/500000)⟩, ⟨679, true, (1971/12500)⟩, ⟨367, true, (65209/250000)⟩, ⟨237, true, (88749/250000)⟩] ++ state26
theorem checked27 : replayWithCorners facts clauses state26 steps27 = some state27 := by
  decide +kernel

def kept28 : List Endpoint := [⟨45, true, (184389/500000)⟩, ⟨36, false, (258891/1000000)⟩, ⟨167, true, (149631/1000000)⟩, ⟨369, true, (40059/200000)⟩, ⟨47, true, (70997/500000)⟩, ⟨679, true, (1971/12500)⟩, ⟨367, true, (65209/250000)⟩, ⟨237, true, (88749/250000)⟩, ⟨15, true, (17937/125000)⟩, ⟨346, true, (134827/500000)⟩, ⟨246, true, (49283/250000)⟩, ⟨179, true, (161589/1000000)⟩, ⟨79, true, (23789/125000)⟩, ⟨69, true, (1191/8000)⟩, ⟨168, true, (23053/200000)⟩, ⟨129, true, (28987/200000)⟩, ⟨358, true, (111081/1000000)⟩, ⟨126, true, (46811/500000)⟩, ⟨569, true, (35033/200000)⟩, ⟨347, true, (203641/1000000)⟩, ⟨247, true, (134601/500000)⟩, ⟨138, true, (2239/15625)⟩, ⟨38, true, (50867/500000)⟩, ⟨236, true, (19007/125000)⟩, ⟨56, true, (147821/1000000)⟩, ⟨568, true, (196361/500000)⟩, ⟨145, true, (309239/1000000)⟩, ⟨48, true, (433117/1000000)⟩, ⟨13, true, (152737/500000)⟩, ⟨27, true, (5927/20000)⟩, ⟨279, false, (9459/20000)⟩, ⟨67, true, (2207/20000)⟩, ⟨78, false, (619689/1000000)⟩, ⟨37, false, (630077/1000000)⟩, ⟨469, false, (570603/1000000)⟩, ⟨469, true, (400077/1000000)⟩, ⟨279, true, (334981/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨459, false, (357739193317/1000000000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked28 : references state27 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 21, 22, 24, 25, 26, 27, 29, 31, 40, 42, 43, 45, 47, 49, 50, 51, 57, 67, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept28 := by decide +kernel

def steps28 : List Step := [⟨.polynomial 36, [4, 12, 64], ⟨49, true, (212653/500000)⟩⟩, ⟨.polynomial 38, [8, 79, 72], ⟨235, true, (135249/250000)⟩⟩, ⟨.polynomial 75, [25, 78, 5], ⟨239, true, (445351/1000000)⟩⟩, ⟨.polynomial 39, [23, 39, 67], ⟨249, true, (697183/1000000)⟩⟩, ⟨.polynomial 40, [83, 80, 22], ⟨259, true, (72233/200000)⟩⟩, ⟨.polynomial 41, [22, 82, 7], ⟨127, true, (336253/1000000)⟩⟩, ⟨.polynomial 42, [83, 82, 11], ⟨279, true, (1074/3125)⟩⟩, ⟨.polynomial 43, [26, 76, 71], ⟨349, true, (389641/1000000)⟩⟩]
def state28 : List Endpoint := [⟨349, true, (389641/1000000)⟩, ⟨279, true, (1074/3125)⟩, ⟨127, true, (336253/1000000)⟩, ⟨259, true, (72233/200000)⟩, ⟨249, true, (697183/1000000)⟩, ⟨239, true, (445351/1000000)⟩, ⟨235, true, (135249/250000)⟩, ⟨49, true, (212653/500000)⟩] ++ kept28
theorem checked28 : replayWithCorners facts clauses kept28 steps28 = some state28 := by
  decide +kernel

def steps29 : List Step := [⟨.polynomial 44, [79, 14, 70], ⟨356, true, (111709/250000)⟩⟩, ⟨.polynomial 46, [74, 49, 20], ⟨479, false, (2263/12500)⟩⟩, ⟨.polynomial 46, [75, 74, 21], ⟨149, true, (347589/1000000)⟩⟩, ⟨.polynomial 48, [6, 69], ⟨59, true, (139729/1000000)⟩⟩, ⟨.polynomial 49, [41, 42], ⟨29, true, (79671/500000)⟩⟩, ⟨.polynomial 77, [2, 47], ⟨169, true, (9607/62500)⟩⟩, ⟨.polynomial 78, [49, 54], ⟨146, true, (22971/100000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [72, 24, 100, 101, 23, 87, 41], ⟨156, true, (54129/250000)⟩⟩]
def state29 : List Endpoint := [⟨156, true, (54129/250000)⟩, ⟨146, true, (22971/100000)⟩, ⟨169, true, (9607/62500)⟩, ⟨29, true, (79671/500000)⟩, ⟨59, true, (139729/1000000)⟩, ⟨149, true, (347589/1000000)⟩, ⟨479, false, (2263/12500)⟩, ⟨356, true, (111709/250000)⟩] ++ state28
theorem checked29 : replayWithCorners facts clauses state28 steps29 = some state29 := by
  decide +kernel

def steps30 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 7, 40, 102, 43, 89, 83], ⟨468, true, (269633/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [50, 23, 48, 103, 39, 49], ⟨68, false, (118403/500000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [73, 1, 100, 103, 18, 102], ⟨56, true, (3709/25000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [74, 2, 101, 104, 75, 94, 35], ⟨356, false, (585191/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [70, 90, 37, 43, 40, 39, 85], ⟨467, true, (134597/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [71, 91, 38, 44, 17, 13, 10], ⟨469, true, (404279/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [71, 25, 98, 45, 111, 50, 105], ⟨16, true, (119849/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [70, 8, 40, 33, 104, 96, 44], ⟨368, true, (104481/1000000)⟩⟩]
def state30 : List Endpoint := [⟨368, true, (104481/1000000)⟩, ⟨16, true, (119849/1000000)⟩, ⟨469, true, (404279/1000000)⟩, ⟨467, true, (134597/1000000)⟩, ⟨356, false, (585191/1000000)⟩, ⟨56, true, (3709/25000)⟩, ⟨68, false, (118403/500000)⟩, ⟨468, true, (269633/1000000)⟩] ++ state29
theorem checked30 : replayWithCorners facts clauses state29 steps30 = some state30 := by
  decide +kernel

def steps31 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [70, 2, 100, 34, 70], ⟨246, false, (37827/100000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [71, 3, 101, 35, 20, 91], ⟨569, true, (176643/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [56, 31, 102, 103, 33, 23], ⟨236, true, (78689/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,1, true⟩, [57, 32, 103, 104, 21, 42], ⟨126, true, (94619/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [58, 33, 104, 105, 77, 97], ⟨369, false, (428233/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,5, true⟩, [59, 34, 105, 106, 77, 71, 70], ⟨456, false, (490749/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [60, 35, 106, 107, 77, 95, 19], ⟨146, false, (437299/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [61, 36, 107, 108, 77, 21], ⟨469, false, (17713/31250)⟩⟩]
def state31 : List Endpoint := [⟨469, false, (17713/31250)⟩, ⟨146, false, (437299/1000000)⟩, ⟨456, false, (490749/1000000)⟩, ⟨369, false, (428233/1000000)⟩, ⟨126, true, (94619/1000000)⟩, ⟨236, true, (78689/500000)⟩, ⟨569, true, (176643/1000000)⟩, ⟨246, false, (37827/100000)⟩] ++ state30
theorem checked31 : replayWithCorners facts clauses state30 steps31 = some state31 := by
  decide +kernel

def steps32 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [12, 94, 38, 103, 88, 33], ⟨37, false, (628073/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,5, true⟩, [13, 95, 39, 104, 120, 14], ⟨57, true, (133869/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [14, 96, 40, 105, 62, 42, 11], ⟨17, true, (159889/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [15, 97, 41, 106, 57, 88, 17], ⟨78, false, (308713/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 3,6, false⟩, [16, 98, 42, 107, 16], ⟨367, false, (399191/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [17, 99, 43, 108, 109, 21], ⟨157, true, (31251/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [81, 0, 103, 106, 21, 63, 52], ⟨678, true, (218793/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [9, 101, 18, 107, 38, 27, 52], ⟨79, true, (9779/50000)⟩⟩]
def state32 : List Endpoint := [⟨79, true, (9779/50000)⟩, ⟨678, true, (218793/1000000)⟩, ⟨157, true, (31251/250000)⟩, ⟨367, false, (399191/1000000)⟩, ⟨78, false, (308713/500000)⟩, ⟨17, true, (159889/1000000)⟩, ⟨57, true, (133869/1000000)⟩, ⟨37, false, (628073/1000000)⟩] ++ state31
theorem checked32 : replayWithCorners facts clauses state31 steps32 = some state32 := by
  decide +kernel

def kept33 : List Endpoint := [⟨79, true, (9779/50000)⟩, ⟨678, true, (218793/1000000)⟩, ⟨157, true, (31251/250000)⟩, ⟨367, false, (399191/1000000)⟩, ⟨78, false, (308713/500000)⟩, ⟨17, true, (159889/1000000)⟩, ⟨57, true, (133869/1000000)⟩, ⟨37, false, (628073/1000000)⟩, ⟨469, false, (17713/31250)⟩, ⟨146, false, (437299/1000000)⟩, ⟨369, false, (428233/1000000)⟩, ⟨126, true, (94619/1000000)⟩, ⟨236, true, (78689/500000)⟩, ⟨569, true, (176643/1000000)⟩, ⟨246, false, (37827/100000)⟩, ⟨368, true, (104481/1000000)⟩, ⟨16, true, (119849/1000000)⟩, ⟨469, true, (404279/1000000)⟩, ⟨356, false, (585191/1000000)⟩, ⟨468, true, (269633/1000000)⟩, ⟨156, true, (54129/250000)⟩, ⟨146, true, (22971/100000)⟩, ⟨169, true, (9607/62500)⟩, ⟨29, true, (79671/500000)⟩, ⟨59, true, (139729/1000000)⟩, ⟨149, true, (347589/1000000)⟩, ⟨356, true, (111709/250000)⟩, ⟨349, true, (389641/1000000)⟩, ⟨279, true, (1074/3125)⟩, ⟨249, true, (697183/1000000)⟩, ⟨235, true, (135249/250000)⟩, ⟨167, true, (149631/1000000)⟩, ⟨369, true, (40059/200000)⟩, ⟨47, true, (70997/500000)⟩, ⟨367, true, (65209/250000)⟩, ⟨237, true, (88749/250000)⟩, ⟨15, true, (17937/125000)⟩, ⟨179, true, (161589/1000000)⟩, ⟨69, true, (1191/8000)⟩, ⟨129, true, (28987/200000)⟩, ⟨358, true, (111081/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked33 : references state32 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 20, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 36, 38, 42, 43, 44, 46, 47, 48, 51, 53, 55, 56, 77, 78, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept33 := by decide +kernel

def steps33 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [44, 37, 67, 68, 88, 16, 38], ⟨67, true, (5533/50000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [45, 38, 68, 69, 84, 30], ⟨247, true, (134661/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [46, 39, 69, 70, 51, 41], ⟨279, false, (58847/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [47, 40, 70, 71, 80, 30], ⟨347, true, (101833/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [48, 41, 71, 72, 25, 21], ⟨467, true, (67673/500000)⟩⟩, ⟨.polynomial 56, [94, 21, 78], ⟨13, true, (305849/1000000)⟩⟩, ⟨.polynomial 86, [95, 5, 40], ⟨37, true, (29031/62500)⟩⟩, ⟨.polynomial 57, [40, 13, 78], ⟨45, true, (368863/1000000)⟩⟩]
def state33 : List Endpoint := [⟨45, true, (368863/1000000)⟩, ⟨37, true, (29031/62500)⟩, ⟨13, true, (305849/1000000)⟩, ⟨467, true, (67673/500000)⟩, ⟨347, true, (101833/500000)⟩, ⟨279, false, (58847/125000)⟩, ⟨247, true, (134661/500000)⟩, ⟨67, true, (5533/50000)⟩] ++ kept33
theorem checked33 : replayWithCorners facts clauses kept33 steps33 = some state33 := by
  decide +kernel

def steps34 : List Step := [⟨.polynomial 58, [96, 93, 27], ⟨48, true, (455633/1000000)⟩⟩, ⟨.polynomial 60, [21, 20, 82], ⟨123, true, (344997/1000000)⟩⟩, ⟨.polynomial 79, [22, 89, 42], ⟨239, true, (450673/1000000)⟩⟩, ⟨.polynomial 80, [9, 39, 78], ⟨249, true, (353001/500000)⟩⟩, ⟨.polynomial 61, [94, 23, 32], ⟨125, true, (80827/200000)⟩⟩, ⟨.polynomial 62, [95, 92, 26], ⟨259, true, (362643/1000000)⟩⟩, ⟨.polynomial 81, [11, 94, 93], ⟨679, false, (35597/125000)⟩⟩, ⟨.polynomial 1, [11, 87, 82], ⟨349, true, (194833/500000)⟩⟩]
def state34 : List Endpoint := [⟨349, true, (194833/500000)⟩, ⟨679, false, (35597/125000)⟩, ⟨259, true, (362643/1000000)⟩, ⟨125, true, (80827/200000)⟩, ⟨249, true, (353001/500000)⟩, ⟨239, true, (450673/1000000)⟩, ⟨123, true, (344997/1000000)⟩, ⟨48, true, (455633/1000000)⟩] ++ state33
theorem checked34 : replayWithCorners facts clauses state33 steps34 = some state34 := by
  decide +kernel

def steps35 : List Step := [⟨.polynomial 2, [87, 84, 18], ⟨145, true, (77751/250000)⟩⟩, ⟨.polynomial 63, [88, 12, 82], ⟨456, true, (160673/500000)⟩⟩, ⟨.polynomial 64, [83, 82, 19], ⟨568, true, (404793/1000000)⟩⟩, ⟨.polynomial 4, [11, 104, 107, 106, 77], ⟨56, true, (37093/250000)⟩⟩, ⟨.polynomial 82, [55, 99, 9, 100, 17], ⟨236, true, (39789/250000)⟩⟩, ⟨.polynomial 6, [114, 61, 111, 105, 75], ⟨38, true, (20347/200000)⟩⟩, ⟨.polynomial 7, [12, 98, 106, 99, 77], ⟨138, true, (14499/100000)⟩⟩, ⟨.polynomial 87, [107, 7, 12, 99, 78], ⟨389, true, (4187/31250)⟩⟩]
def state35 : List Endpoint := [⟨389, true, (4187/31250)⟩, ⟨138, true, (14499/100000)⟩, ⟨38, true, (20347/200000)⟩, ⟨236, true, (39789/250000)⟩, ⟨56, true, (37093/250000)⟩, ⟨568, true, (404793/1000000)⟩, ⟨456, true, (160673/500000)⟩, ⟨145, true, (77751/250000)⟩] ++ state34
theorem checked35 : replayWithCorners facts clauses state34 steps35 = some state35 := by
  decide +kernel

def steps36 : List Step := [⟨.polynomial 8, [107, 91, 12, 92, 68], ⟨247, true, (67801/250000)⟩⟩, ⟨.polynomial 9, [102, 92, 9, 93, 69], ⟨347, true, (25459/125000)⟩⟩, ⟨.polynomial 67, [103, 48, 99, 51, 35], ⟨139, true, (272299/1000000)⟩⟩, ⟨.polynomial 68, [109, 44, 106, 9, 41], ⟨569, true, (178399/1000000)⟩⟩, ⟨.polynomial 84, [108, 50, 107, 59, 13], ⟨126, true, (99063/1000000)⟩⟩, ⟨.polynomial 88, [22, 94, 28, 103, 32], ⟨57, true, (66997/500000)⟩⟩, ⟨.polynomial 14, [8, 100, 117, 106, 88], ⟨358, true, (55541/500000)⟩⟩, ⟨.polynomial 15, [54, 56, 117, 19, 88], ⟨129, true, (14777/100000)⟩⟩]
def state36 : List Endpoint := [⟨129, true, (14777/100000)⟩, ⟨358, true, (55541/500000)⟩, ⟨57, true, (66997/500000)⟩, ⟨126, true, (99063/1000000)⟩, ⟨569, true, (178399/1000000)⟩, ⟨139, true, (272299/1000000)⟩, ⟨347, true, (25459/125000)⟩, ⟨247, true, (67801/250000)⟩] ++ state35
theorem checked36 : replayWithCorners facts clauses state35 steps36 = some state36 := by
  decide +kernel

def steps37 : List Step := [⟨.polynomial 17, [105, 119, 47, 68, 9, 12, 91], ⟨168, true, (117441/1000000)⟩⟩, ⟨.polynomial 18, [58, 124, 1, 121, 21, 49, 83], ⟨69, true, (151331/1000000)⟩⟩, ⟨.polynomial 19, [102, 20, 101, 21, 59, 115, 85], ⟨179, true, (165217/1000000)⟩⟩, ⟨.polynomial 20, [103, 114, 102, 6, 60, 115, 78], ⟨246, true, (25131/125000)⟩⟩, ⟨.polynomial 85, [28, 51, 106, 125, 27, 62, 92], ⟨346, true, (71763/250000)⟩⟩, ⟨.polynomial 72, [103, 126, 123, 63, 61, 110, 47], ⟨15, true, (73791/500000)⟩⟩, ⟨.polynomial 24, [68, 106, 112, 121, 119, 115, 84], ⟨237, true, (356463/1000000)⟩⟩, ⟨.polynomial 89, [36, 85, 120, 64, 25, 107, 122], ⟨579, false, (246349/1000000)⟩⟩]
def state37 : List Endpoint := [⟨579, false, (246349/1000000)⟩, ⟨237, true, (356463/1000000)⟩, ⟨15, true, (73791/500000)⟩, ⟨346, true, (71763/250000)⟩, ⟨246, true, (25131/125000)⟩, ⟨179, true, (165217/1000000)⟩, ⟨69, true, (151331/1000000)⟩, ⟨168, true, (117441/1000000)⟩] ++ state36
theorem checked37 : replayWithCorners facts clauses state36 steps37 = some state37 := by
  decide +kernel

def kept38 : List Endpoint := [⟨579, false, (246349/1000000)⟩, ⟨237, true, (356463/1000000)⟩, ⟨15, true, (73791/500000)⟩, ⟨346, true, (71763/250000)⟩, ⟨246, true, (25131/125000)⟩, ⟨179, true, (165217/1000000)⟩, ⟨69, true, (151331/1000000)⟩, ⟨168, true, (117441/1000000)⟩, ⟨129, true, (14777/100000)⟩, ⟨358, true, (55541/500000)⟩, ⟨57, true, (66997/500000)⟩, ⟨126, true, (99063/1000000)⟩, ⟨569, true, (178399/1000000)⟩, ⟨139, true, (272299/1000000)⟩, ⟨347, true, (25459/125000)⟩, ⟨247, true, (67801/250000)⟩, ⟨389, true, (4187/31250)⟩, ⟨138, true, (14499/100000)⟩, ⟨38, true, (20347/200000)⟩, ⟨236, true, (39789/250000)⟩, ⟨56, true, (37093/250000)⟩, ⟨568, true, (404793/1000000)⟩, ⟨145, true, (77751/250000)⟩, ⟨48, true, (455633/1000000)⟩, ⟨13, true, (305849/1000000)⟩, ⟨279, false, (58847/125000)⟩, ⟨67, true, (5533/50000)⟩, ⟨79, true, (9779/50000)⟩, ⟨367, false, (399191/1000000)⟩, ⟨78, false, (308713/500000)⟩, ⟨17, true, (159889/1000000)⟩, ⟨37, false, (628073/1000000)⟩, ⟨469, false, (17713/31250)⟩, ⟨146, false, (437299/1000000)⟩, ⟨16, true, (119849/1000000)⟩, ⟨469, true, (404279/1000000)⟩, ⟨356, false, (585191/1000000)⟩, ⟨146, true, (22971/100000)⟩, ⟨169, true, (9607/62500)⟩, ⟨149, true, (347589/1000000)⟩, ⟨356, true, (111709/250000)⟩, ⟨279, true, (1074/3125)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨35, true, (347/500)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked38 : references state37 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 31, 34, 37, 39, 40, 43, 44, 45, 47, 48, 49, 56, 57, 58, 61, 62, 65, 66, 68, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept38 := by decide +kernel

def steps38 : List Step := [⟨.polynomial 25, [40, 69, 66, 78, 75, 37, 47], ⟨367, true, (66229/250000)⟩⟩, ⟨.polynomial 26, [67, 40, 65, 38, 13, 70, 48], ⟨679, true, (161329/1000000)⟩⟩, ⟨.polynomial 90, [95, 37, 10, 91, 89, 6, 35], ⟨29, true, (1001/6250)⟩⟩, ⟨.polynomial 27, [94, 72, 5, 17, 27, 75, 52], ⟨47, true, (143007/1000000)⟩⟩, ⟨.polynomial 29, [78, 68, 42, 79, 17, 70, 46], ⟨369, true, (105033/500000)⟩⟩, ⟨.polynomial 30, [81, 31, 7, 4, 29, 71, 65], ⟨167, true, (18977/125000)⟩⟩, ⟨.polynomial 74, [37, 32, 5], ⟨36, false, (252497/1000000)⟩⟩, ⟨.polynomial 74, [97, 33, 6], ⟨37, true, (14643/31250)⟩⟩]
def state38 : List Endpoint := [⟨37, true, (14643/31250)⟩, ⟨36, false, (252497/1000000)⟩, ⟨167, true, (18977/125000)⟩, ⟨369, true, (105033/500000)⟩, ⟨47, true, (143007/1000000)⟩, ⟨29, true, (1001/6250)⟩, ⟨679, true, (161329/1000000)⟩, ⟨367, true, (66229/250000)⟩] ++ kept38
theorem checked38 : replayWithCorners facts clauses kept38 steps38 = some state38 := by
  decide +kernel

def steps39 : List Step := [⟨.polynomial 34, [4, 18, 80], ⟨45, true, (370001/1000000)⟩⟩, ⟨.polynomial 36, [5, 36, 77], ⟨49, true, (431587/1000000)⟩⟩, ⟨.polynomial 37, [44, 96, 17], ⟨18, true, (33029/100000)⟩⟩, ⟨.polynomial 38, [12, 93, 86], ⟨235, true, (542463/1000000)⟩⟩, ⟨.polynomial 75, [31, 92, 7], ⟨239, true, (231111/500000)⟩⟩, ⟨.polynomial 39, [28, 54, 81], ⟨249, true, (176971/250000)⟩⟩, ⟨.polynomial 40, [97, 94, 26], ⟨259, true, (364399/1000000)⟩⟩, ⟨.polynomial 41, [26, 96, 9], ⟨127, true, (343879/1000000)⟩⟩]
def state39 : List Endpoint := [⟨127, true, (343879/1000000)⟩, ⟨259, true, (364399/1000000)⟩, ⟨249, true, (176971/250000)⟩, ⟨239, true, (231111/500000)⟩, ⟨235, true, (542463/1000000)⟩, ⟨18, true, (33029/100000)⟩, ⟨49, true, (431587/1000000)⟩, ⟨45, true, (370001/1000000)⟩] ++ state38
theorem checked39 : replayWithCorners facts clauses state38 steps39 = some state39 := by
  decide +kernel

def steps40 : List Step := [⟨.polynomial 42, [97, 96, 14], ⟨279, true, (347329/1000000)⟩⟩, ⟨.polynomial 43, [31, 90, 85], ⟨349, true, (48709/125000)⟩⟩, ⟨.polynomial 44, [93, 17, 84], ⟨356, true, (112729/250000)⟩⟩, ⟨.polynomial 91, [65, 87, 19], ⟨459, false, (355869/1000000)⟩⟩, ⟨.polynomial 46, [89, 65, 25], ⟨479, false, (44353/250000)⟩⟩, ⟨.polynomial 46, [90, 89, 26], ⟨149, true, (351217/1000000)⟩⟩, ⟨.polynomial 48, [7, 84], ⟨59, true, (7049/50000)⟩⟩, ⟨.polynomial 77, [1, 55], ⟨169, true, (156617/1000000)⟩⟩]
def state40 : List Endpoint := [⟨169, true, (156617/1000000)⟩, ⟨59, true, (7049/50000)⟩, ⟨149, true, (351217/1000000)⟩, ⟨479, false, (44353/250000)⟩, ⟨459, false, (355869/1000000)⟩, ⟨356, true, (112729/250000)⟩, ⟨349, true, (48709/125000)⟩, ⟨279, true, (347329/1000000)⟩] ++ state39
theorem checked40 : replayWithCorners facts clauses state39 steps40 = some state40 := by
  decide +kernel

def steps41 : List Step := [⟨.polynomial 78, [59, 69], ⟨146, true, (116061/500000)⟩⟩, ⟨.polynomial 92, [47], ⟨134, false, (172249/250000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [89, 30, 115, 118, 56, 10, 95], ⟨167, true, (38039/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [88, 30, 116, 117, 29, 103, 49], ⟨156, true, (54953/250000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [88, 9, 48, 118, 51, 105, 99], ⟨468, true, (141523/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [60, 28, 55, 119, 47, 58], ⟨68, false, (230293/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 0,5, true⟩, [89, 1, 116, 119, 21, 118], ⟨56, true, (148531/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,7, false⟩, [85, 105, 42, 50, 46, 45, 100], ⟨467, true, (135827/1000000)⟩⟩]
def state41 : List Endpoint := [⟨467, true, (135827/1000000)⟩, ⟨56, true, (148531/1000000)⟩, ⟨68, false, (230293/1000000)⟩, ⟨468, true, (141523/500000)⟩, ⟨156, true, (54953/250000)⟩, ⟨167, true, (38039/250000)⟩, ⟨134, false, (172249/250000)⟩, ⟨146, true, (116061/500000)⟩] ++ state40
theorem checked41 : replayWithCorners facts clauses state40 steps41 = some state41 := by
  decide +kernel

def steps42 : List Step := [⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [86, 106, 43, 51, 18, 14, 10], ⟨469, true, (408731/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [86, 28, 113, 52, 126, 57, 120], ⟨16, true, (119897/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [85, 9, 45, 38, 119, 111, 51], ⟨368, true, (6569/62500)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [85, 2, 115, 39, 85], ⟨246, false, (186909/500000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [86, 3, 116, 40, 21, 106], ⟨569, true, (17999/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [62, 35, 117, 118, 38, 24], ⟨236, true, (2527/15625)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [63, 36, 118, 119, 91, 111], ⟨369, false, (106703/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,5, true⟩, [64, 37, 119, 120, 91, 85, 19], ⟨456, false, (489749/1000000)⟩⟩]
def state42 : List Endpoint := [⟨456, false, (489749/1000000)⟩, ⟨369, false, (106703/250000)⟩, ⟨236, true, (2527/15625)⟩, ⟨569, true, (17999/100000)⟩, ⟨246, false, (186909/500000)⟩, ⟨368, true, (6569/62500)⟩, ⟨16, true, (119897/1000000)⟩, ⟨469, true, (408731/1000000)⟩] ++ state41
theorem checked42 : replayWithCorners facts clauses state41 steps42 = some state42 := by
  decide +kernel

def steps43 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [65, 38, 120, 121, 91, 109, 18], ⟨146, false, (217307/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [66, 39, 121, 122, 91, 20], ⟨469, false, (282337/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [78, 108, 41, 117, 102, 35], ⟨37, false, (627057/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [79, 109, 42, 118, 67, 45, 9], ⟨17, true, (161981/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [80, 110, 43, 119, 62, 101, 14], ⟨78, false, (616391/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [81, 111, 44, 120, 121, 17], ⟨157, true, (15691/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [93, 0, 115, 118, 69, 134, 35], ⟨78, true, (222027/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [94, 1, 116, 119, 18, 68, 54], ⟨678, true, (45301/200000)⟩⟩]
def state43 : List Endpoint := [⟨678, true, (45301/200000)⟩, ⟨78, true, (222027/500000)⟩, ⟨157, true, (15691/125000)⟩, ⟨78, false, (616391/1000000)⟩, ⟨17, true, (161981/1000000)⟩, ⟨37, false, (627057/1000000)⟩, ⟨469, false, (282337/500000)⟩, ⟨146, false, (217307/500000)⟩] ++ state42
theorem checked43 : replayWithCorners facts clauses state42 steps43 = some state43 := by
  decide +kernel

def kept44 : List Endpoint := [⟨678, true, (45301/200000)⟩, ⟨78, true, (222027/500000)⟩, ⟨157, true, (15691/125000)⟩, ⟨78, false, (616391/1000000)⟩, ⟨17, true, (161981/1000000)⟩, ⟨37, false, (627057/1000000)⟩, ⟨469, false, (282337/500000)⟩, ⟨146, false, (217307/500000)⟩, ⟨456, false, (489749/1000000)⟩, ⟨369, false, (106703/250000)⟩, ⟨236, true, (2527/15625)⟩, ⟨569, true, (17999/100000)⟩, ⟨246, false, (186909/500000)⟩, ⟨368, true, (6569/62500)⟩, ⟨16, true, (119897/1000000)⟩, ⟨469, true, (408731/1000000)⟩, ⟨467, true, (135827/1000000)⟩, ⟨56, true, (148531/1000000)⟩, ⟨468, true, (141523/500000)⟩, ⟨156, true, (54953/250000)⟩, ⟨167, true, (38039/250000)⟩, ⟨134, false, (172249/250000)⟩, ⟨146, true, (116061/500000)⟩, ⟨169, true, (156617/1000000)⟩, ⟨59, true, (7049/50000)⟩, ⟨149, true, (351217/1000000)⟩, ⟨356, true, (112729/250000)⟩, ⟨349, true, (48709/125000)⟩, ⟨279, true, (347329/1000000)⟩, ⟨249, true, (176971/250000)⟩, ⟨235, true, (542463/1000000)⟩, ⟨49, true, (431587/1000000)⟩, ⟨45, true, (370001/1000000)⟩, ⟨37, true, (14643/31250)⟩, ⟨369, true, (105033/500000)⟩, ⟨29, true, (1001/6250)⟩, ⟨367, true, (66229/250000)⟩, ⟨237, true, (356463/1000000)⟩, ⟨179, true, (165217/1000000)⟩, ⟨69, true, (151331/1000000)⟩, ⟨129, true, (14777/100000)⟩, ⟨358, true, (55541/500000)⟩, ⟨57, true, (66997/500000)⟩, ⟨126, true, (99063/1000000)⟩, ⟨389, true, (4187/31250)⟩, ⟨138, true, (14499/100000)⟩, ⟨367, false, (399191/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨36, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked44 : references state43 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 34, 36, 38, 39, 40, 43, 45, 47, 49, 53, 54, 56, 57, 58, 59, 64, 65, 76, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 140, 141, 142] = some kept44 := by decide +kernel

def steps44 : List Step := [⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [8, 71, 16, 77, 31, 24, 39], ⟨79, true, (198129/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [51, 39, 74, 75, 95, 15, 40], ⟨67, true, (55597/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [52, 40, 75, 76, 91, 31], ⟨247, true, (135803/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [53, 41, 76, 77, 58, 43], ⟨279, false, (470171/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,4, false⟩, [54, 42, 77, 78, 87, 31], ⟨347, true, (203673/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [55, 43, 78, 79, 87, 50, 49], ⟨378, true, (7053/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [56, 44, 79, 80, 28, 21], ⟨467, true, (34203/250000)⟩⟩, ⟨.polynomial 93, [40, 49, 87], ⟨35, true, (69557/100000)⟩⟩]
def state44 : List Endpoint := [⟨35, true, (69557/100000)⟩, ⟨467, true, (34203/250000)⟩, ⟨378, true, (7053/62500)⟩, ⟨347, true, (203673/1000000)⟩, ⟨279, false, (470171/1000000)⟩, ⟨247, true, (135803/500000)⟩, ⟨67, true, (55597/500000)⟩, ⟨79, true, (198129/1000000)⟩] ++ kept44
theorem checked44 : replayWithCorners facts clauses kept44 steps44 = some state44 := by
  decide +kernel

def steps45 : List Step := [⟨.polynomial 56, [103, 22, 87], ⟨13, true, (305897/1000000)⟩⟩, ⟨.polynomial 86, [104, 7, 45], ⟨37, true, (46911/100000)⟩⟩, ⟨.polynomial 58, [104, 101, 28], ⟨48, true, (234523/500000)⟩⟩, ⟨.polynomial 60, [21, 54, 90], ⟨123, true, (353791/1000000)⟩⟩, ⟨.polynomial 79, [22, 97, 46], ⟨239, true, (232397/500000)⟩⟩, ⟨.polynomial 80, [10, 41, 86], ⟨249, true, (142387/200000)⟩⟩, ⟨.polynomial 61, [102, 57, 33], ⟨125, true, (659/1600)⟩⟩, ⟨.polynomial 62, [103, 100, 26], ⟨259, true, (36599/100000)⟩⟩]
def state45 : List Endpoint := [⟨259, true, (36599/100000)⟩, ⟨125, true, (659/1600)⟩, ⟨249, true, (142387/200000)⟩, ⟨239, true, (232397/500000)⟩, ⟨123, true, (353791/1000000)⟩, ⟨48, true, (234523/500000)⟩, ⟨37, true, (46911/100000)⟩, ⟨13, true, (305897/1000000)⟩] ++ state44
theorem checked45 : replayWithCorners facts clauses state44 steps45 = some state45 := by
  decide +kernel

def steps46 : List Step := [⟨.polynomial 81, [12, 102, 101], ⟨679, false, (284171/1000000)⟩⟩, ⟨.polynomial 1, [12, 95, 90], ⟨349, true, (389673/1000000)⟩⟩, ⟨.polynomial 2, [95, 92, 20], ⟨145, true, (38941/125000)⟩⟩, ⟨.polynomial 63, [96, 12, 90], ⟨456, true, (80703/250000)⟩⟩, ⟨.polynomial 64, [91, 90, 20], ⟨568, true, (82501/200000)⟩⟩, ⟨.polynomial 82, [58, 106, 8, 107, 17], ⟨236, true, (40611/250000)⟩⟩, ⟨.polynomial 6, [120, 63, 14, 112, 82], ⟨38, true, (50967/500000)⟩⟩, ⟨.polynomial 7, [11, 105, 113, 106, 84], ⟨138, true, (18299/125000)⟩⟩]
def state46 : List Endpoint := [⟨138, true, (18299/125000)⟩, ⟨38, true, (50967/500000)⟩, ⟨236, true, (40611/250000)⟩, ⟨568, true, (82501/200000)⟩, ⟨456, true, (80703/250000)⟩, ⟨145, true, (38941/125000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨679, false, (284171/1000000)⟩] ++ state45
theorem checked46 : replayWithCorners facts clauses state45 steps46 = some state46 := by
  decide +kernel

def steps47 : List Step := [⟨.polynomial 87, [114, 6, 11, 106, 85], ⟨389, true, (34059/250000)⟩⟩, ⟨.polynomial 8, [114, 98, 11, 99, 75], ⟨247, true, (272471/1000000)⟩⟩, ⟨.polynomial 12, [17, 51, 118, 109, 79], ⟨14, true, (119617/500000)⟩⟩, ⟨.polynomial 67, [110, 50, 106, 52, 34], ⟨139, true, (27853/100000)⟩⟩, ⟨.polynomial 94, [45, 41, 119, 54, 76], ⟨36, true, (46653/500000)⟩⟩, ⟨.polynomial 68, [117, 44, 114, 9, 41], ⟨569, true, (45499/250000)⟩⟩, ⟨.polynomial 84, [116, 53, 115, 50, 13], ⟨126, true, (101051/1000000)⟩⟩, ⟨.polynomial 88, [21, 102, 29, 111, 77], ⟨57, true, (67597/500000)⟩⟩]
def state47 : List Endpoint := [⟨57, true, (67597/500000)⟩, ⟨126, true, (101051/1000000)⟩, ⟨569, true, (45499/250000)⟩, ⟨36, true, (46653/500000)⟩, ⟨139, true, (27853/100000)⟩, ⟨14, true, (119617/500000)⟩, ⟨247, true, (272471/1000000)⟩, ⟨389, true, (34059/250000)⟩] ++ state46
theorem checked47 : replayWithCorners facts clauses state46 steps47 = some state47 := by
  decide +kernel

def kept48 : List Endpoint := [⟨57, true, (67597/500000)⟩, ⟨126, true, (101051/1000000)⟩, ⟨569, true, (45499/250000)⟩, ⟨36, true, (46653/500000)⟩, ⟨139, true, (27853/100000)⟩, ⟨14, true, (119617/500000)⟩, ⟨247, true, (272471/1000000)⟩, ⟨389, true, (34059/250000)⟩, ⟨138, true, (18299/125000)⟩, ⟨38, true, (50967/500000)⟩, ⟨236, true, (40611/250000)⟩, ⟨568, true, (82501/200000)⟩, ⟨145, true, (38941/125000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨259, true, (36599/100000)⟩, ⟨125, true, (659/1600)⟩, ⟨249, true, (142387/200000)⟩, ⟨48, true, (234523/500000)⟩, ⟨13, true, (305897/1000000)⟩, ⟨35, true, (69557/100000)⟩, ⟨467, true, (34203/250000)⟩, ⟨378, true, (7053/62500)⟩, ⟨347, true, (203673/1000000)⟩, ⟨279, false, (470171/1000000)⟩, ⟨67, true, (55597/500000)⟩, ⟨79, true, (198129/1000000)⟩, ⟨678, true, (45301/200000)⟩, ⟨78, true, (222027/500000)⟩, ⟨78, false, (616391/1000000)⟩, ⟨17, true, (161981/1000000)⟩, ⟨37, false, (627057/1000000)⟩, ⟨469, false, (282337/500000)⟩, ⟨146, false, (217307/500000)⟩, ⟨369, false, (106703/250000)⟩, ⟨368, true, (6569/62500)⟩, ⟨16, true, (119897/1000000)⟩, ⟨469, true, (408731/1000000)⟩, ⟨56, true, (148531/1000000)⟩, ⟨134, false, (172249/250000)⟩, ⟨146, true, (116061/500000)⟩, ⟨169, true, (156617/1000000)⟩, ⟨59, true, (7049/50000)⟩, ⟨149, true, (351217/1000000)⟩, ⟨356, true, (112729/250000)⟩, ⟨279, true, (347329/1000000)⟩, ⟨235, true, (542463/1000000)⟩, ⟨45, true, (370001/1000000)⟩, ⟨29, true, (1001/6250)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨135, false, (215101/250000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked48 : references state47 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 18, 21, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 39, 41, 45, 46, 47, 49, 53, 54, 55, 56, 57, 58, 60, 62, 64, 67, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 128, 129, 130] = some kept48 := by decide +kernel

def steps48 : List Step := [⟨.polynomial 14, [9, 77, 94, 83, 65], ⟨358, true, (111109/1000000)⟩⟩, ⟨.polynomial 15, [48, 43, 94, 17, 65], ⟨129, true, (299/2000)⟩⟩, ⟨.polynomial 95, [44, 5, 6, 97, 15, 37, 40], ⟨69, true, (19121/125000)⟩⟩, ⟨.polynomial 96, [83, 30, 37, 32, 11, 27, 33], ⟨168, true, (14871/125000)⟩⟩, ⟨.polynomial 19, [79, 18, 78, 19, 46, 92, 62], ⟨179, true, (167399/1000000)⟩⟩, ⟨.polynomial 20, [80, 91, 79, 6, 47, 92, 55], ⟨246, true, (203141/1000000)⟩⟩, ⟨.polynomial 85, [52, 40, 83, 9, 23, 49, 69], ⟨346, true, (37067/125000)⟩⟩, ⟨.polynomial 72, [80, 10, 100, 50, 48, 87, 40], ⟨15, true, (149301/1000000)⟩⟩]
def state48 : List Endpoint := [⟨15, true, (149301/1000000)⟩, ⟨346, true, (37067/125000)⟩, ⟨246, true, (203141/1000000)⟩, ⟨179, true, (167399/1000000)⟩, ⟨168, true, (14871/125000)⟩, ⟨69, true, (19121/125000)⟩, ⟨129, true, (299/2000)⟩, ⟨358, true, (111109/1000000)⟩] ++ kept48
theorem checked48 : replayWithCorners facts clauses kept48 steps48 = some state48 := by
  decide +kernel

def steps49 : List Step := [⟨.polynomial 24, [53, 83, 89, 98, 96, 92, 61], ⟨237, true, (44597/125000)⟩⟩, ⟨.polynomial 89, [32, 62, 97, 51, 23, 84, 99], ⟨579, false, (244733/1000000)⟩⟩, ⟨.polynomial 25, [53, 85, 82, 94, 91, 49, 63], ⟨367, true, (133151/500000)⟩⟩, ⟨.polynomial 26, [83, 53, 81, 50, 13, 86, 64], ⟨679, true, (163387/1000000)⟩⟩, ⟨.polynomial 90, [109, 48, 10, 107, 105, 6, 44], ⟨29, true, (4073/25000)⟩⟩, ⟨.polynomial 27, [32, 88, 5, 35, 31, 91, 68], ⟨47, true, (143589/1000000)⟩⟩, ⟨.polynomial 29, [94, 84, 54, 95, 18, 86, 62], ⟨369, true, (53441/250000)⟩⟩, ⟨.polynomial 30, [97, 39, 7, 4, 33, 87, 81], ⟨167, true, (30589/200000)⟩⟩]
def state49 : List Endpoint := [⟨167, true, (30589/200000)⟩, ⟨369, true, (53441/250000)⟩, ⟨47, true, (143589/1000000)⟩, ⟨29, true, (4073/25000)⟩, ⟨679, true, (163387/1000000)⟩, ⟨367, true, (133151/500000)⟩, ⟨579, false, (244733/1000000)⟩, ⟨237, true, (44597/125000)⟩] ++ state48
theorem checked49 : replayWithCorners facts clauses state48 steps49 = some state49 := by
  decide +kernel

def steps50 : List Step := [⟨.polynomial 97, [19, 51, 96], ⟨13, true, (306203/1000000)⟩⟩, ⟨.polynomial 74, [47, 41, 6], ⟨36, false, (249561/1000000)⟩⟩, ⟨.polynomial 74, [21, 42, 7], ⟨37, true, (235401/500000)⟩⟩, ⟨.polynomial 36, [5, 44, 93], ⟨49, true, (217359/500000)⟩⟩, ⟨.polynomial 37, [55, 112, 16], ⟨18, true, (66373/200000)⟩⟩, ⟨.polynomial 38, [12, 109, 102], ⟨235, true, (67847/125000)⟩⟩, ⟨.polynomial 75, [32, 108, 7], ⟨239, true, (58651/125000)⟩⟩, ⟨.polynomial 39, [29, 67, 97], ⟨249, true, (891/1250)⟩⟩]
def state50 : List Endpoint := [⟨249, true, (891/1250)⟩, ⟨239, true, (58651/125000)⟩, ⟨235, true, (67847/125000)⟩, ⟨18, true, (66373/200000)⟩, ⟨49, true, (217359/500000)⟩, ⟨37, true, (235401/500000)⟩, ⟨36, false, (249561/1000000)⟩, ⟨13, true, (306203/1000000)⟩] ++ state49
theorem checked50 : replayWithCorners facts clauses state49 steps50 = some state50 := by
  decide +kernel

def steps51 : List Step := [⟨.polynomial 40, [113, 110, 26], ⟨259, true, (91999/250000)⟩⟩, ⟨.polynomial 41, [26, 112, 9], ⟨127, true, (86749/250000)⟩⟩, ⟨.polynomial 42, [113, 112, 14], ⟨279, true, (349387/1000000)⟩⟩, ⟨.polynomial 44, [108, 16, 99], ⟨356, true, (226151/500000)⟩⟩, ⟨.polynomial 91, [80, 102, 18], ⟨459, false, (354253/1000000)⟩⟩, ⟨.polynomial 46, [104, 80, 24], ⟨479, false, (17523/100000)⟩⟩, ⟨.polynomial 46, [105, 104, 25], ⟨149, true, (353399/1000000)⟩⟩, ⟨.polynomial 48, [6, 99], ⟨59, true, (35593/250000)⟩⟩]
def state51 : List Endpoint := [⟨59, true, (35593/250000)⟩, ⟨149, true, (353399/1000000)⟩, ⟨479, false, (17523/100000)⟩, ⟨459, false, (354253/1000000)⟩, ⟨356, true, (226151/500000)⟩, ⟨279, true, (349387/1000000)⟩, ⟨127, true, (86749/250000)⟩, ⟨259, true, (91999/250000)⟩] ++ state50
theorem checked51 : replayWithCorners facts clauses state50 steps51 = some state51 := by
  decide +kernel

def steps52 : List Step := [⟨.polynomial 77, [1, 63], ⟨169, true, (15833/100000)⟩⟩, ⟨.polynomial 78, [69, 84], ⟨146, true, (234679/1000000)⟩⟩, ⟨.polynomial 92, [46], ⟨134, false, (86059/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [104, 29, 130, 131, 64, 9, 110], ⟨167, true, (153531/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [103, 29, 131, 39, 28, 118, 48], ⟨156, true, (110619/500000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [103, 9, 74, 40, 54, 120, 114], ⟨468, true, (290681/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [68, 27, 62, 41, 47, 66], ⟨68, false, (227241/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [104, 1, 131, 134, 105, 124, 38], ⟨356, false, (585187/1000000)⟩⟩]
def state52 : List Endpoint := [⟨356, false, (585187/1000000)⟩, ⟨68, false, (227241/1000000)⟩, ⟨468, true, (290681/1000000)⟩, ⟨156, true, (110619/500000)⟩, ⟨167, true, (153531/1000000)⟩, ⟨134, false, (86059/125000)⟩, ⟨146, true, (234679/1000000)⟩, ⟨169, true, (15833/100000)⟩] ++ state51
theorem checked52 : replayWithCorners facts clauses state51 steps52 = some state52 := by
  decide +kernel

def kept53 : List Endpoint := [⟨356, false, (585187/1000000)⟩, ⟨68, false, (227241/1000000)⟩, ⟨468, true, (290681/1000000)⟩, ⟨156, true, (110619/500000)⟩, ⟨167, true, (153531/1000000)⟩, ⟨134, false, (86059/125000)⟩, ⟨146, true, (234679/1000000)⟩, ⟨169, true, (15833/100000)⟩, ⟨59, true, (35593/250000)⟩, ⟨149, true, (353399/1000000)⟩, ⟨479, false, (17523/100000)⟩, ⟨459, false, (354253/1000000)⟩, ⟨356, true, (226151/500000)⟩, ⟨279, true, (349387/1000000)⟩, ⟨259, true, (91999/250000)⟩, ⟨249, true, (891/1250)⟩, ⟨239, true, (58651/125000)⟩, ⟨235, true, (67847/125000)⟩, ⟨18, true, (66373/200000)⟩, ⟨49, true, (217359/500000)⟩, ⟨37, true, (235401/500000)⟩, ⟨36, false, (249561/1000000)⟩, ⟨13, true, (306203/1000000)⟩, ⟨369, true, (53441/250000)⟩, ⟨29, true, (4073/25000)⟩, ⟨679, true, (163387/1000000)⟩, ⟨367, true, (133151/500000)⟩, ⟨237, true, (44597/125000)⟩, ⟨15, true, (149301/1000000)⟩, ⟨246, true, (203141/1000000)⟩, ⟨179, true, (167399/1000000)⟩, ⟨168, true, (14871/125000)⟩, ⟨69, true, (19121/125000)⟩, ⟨129, true, (299/2000)⟩, ⟨358, true, (111109/1000000)⟩, ⟨57, true, (67597/500000)⟩, ⟨126, true, (101051/1000000)⟩, ⟨36, true, (46653/500000)⟩, ⟨14, true, (119617/500000)⟩, ⟨389, true, (34059/250000)⟩, ⟨138, true, (18299/125000)⟩, ⟨38, true, (50967/500000)⟩, ⟨236, true, (40611/250000)⟩, ⟨568, true, (82501/200000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨48, true, (234523/500000)⟩, ⟨467, true, (34203/250000)⟩, ⟨378, true, (7053/62500)⟩, ⟨279, false, (470171/1000000)⟩, ⟨67, true, (55597/500000)⟩, ⟨678, true, (45301/200000)⟩, ⟨78, false, (616391/1000000)⟩, ⟨37, false, (627057/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked53 : references state52 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 43, 45, 47, 48, 49, 50, 51, 53, 57, 60, 61, 63, 64, 66, 68, 70, 88, 89, 90, 91, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138] = some kept53 := by decide +kernel

def steps53 : List Step := [⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [51, 50, 96, 49, 52, 47], ⟨367, false, (398973/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [65, 85, 37, 43, 16, 45, 10], ⟨469, true, (82217/200000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [65, 25, 92, 44, 103, 24, 99], ⟨16, true, (119941/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,1), 6, 3,8, false⟩, [64, 9, 39, 32, 98, 90, 43], ⟨368, true, (105559/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [64, 2, 94, 33, 64], ⟨246, false, (46433/125000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [65, 3, 95, 34, 19, 85], ⟨569, true, (91329/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [54, 31, 96, 97, 33, 22], ⟨236, true, (163379/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [55, 32, 97, 98, 70, 90], ⟨369, false, (85283/200000)⟩⟩]
def state53 : List Endpoint := [⟨369, false, (85283/200000)⟩, ⟨236, true, (163379/1000000)⟩, ⟨569, true, (91329/500000)⟩, ⟨246, false, (46433/125000)⟩, ⟨368, true, (105559/1000000)⟩, ⟨16, true, (119941/1000000)⟩, ⟨469, true, (82217/200000)⟩, ⟨367, false, (398973/1000000)⟩] ++ kept53
theorem checked53 : replayWithCorners facts clauses kept53 steps53 = some state53 := by
  decide +kernel

def steps54 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 4,5, true⟩, [56, 33, 98, 99, 70, 65, 19], ⟨456, false, (122313/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [57, 34, 99, 100, 70, 88, 18], ⟨146, false, (43363/100000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [58, 35, 100, 101, 70, 20], ⟨469, false, (281921/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [11, 87, 37, 96, 81, 32], ⟨37, false, (626589/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,1, true⟩, [12, 88, 38, 97, 34, 40, 9], ⟨17, true, (162903/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [13, 89, 39, 98, 54, 80, 14], ⟨78, false, (9623/15625)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [14, 90, 40, 99, 100, 17], ⟨157, true, (25151/200000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [73, 0, 94, 97, 60, 113, 33], ⟨78, true, (17951/40000)⟩⟩]
def state54 : List Endpoint := [⟨78, true, (17951/40000)⟩, ⟨157, true, (25151/200000)⟩, ⟨78, false, (9623/15625)⟩, ⟨17, true, (162903/1000000)⟩, ⟨37, false, (626589/1000000)⟩, ⟨469, false, (281921/500000)⟩, ⟨146, false, (43363/100000)⟩, ⟨456, false, (122313/250000)⟩] ++ state53
theorem checked54 : replayWithCorners facts clauses state53 steps54 = some state54 := by
  decide +kernel

def steps55 : List Step := [⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [74, 1, 95, 98, 18, 59, 47], ⟨678, true, (115601/500000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [8, 93, 63, 99, 36, 25, 49], ⟨79, true, (199957/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [74, 48, 96, 97, 56, 37], ⟨47, true, (71939/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [75, 49, 97, 98, 118, 16, 51], ⟨67, true, (111553/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [76, 50, 98, 99, 114, 35], ⟨247, true, (17041/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [77, 51, 99, 100, 81, 54], ⟨279, false, (469801/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [78, 52, 100, 101, 109, 62, 61], ⟨378, true, (28407/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [79, 53, 101, 102, 29, 21], ⟨467, true, (6893/50000)⟩⟩]
def state55 : List Endpoint := [⟨467, true, (6893/50000)⟩, ⟨378, true, (28407/250000)⟩, ⟨279, false, (469801/1000000)⟩, ⟨247, true, (17041/62500)⟩, ⟨67, true, (111553/1000000)⟩, ⟨47, true, (71939/500000)⟩, ⟨79, true, (199957/1000000)⟩, ⟨678, true, (115601/500000)⟩] ++ state54
theorem checked55 : replayWithCorners facts clauses state54 steps55 = some state55 := by
  decide +kernel

def kept56 : List Endpoint := [⟨467, true, (6893/50000)⟩, ⟨378, true, (28407/250000)⟩, ⟨279, false, (469801/1000000)⟩, ⟨247, true, (17041/62500)⟩, ⟨67, true, (111553/1000000)⟩, ⟨47, true, (71939/500000)⟩, ⟨79, true, (199957/1000000)⟩, ⟨678, true, (115601/500000)⟩, ⟨78, true, (17951/40000)⟩, ⟨157, true, (25151/200000)⟩, ⟨78, false, (9623/15625)⟩, ⟨17, true, (162903/1000000)⟩, ⟨37, false, (626589/1000000)⟩, ⟨469, false, (281921/500000)⟩, ⟨146, false, (43363/100000)⟩, ⟨369, false, (85283/200000)⟩, ⟨236, true, (163379/1000000)⟩, ⟨569, true, (91329/500000)⟩, ⟨246, false, (46433/125000)⟩, ⟨368, true, (105559/1000000)⟩, ⟨16, true, (119941/1000000)⟩, ⟨469, true, (82217/200000)⟩, ⟨367, false, (398973/1000000)⟩, ⟨468, true, (290681/1000000)⟩, ⟨156, true, (110619/500000)⟩, ⟨167, true, (153531/1000000)⟩, ⟨134, false, (86059/125000)⟩, ⟨146, true, (234679/1000000)⟩, ⟨169, true, (15833/100000)⟩, ⟨59, true, (35593/250000)⟩, ⟨149, true, (353399/1000000)⟩, ⟨356, true, (226151/500000)⟩, ⟨279, true, (349387/1000000)⟩, ⟨235, true, (67847/125000)⟩, ⟨37, true, (235401/500000)⟩, ⟨369, true, (53441/250000)⟩, ⟨29, true, (4073/25000)⟩, ⟨367, true, (133151/500000)⟩, ⟨237, true, (44597/125000)⟩, ⟨358, true, (111109/1000000)⟩, ⟨57, true, (67597/500000)⟩, ⟨126, true, (101051/1000000)⟩, ⟨36, true, (46653/500000)⟩, ⟨14, true, (119617/500000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked56 : references state55 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31, 32, 33, 36, 37, 41, 44, 47, 48, 50, 51, 58, 59, 60, 61, 62, 68, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] = some kept56 := by decide +kernel

def steps56 : List Step := [⟨.polynomial 93, [34, 40, 77], ⟨35, true, (174749/250000)⟩⟩, ⟨.polynomial 56, [43, 21, 77], ⟨13, true, (306247/1000000)⟩⟩, ⟨.polynomial 86, [44, 6, 39], ⟨37, true, (471161/1000000)⟩⟩, ⟨.polynomial 57, [8, 43, 77], ⟨45, true, (46509/125000)⟩⟩, ⟨.polynomial 58, [95, 92, 27], ⟨48, true, (476681/1000000)⟩⟩, ⟨.polynomial 59, [10, 11, 75], ⟨49, true, (87367/200000)⟩⟩, ⟨.polynomial 60, [22, 47, 82], ⟨123, true, (35743/100000)⟩⟩, ⟨.polynomial 79, [23, 89, 42], ⟨239, true, (470143/1000000)⟩⟩]
def state56 : List Endpoint := [⟨239, true, (470143/1000000)⟩, ⟨123, true, (35743/100000)⟩, ⟨49, true, (87367/200000)⟩, ⟨48, true, (476681/1000000)⟩, ⟨45, true, (46509/125000)⟩, ⟨37, true, (471161/1000000)⟩, ⟨13, true, (306247/1000000)⟩, ⟨35, true, (174749/250000)⟩] ++ kept56
theorem checked56 : replayWithCorners facts clauses kept56 steps56 = some state56 := by
  decide +kernel

def steps57 : List Step := [⟨.polynomial 80, [11, 40, 78], ⟨249, true, (715043/1000000)⟩⟩, ⟨.polynomial 61, [94, 50, 33], ⟨125, true, (415289/1000000)⟩⟩, ⟨.polynomial 62, [95, 92, 27], ⟨259, true, (184329/500000)⟩⟩, ⟨.polynomial 81, [13, 94, 93], ⟨679, false, (283801/1000000)⟩⟩, ⟨.polynomial 2, [86, 83, 21], ⟨145, true, (62351/200000)⟩⟩, ⟨.polynomial 63, [87, 13, 81], ⟨456, true, (16193/50000)⟩⟩, ⟨.polynomial 64, [82, 81, 21], ⟨568, true, (208601/500000)⟩⟩, ⟨.polynomial 4, [11, 103, 106, 105, 76], ⟨56, true, (7441/50000)⟩⟩]
def state57 : List Endpoint := [⟨56, true, (7441/50000)⟩, ⟨568, true, (208601/500000)⟩, ⟨456, true, (16193/50000)⟩, ⟨145, true, (62351/200000)⟩, ⟨679, false, (283801/1000000)⟩, ⟨259, true, (184329/500000)⟩, ⟨125, true, (415289/1000000)⟩, ⟨249, true, (715043/1000000)⟩] ++ state56
theorem checked57 : replayWithCorners facts clauses state56 steps57 = some state57 := by
  decide +kernel

def steps58 : List Step := [⟨.polynomial 82, [54, 98, 8, 99, 18], ⟨236, true, (163693/1000000)⟩⟩, ⟨.polynomial 6, [111, 56, 16, 104, 74], ⟨38, true, (10237/100000)⟩⟩, ⟨.polynomial 7, [11, 97, 105, 98, 76], ⟨138, true, (36743/250000)⟩⟩, ⟨.polynomial 87, [106, 63, 11, 98, 77], ⟨389, true, (137089/1000000)⟩⟩, ⟨.polynomial 83, [63, 90, 14, 91, 68], ⟨47, true, (14433/100000)⟩⟩, ⟨.polynomial 8, [107, 91, 12, 92, 69], ⟨247, true, (136567/500000)⟩⟩, ⟨.polynomial 12, [20, 52, 111, 102, 73], ⟨14, true, (120209/500000)⟩⟩, ⟨.polynomial 67, [103, 51, 99, 53, 37], ⟨139, true, (14093/50000)⟩⟩]
def state58 : List Endpoint := [⟨139, true, (14093/50000)⟩, ⟨14, true, (120209/500000)⟩, ⟨247, true, (136567/500000)⟩, ⟨47, true, (14433/100000)⟩, ⟨389, true, (137089/1000000)⟩, ⟨138, true, (36743/250000)⟩, ⟨38, true, (10237/100000)⟩, ⟨236, true, (163693/1000000)⟩] ++ state57
theorem checked58 : replayWithCorners facts clauses state57 steps58 = some state58 := by
  decide +kernel

def steps59 : List Step := [⟨.polynomial 94, [8, 43, 112, 55, 70], ⟨36, true, (46837/500000)⟩⟩, ⟨.polynomial 68, [110, 46, 107, 11, 43], ⟨569, true, (184001/1000000)⟩⟩, ⟨.polynomial 84, [109, 54, 108, 51, 14], ⟨126, true, (20439/200000)⟩⟩, ⟨.polynomial 88, [24, 95, 31, 104, 49], ⟨57, true, (135829/1000000)⟩⟩, ⟨.polynomial 14, [10, 101, 118, 107, 89], ⟨358, true, (11117/100000)⟩⟩, ⟨.polynomial 15, [65, 59, 118, 20, 89], ⟨129, true, (151471/1000000)⟩⟩, ⟨.polynomial 95, [60, 5, 6, 121, 74, 50, 56], ⟨69, true, (38511/250000)⟩⟩, ⟨.polynomial 96, [107, 39, 50, 42, 12, 35, 43], ⟨168, true, (120217/1000000)⟩⟩]
def state59 : List Endpoint := [⟨168, true, (120217/1000000)⟩, ⟨69, true, (38511/250000)⟩, ⟨129, true, (151471/1000000)⟩, ⟨358, true, (11117/100000)⟩, ⟨57, true, (135829/1000000)⟩, ⟨126, true, (20439/200000)⟩, ⟨569, true, (184001/1000000)⟩, ⟨36, true, (46837/500000)⟩] ++ state58
theorem checked59 : replayWithCorners facts clauses state58 steps59 = some state59 := by
  decide +kernel

def steps60 : List Step := [⟨.polynomial 19, [103, 21, 102, 22, 62, 116, 86], ⟨179, true, (10539/62500)⟩⟩, ⟨.polynomial 20, [104, 115, 103, 6, 63, 116, 80], ⟨246, true, (10219/50000)⟩⟩, ⟨.polynomial 85, [30, 53, 107, 9, 29, 65, 93], ⟨346, true, (60343/200000)⟩⟩, ⟨.polynomial 72, [104, 10, 124, 66, 64, 111, 50], ⟨15, true, (75063/500000)⟩⟩, ⟨.polynomial 24, [69, 107, 113, 122, 120, 116, 86], ⟨237, true, (356843/1000000)⟩⟩, ⟨.polynomial 89, [39, 87, 121, 67, 26, 108, 123], ⟨579, false, (3807/15625)⟩⟩, ⟨.polynomial 25, [69, 109, 106, 118, 115, 65, 88], ⟨367, true, (33393/125000)⟩⟩, ⟨.polynomial 26, [107, 69, 105, 66, 13, 110, 89], ⟨679, true, (82413/500000)⟩⟩]
def state60 : List Endpoint := [⟨679, true, (82413/500000)⟩, ⟨367, true, (33393/125000)⟩, ⟨579, false, (3807/15625)⟩, ⟨237, true, (356843/1000000)⟩, ⟨15, true, (75063/500000)⟩, ⟨346, true, (60343/200000)⟩, ⟨246, true, (10219/50000)⟩, ⟨179, true, (10539/62500)⟩] ++ state59
theorem checked60 : replayWithCorners facts clauses state59 steps60 = some state60 := by
  decide +kernel

def kept61 : List Endpoint := [⟨679, true, (82413/500000)⟩, ⟨367, true, (33393/125000)⟩, ⟨579, false, (3807/15625)⟩, ⟨237, true, (356843/1000000)⟩, ⟨15, true, (75063/500000)⟩, ⟨346, true, (60343/200000)⟩, ⟨246, true, (10219/50000)⟩, ⟨179, true, (10539/62500)⟩, ⟨168, true, (120217/1000000)⟩, ⟨69, true, (38511/250000)⟩, ⟨129, true, (151471/1000000)⟩, ⟨358, true, (11117/100000)⟩, ⟨57, true, (135829/1000000)⟩, ⟨126, true, (20439/200000)⟩, ⟨569, true, (184001/1000000)⟩, ⟨36, true, (46837/500000)⟩, ⟨139, true, (14093/50000)⟩, ⟨14, true, (120209/500000)⟩, ⟨247, true, (136567/500000)⟩, ⟨47, true, (14433/100000)⟩, ⟨389, true, (137089/1000000)⟩, ⟨138, true, (36743/250000)⟩, ⟨38, true, (10237/100000)⟩, ⟨236, true, (163693/1000000)⟩, ⟨56, true, (7441/50000)⟩, ⟨568, true, (208601/500000)⟩, ⟨145, true, (62351/200000)⟩, ⟨48, true, (476681/1000000)⟩, ⟨13, true, (306247/1000000)⟩, ⟨467, true, (6893/50000)⟩, ⟨378, true, (28407/250000)⟩, ⟨279, false, (469801/1000000)⟩, ⟨67, true, (111553/1000000)⟩, ⟨79, true, (199957/1000000)⟩, ⟨678, true, (115601/500000)⟩, ⟨78, false, (9623/15625)⟩, ⟨17, true, (162903/1000000)⟩, ⟨37, false, (626589/1000000)⟩, ⟨469, false, (281921/500000)⟩, ⟨146, false, (43363/100000)⟩, ⟨16, true, (119941/1000000)⟩, ⟨469, true, (82217/200000)⟩, ⟨169, true, (15833/100000)⟩, ⟨279, true, (349387/1000000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨459, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked61 : references state60 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 35, 38, 40, 41, 42, 44, 46, 47, 50, 51, 52, 53, 54, 60, 61, 68, 72, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept61 := by decide +kernel

def steps61 : List Step := [⟨.polynomial 90, [93, 41, 10, 91, 89, 6, 39], ⟨29, true, (164483/1000000)⟩⟩, ⟨.polynomial 29, [77, 67, 43, 78, 17, 69, 46], ⟨369, true, (43161/200000)⟩⟩, ⟨.polynomial 30, [80, 34, 6, 3, 30, 70, 64], ⟨167, true, (153623/1000000)⟩⟩, ⟨.polynomial 97, [18, 43, 79], ⟨13, true, (61323/200000)⟩⟩, ⟨.polynomial 74, [41, 36, 5], ⟨36, false, (61973/250000)⟩⟩, ⟨.polynomial 74, [20, 37, 6], ⟨37, true, (472371/1000000)⟩⟩, ⟨.polynomial 36, [25, 39, 76], ⟨49, true, (437287/1000000)⟩⟩, ⟨.polynomial 37, [47, 95, 15], ⟨18, true, (166579/500000)⟩⟩]
def state61 : List Endpoint := [⟨18, true, (166579/500000)⟩, ⟨49, true, (437287/1000000)⟩, ⟨37, true, (472371/1000000)⟩, ⟨36, false, (61973/250000)⟩, ⟨13, true, (61323/200000)⟩, ⟨167, true, (153623/1000000)⟩, ⟨369, true, (43161/200000)⟩, ⟨29, true, (164483/1000000)⟩] ++ kept61
theorem checked61 : replayWithCorners facts clauses kept61 steps61 = some state61 := by
  decide +kernel

def steps62 : List Step := [⟨.polynomial 38, [11, 92, 85], ⟨235, true, (542843/1000000)⟩⟩, ⟨.polynomial 75, [32, 91, 7], ⟨239, true, (236249/500000)⟩⟩, ⟨.polynomial 39, [28, 53, 80], ⟨249, true, (715521/1000000)⟩⟩, ⟨.polynomial 40, [96, 93, 25], ⟨259, true, (370001/1000000)⟩⟩, ⟨.polynomial 41, [25, 95, 9], ⟨127, true, (174409/500000)⟩⟩, ⟨.polynomial 42, [96, 95, 13], ⟨279, true, (175413/500000)⟩⟩, ⟨.polynomial 44, [91, 15, 82], ⟨356, true, (56643/125000)⟩⟩, ⟨.polynomial 91, [64, 85, 17], ⟨459, false, (22073/62500)⟩⟩]
def state62 : List Endpoint := [⟨459, false, (22073/62500)⟩, ⟨356, true, (56643/125000)⟩, ⟨279, true, (175413/500000)⟩, ⟨127, true, (174409/500000)⟩, ⟨259, true, (370001/1000000)⟩, ⟨249, true, (715521/1000000)⟩, ⟨239, true, (236249/500000)⟩, ⟨235, true, (542843/1000000)⟩] ++ state61
theorem checked62 : replayWithCorners facts clauses state61 steps62 = some state62 := by
  decide +kernel

def steps63 : List Step := [⟨.polynomial 46, [87, 64, 23], ⟨479, false, (34801/200000)⟩⟩, ⟨.polynomial 46, [88, 87, 24], ⟨149, true, (5541/15625)⟩⟩, ⟨.polynomial 48, [6, 82], ⟨59, true, (143147/1000000)⟩⟩, ⟨.polynomial 77, [1, 57], ⟨169, true, (159167/1000000)⟩⟩, ⟨.polynomial 78, [61, 68], ⟨146, true, (23603/100000)⟩⟩, ⟨.polynomial 92, [47], ⟨134, false, (137649/200000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [87, 28, 113, 114, 58, 9, 93], ⟨167, true, (38561/250000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [86, 28, 114, 38, 27, 101, 49], ⟨156, true, (110983/500000)⟩⟩]
def state63 : List Endpoint := [⟨156, true, (110983/500000)⟩, ⟨167, true, (38561/250000)⟩, ⟨134, false, (137649/200000)⟩, ⟨146, true, (23603/100000)⟩, ⟨169, true, (159167/1000000)⟩, ⟨59, true, (143147/1000000)⟩, ⟨149, true, (5541/15625)⟩, ⟨479, false, (34801/200000)⟩] ++ state62
theorem checked63 : replayWithCorners facts clauses state62 steps63 = some state63 := by
  decide +kernel

def steps64 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [86, 9, 48, 39, 51, 103, 97], ⟨468, true, (295071/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [62, 26, 57, 40, 47, 60], ⟨68, false, (225427/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [87, 1, 114, 117, 88, 107, 37], ⟨356, false, (585179/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [62, 61, 115, 59, 64, 57], ⟨367, false, (49737/125000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [84, 104, 41, 51, 17, 72, 10], ⟨469, true, (103099/250000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [84, 27, 111, 52, 122, 25, 118], ⟨16, true, (119993/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [82, 1, 112, 36, 82], ⟨246, false, (370153/1000000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 5,9, false⟩, [83, 2, 113, 37, 19, 103], ⟨569, true, (92077/500000)⟩⟩]
def state64 : List Endpoint := [⟨569, true, (92077/500000)⟩, ⟨246, false, (370153/1000000)⟩, ⟨16, true, (119993/1000000)⟩, ⟨469, true, (103099/250000)⟩, ⟨367, false, (49737/125000)⟩, ⟨356, false, (585179/1000000)⟩, ⟨68, false, (225427/1000000)⟩, ⟨468, true, (295071/1000000)⟩] ++ state63
theorem checked64 : replayWithCorners facts clauses state63 steps64 = some state64 := by
  decide +kernel

def steps65 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [63, 32, 114, 115, 35, 22], ⟨236, true, (164173/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [64, 33, 115, 116, 120, 63, 53], ⟨368, true, (105811/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [65, 34, 116, 117, 89, 109], ⟨369, false, (426171/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,5, true⟩, [66, 35, 117, 118, 89, 84, 19], ⟨456, false, (488929/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [67, 36, 118, 119, 89, 107, 18], ⟨146, false, (433049/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [68, 37, 119, 120, 89, 20], ⟨469, false, (281677/500000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [11, 106, 39, 115, 100, 33], ⟨37, false, (7829/12500)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [12, 107, 40, 116, 61, 98, 13], ⟨78, false, (615511/1000000)⟩⟩]
def state65 : List Endpoint := [⟨78, false, (615511/1000000)⟩, ⟨37, false, (7829/12500)⟩, ⟨469, false, (281677/500000)⟩, ⟨146, false, (433049/1000000)⟩, ⟨456, false, (488929/1000000)⟩, ⟨369, false, (426171/1000000)⟩, ⟨368, true, (105811/1000000)⟩, ⟨236, true, (164173/1000000)⟩] ++ state64
theorem checked65 : replayWithCorners facts clauses state64 steps65 = some state65 := by
  decide +kernel

def kept66 : List Endpoint := [⟨78, false, (615511/1000000)⟩, ⟨37, false, (7829/12500)⟩, ⟨469, false, (281677/500000)⟩, ⟨146, false, (433049/1000000)⟩, ⟨456, false, (488929/1000000)⟩, ⟨369, false, (426171/1000000)⟩, ⟨368, true, (105811/1000000)⟩, ⟨236, true, (164173/1000000)⟩, ⟨569, true, (92077/500000)⟩, ⟨246, false, (370153/1000000)⟩, ⟨16, true, (119993/1000000)⟩, ⟨469, true, (103099/250000)⟩, ⟨367, false, (49737/125000)⟩, ⟨356, false, (585179/1000000)⟩, ⟨468, true, (295071/1000000)⟩, ⟨156, true, (110983/500000)⟩, ⟨167, true, (38561/250000)⟩, ⟨134, false, (137649/200000)⟩, ⟨146, true, (23603/100000)⟩, ⟨169, true, (159167/1000000)⟩, ⟨59, true, (143147/1000000)⟩, ⟨149, true, (5541/15625)⟩, ⟨356, true, (56643/125000)⟩, ⟨279, true, (175413/500000)⟩, ⟨249, true, (715521/1000000)⟩, ⟨235, true, (542843/1000000)⟩, ⟨18, true, (166579/500000)⟩, ⟨49, true, (437287/1000000)⟩, ⟨37, true, (472371/1000000)⟩, ⟨369, true, (43161/200000)⟩, ⟨29, true, (164483/1000000)⟩, ⟨367, true, (33393/125000)⟩, ⟨237, true, (356843/1000000)⟩, ⟨15, true, (75063/500000)⟩, ⟨179, true, (10539/62500)⟩, ⟨168, true, (120217/1000000)⟩, ⟨69, true, (38511/250000)⟩, ⟨129, true, (151471/1000000)⟩, ⟨358, true, (11117/100000)⟩, ⟨57, true, (135829/1000000)⟩, ⟨126, true, (20439/200000)⟩, ⟨36, true, (46837/500000)⟩, ⟨14, true, (120209/500000)⟩, ⟨389, true, (137089/1000000)⟩, ⟨138, true, (36743/250000)⟩, ⟨568, true, (208601/500000)⟩, ⟨48, true, (476681/1000000)⟩, ⟨467, true, (6893/50000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked66 : references state65 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 25, 26, 29, 31, 32, 33, 34, 38, 39, 41, 43, 44, 47, 48, 49, 50, 51, 52, 53, 55, 57, 60, 61, 65, 67, 69, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134] = some kept66 := by decide +kernel

def steps66 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [13, 72, 31, 80, 81, 15], ⟨157, true, (7867/62500)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [55, 0, 76, 78, 47, 94, 27], ⟨78, true, (225831/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [56, 1, 77, 79, 16, 47, 37], ⟨678, true, (234141/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [7, 75, 50, 80, 30, 23, 39], ⟨79, true, (12573/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [56, 38, 78, 79, 46, 31], ⟨47, true, (144679/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [57, 39, 79, 80, 99, 15, 41], ⟨67, true, (55897/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [58, 40, 80, 81, 95, 30], ⟨247, true, (68309/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [59, 41, 81, 82, 63, 44], ⟨279, false, (469381/1000000)⟩⟩]
def state66 : List Endpoint := [⟨279, false, (469381/1000000)⟩, ⟨247, true, (68309/250000)⟩, ⟨67, true, (55897/500000)⟩, ⟨47, true, (144679/1000000)⟩, ⟨79, true, (12573/62500)⟩, ⟨678, true, (234141/1000000)⟩, ⟨78, true, (225831/500000)⟩, ⟨157, true, (7867/62500)⟩] ++ kept66
theorem checked66 : replayWithCorners facts clauses kept66 steps66 = some state66 := by
  decide +kernel

def steps67 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [60, 42, 82, 83, 90, 52, 51], ⟨378, true, (56967/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [61, 43, 83, 84, 27, 20], ⟨467, true, (34607/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [60, 7, 81, 82, 43, 20, 36], ⟨17, true, (20447/125000)⟩⟩, ⟨.polynomial 93, [39, 50, 91], ⟨35, true, (1753/2500)⟩⟩, ⟨.polynomial 56, [53, 22, 91], ⟨13, true, (306667/1000000)⟩⟩, ⟨.polynomial 86, [54, 7, 44], ⟨37, true, (118153/250000)⟩⟩, ⟨.polynomial 57, [9, 53, 91], ⟨45, true, (93377/250000)⟩⟩, ⟨.polynomial 58, [109, 106, 29], ⟨48, true, (481071/1000000)⟩⟩]
def state67 : List Endpoint := [⟨48, true, (481071/1000000)⟩, ⟨45, true, (93377/250000)⟩, ⟨37, true, (118153/250000)⟩, ⟨13, true, (306667/1000000)⟩, ⟨35, true, (1753/2500)⟩, ⟨17, true, (20447/125000)⟩, ⟨467, true, (34607/250000)⟩, ⟨378, true, (56967/500000)⟩] ++ state66
theorem checked67 : replayWithCorners facts clauses state66 steps67 = some state67 := by
  decide +kernel

def steps68 : List Step := [⟨.polynomial 59, [11, 12, 90], ⟨49, true, (438847/1000000)⟩⟩, ⟨.polynomial 60, [24, 57, 96], ⟨123, true, (44921/125000)⟩⟩, ⟨.polynomial 79, [25, 103, 47], ⟨239, true, (236489/500000)⟩⟩, ⟨.polynomial 80, [12, 42, 93], ⟨249, true, (358531/500000)⟩⟩, ⟨.polynomial 61, [108, 60, 35], ⟨125, true, (417161/1000000)⟩⟩, ⟨.polynomial 62, [109, 106, 29], ⟨259, true, (185077/500000)⟩⟩, ⟨.polynomial 81, [14, 108, 107], ⟨679, false, (283381/1000000)⟩⟩, ⟨.polynomial 2, [100, 98, 22], ⟨145, true, (4873/15625)⟩⟩]
def state68 : List Endpoint := [⟨145, true, (4873/15625)⟩, ⟨679, false, (283381/1000000)⟩, ⟨259, true, (185077/500000)⟩, ⟨125, true, (417161/1000000)⟩, ⟨249, true, (358531/500000)⟩, ⟨239, true, (236489/500000)⟩, ⟨123, true, (44921/125000)⟩, ⟨49, true, (438847/1000000)⟩] ++ state67
theorem checked68 : replayWithCorners facts clauses state67 steps68 = some state68 := by
  decide +kernel

def steps69 : List Step := [⟨.polynomial 63, [101, 14, 96], ⟨456, true, (81107/250000)⟩⟩, ⟨.polynomial 64, [97, 96, 22], ⟨568, true, (420141/1000000)⟩⟩, ⟨.polynomial 82, [58, 111, 7, 112, 18], ⟨236, true, (32883/200000)⟩⟩, ⟨.polynomial 6, [124, 65, 15, 117, 88], ⟨38, true, (1604/15625)⟩⟩, ⟨.polynomial 7, [10, 110, 118, 111, 90], ⟨138, true, (147281/1000000)⟩⟩, ⟨.polynomial 87, [119, 77, 10, 111, 91], ⟨389, true, (137541/1000000)⟩⟩, ⟨.polynomial 83, [72, 104, 13, 105, 82], ⟨47, true, (36253/250000)⟩⟩, ⟨.polynomial 8, [120, 105, 11, 106, 83], ⟨247, true, (54713/200000)⟩⟩]
def state69 : List Endpoint := [⟨247, true, (54713/200000)⟩, ⟨47, true, (36253/250000)⟩, ⟨389, true, (137541/1000000)⟩, ⟨138, true, (147281/1000000)⟩, ⟨38, true, (1604/15625)⟩, ⟨236, true, (32883/200000)⟩, ⟨568, true, (420141/1000000)⟩, ⟨456, true, (81107/250000)⟩] ++ state68
theorem checked69 : replayWithCorners facts clauses state68 steps69 = some state69 := by
  decide +kernel

def kept70 : List Endpoint := [⟨247, true, (54713/200000)⟩, ⟨47, true, (36253/250000)⟩, ⟨389, true, (137541/1000000)⟩, ⟨138, true, (147281/1000000)⟩, ⟨38, true, (1604/15625)⟩, ⟨236, true, (32883/200000)⟩, ⟨568, true, (420141/1000000)⟩, ⟨456, true, (81107/250000)⟩, ⟨145, true, (4873/15625)⟩, ⟨679, false, (283381/1000000)⟩, ⟨259, true, (185077/500000)⟩, ⟨125, true, (417161/1000000)⟩, ⟨249, true, (358531/500000)⟩, ⟨48, true, (481071/1000000)⟩, ⟨45, true, (93377/250000)⟩, ⟨37, true, (118153/250000)⟩, ⟨13, true, (306667/1000000)⟩, ⟨17, true, (20447/125000)⟩, ⟨467, true, (34607/250000)⟩, ⟨378, true, (56967/500000)⟩, ⟨279, false, (469381/1000000)⟩, ⟨67, true, (55897/500000)⟩, ⟨79, true, (12573/62500)⟩, ⟨678, true, (234141/1000000)⟩, ⟨78, true, (225831/500000)⟩, ⟨78, false, (615511/1000000)⟩, ⟨37, false, (7829/12500)⟩, ⟨469, false, (281677/500000)⟩, ⟨146, false, (433049/1000000)⟩, ⟨369, false, (426171/1000000)⟩, ⟨368, true, (105811/1000000)⟩, ⟨246, false, (370153/1000000)⟩, ⟨16, true, (119993/1000000)⟩, ⟨469, true, (103099/250000)⟩, ⟨367, false, (49737/125000)⟩, ⟨167, true, (38561/250000)⟩, ⟨134, false, (137649/200000)⟩, ⟨146, true, (23603/100000)⟩, ⟨169, true, (159167/1000000)⟩, ⟨59, true, (143147/1000000)⟩, ⟨149, true, (5541/15625)⟩, ⟨356, true, (56643/125000)⟩, ⟨279, true, (175413/500000)⟩, ⟨235, true, (542843/1000000)⟩, ⟨29, true, (164483/1000000)⟩, ⟨36, true, (46837/500000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked70 : references state69 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 19, 21, 22, 23, 24, 26, 28, 29, 30, 32, 33, 34, 35, 37, 38, 41, 42, 43, 44, 48, 49, 50, 51, 52, 53, 54, 55, 57, 62, 73, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129] = some kept70 := by decide +kernel

def steps70 : List Step := [⟨.polynomial 12, [16, 40, 90, 81, 53], ⟨14, true, (120601/500000)⟩⟩, ⟨.polynomial 67, [82, 39, 78, 41, 29], ⟨139, true, (35449/125000)⟩⟩, ⟨.polynomial 98, [47, 72, 23, 43, 36], ⟨56, true, (149211/1000000)⟩⟩, ⟨.polynomial 94, [0, 33, 92, 44, 51], ⟨36, true, (93929/1000000)⟩⟩, ⟨.polynomial 68, [90, 37, 87, 11, 35], ⟨569, true, (1481/8000)⟩⟩, ⟨.polynomial 84, [89, 43, 88, 40, 14], ⟨126, true, (20571/200000)⟩⟩, ⟨.polynomial 88, [21, 76, 27, 84, 40], ⟨57, true, (8537/62500)⟩⟩, ⟨.polynomial 14, [11, 81, 98, 87, 70], ⟨358, true, (11121/100000)⟩⟩]
def state70 : List Endpoint := [⟨358, true, (11121/100000)⟩, ⟨57, true, (8537/62500)⟩, ⟨126, true, (20571/200000)⟩, ⟨569, true, (1481/8000)⟩, ⟨36, true, (93929/1000000)⟩, ⟨56, true, (149211/1000000)⟩, ⟨139, true, (35449/125000)⟩, ⟨14, true, (120601/500000)⟩] ++ kept70
theorem checked70 : replayWithCorners facts clauses kept70 steps70 = some state70 := by
  decide +kernel

def steps71 : List Step := [⟨.polynomial 15, [52, 48, 98, 20, 70], ⟨129, true, (7631/50000)⟩⟩, ⟨.polynomial 95, [49, 5, 7, 101, 55, 41, 45], ⟨69, true, (4833/31250)⟩⟩, ⟨.polynomial 96, [87, 34, 40, 27, 13, 31, 36], ⟨168, true, (120989/1000000)⟩⟩, ⟨.polynomial 19, [84, 21, 83, 22, 51, 96, 67], ⟨179, true, (33861/200000)⟩⟩, ⟨.polynomial 20, [85, 95, 84, 6, 52, 96, 61], ⟨246, true, (102541/500000)⟩⟩, ⟨.polynomial 85, [27, 43, 87, 9, 26, 54, 74], ⟨346, true, (304759/1000000)⟩⟩, ⟨.polynomial 72, [85, 10, 104, 55, 53, 91, 43], ⟨15, true, (150621/1000000)⟩⟩, ⟨.polynomial 24, [58, 88, 93, 102, 100, 96, 67], ⟨237, true, (356857/1000000)⟩⟩]
def state71 : List Endpoint := [⟨237, true, (356857/1000000)⟩, ⟨15, true, (150621/1000000)⟩, ⟨346, true, (304759/1000000)⟩, ⟨246, true, (102541/500000)⟩, ⟨179, true, (33861/200000)⟩, ⟨168, true, (120989/1000000)⟩, ⟨69, true, (4833/31250)⟩, ⟨129, true, (7631/50000)⟩] ++ state70
theorem checked71 : replayWithCorners facts clauses state70 steps71 = some state71 := by
  decide +kernel

def steps72 : List Step := [⟨.polynomial 89, [36, 68, 101, 56, 26, 89, 103], ⟨579, false, (60719/250000)⟩⟩, ⟨.polynomial 25, [58, 90, 87, 98, 95, 54, 69], ⟨367, true, (66903/250000)⟩⟩, ⟨.polynomial 26, [88, 58, 86, 55, 13, 91, 70], ⟨679, true, (10351/62500)⟩⟩, ⟨.polynomial 90, [113, 52, 10, 111, 109, 6, 47], ⟨29, true, (165383/1000000)⟩⟩, ⟨.polynomial 29, [97, 88, 58, 98, 18, 90, 67], ⟨369, true, (43369/200000)⟩⟩, ⟨.polynomial 97, [17, 53, 98], ⟨13, true, (153461/500000)⟩⟩, ⟨.polynomial 74, [48, 43, 4], ⟨36, false, (123457/500000)⟩⟩, ⟨.polynomial 74, [19, 44, 5], ⟨37, true, (94667/200000)⟩⟩]
def state72 : List Endpoint := [⟨37, true, (94667/200000)⟩, ⟨36, false, (123457/500000)⟩, ⟨13, true, (153461/500000)⟩, ⟨369, true, (43369/200000)⟩, ⟨29, true, (165383/1000000)⟩, ⟨679, true, (10351/62500)⟩, ⟨367, true, (66903/250000)⟩, ⟨579, false, (60719/250000)⟩] ++ state71
theorem checked72 : replayWithCorners facts clauses state71 steps72 = some state72 := by
  decide +kernel

def steps73 : List Step := [⟨.polynomial 36, [25, 46, 96], ⟨49, true, (21959/50000)⟩⟩, ⟨.polynomial 37, [57, 114, 14], ⟨18, true, (166991/500000)⟩⟩, ⟨.polynomial 38, [10, 111, 104], ⟨235, true, (542857/1000000)⟩⟩, ⟨.polynomial 75, [32, 110, 6], ⟨239, true, (23713/50000)⟩⟩, ⟨.polynomial 39, [28, 70, 100], ⟨249, true, (717391/1000000)⟩⟩, ⟨.polynomial 40, [115, 112, 24], ⟨259, true, (2969/8000)⟩⟩, ⟨.polynomial 41, [24, 114, 65], ⟨127, true, (350099/1000000)⟩⟩, ⟨.polynomial 42, [115, 114, 12], ⟨279, true, (5494/15625)⟩⟩]
def state73 : List Endpoint := [⟨279, true, (5494/15625)⟩, ⟨127, true, (350099/1000000)⟩, ⟨259, true, (2969/8000)⟩, ⟨249, true, (717391/1000000)⟩, ⟨239, true, (23713/50000)⟩, ⟨235, true, (542857/1000000)⟩, ⟨18, true, (166991/500000)⟩, ⟨49, true, (21959/50000)⟩] ++ state72
theorem checked73 : replayWithCorners facts clauses state72 steps73 = some state73 := by
  decide +kernel

def steps74 : List Step := [⟨.polynomial 44, [110, 14, 102], ⟨356, true, (113403/250000)⟩⟩, ⟨.polynomial 91, [84, 105, 16], ⟨459, false, (88099/250000)⟩⟩, ⟨.polynomial 46, [107, 84, 22], ⟨479, false, (43331/250000)⟩⟩, ⟨.polynomial 46, [108, 107, 23], ⟨149, true, (71061/200000)⟩⟩, ⟨.polynomial 48, [6, 102], ⟨59, true, (71791/500000)⟩⟩, ⟨.polynomial 77, [1, 64], ⟨169, true, (79821/500000)⟩⟩, ⟨.polynomial 78, [71, 88], ⟨146, true, (236783/1000000)⟩⟩, ⟨.polynomial 92, [47], ⟨134, false, (10752/15625)⟩⟩]
def state74 : List Endpoint := [⟨134, false, (10752/15625)⟩, ⟨146, true, (236783/1000000)⟩, ⟨169, true, (79821/500000)⟩, ⟨59, true, (71791/500000)⟩, ⟨149, true, (71061/200000)⟩, ⟨479, false, (43331/250000)⟩, ⟨459, false, (88099/250000)⟩, ⟨356, true, (113403/250000)⟩] ++ state73
theorem checked74 : replayWithCorners facts clauses state73 steps74 = some state74 := by
  decide +kernel

def kept75 : List Endpoint := [⟨134, false, (10752/15625)⟩, ⟨146, true, (236783/1000000)⟩, ⟨169, true, (79821/500000)⟩, ⟨59, true, (71791/500000)⟩, ⟨149, true, (71061/200000)⟩, ⟨479, false, (43331/250000)⟩, ⟨459, false, (88099/250000)⟩, ⟨356, true, (113403/250000)⟩, ⟨279, true, (5494/15625)⟩, ⟨127, true, (350099/1000000)⟩, ⟨259, true, (2969/8000)⟩, ⟨249, true, (717391/1000000)⟩, ⟨239, true, (23713/50000)⟩, ⟨235, true, (542857/1000000)⟩, ⟨18, true, (166991/500000)⟩, ⟨49, true, (21959/50000)⟩, ⟨37, true, (94667/200000)⟩, ⟨36, false, (123457/500000)⟩, ⟨13, true, (153461/500000)⟩, ⟨369, true, (43369/200000)⟩, ⟨29, true, (165383/1000000)⟩, ⟨679, true, (10351/62500)⟩, ⟨367, true, (66903/250000)⟩, ⟨237, true, (356857/1000000)⟩, ⟨15, true, (150621/1000000)⟩, ⟨346, true, (304759/1000000)⟩, ⟨246, true, (102541/500000)⟩, ⟨179, true, (33861/200000)⟩, ⟨168, true, (120989/1000000)⟩, ⟨69, true, (4833/31250)⟩, ⟨129, true, (7631/50000)⟩, ⟨358, true, (11121/100000)⟩, ⟨57, true, (8537/62500)⟩, ⟨126, true, (20571/200000)⟩, ⟨36, true, (93929/1000000)⟩, ⟨56, true, (149211/1000000)⟩, ⟨14, true, (120601/500000)⟩, ⟨389, true, (137541/1000000)⟩, ⟨138, true, (147281/1000000)⟩, ⟨38, true, (1604/15625)⟩, ⟨236, true, (32883/200000)⟩, ⟨568, true, (420141/1000000)⟩, ⟨145, true, (4873/15625)⟩, ⟨48, true, (481071/1000000)⟩, ⟨17, true, (20447/125000)⟩, ⟨467, true, (34607/250000)⟩, ⟨378, true, (56967/500000)⟩, ⟨279, false, (469381/1000000)⟩, ⟨67, true, (55897/500000)⟩, ⟨678, true, (234141/1000000)⟩, ⟨78, false, (615511/1000000)⟩, ⟨37, false, (7829/12500)⟩, ⟨349, true, (389673/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨457, false, (202519829707/1000000000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked75 : references state74 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 39, 42, 43, 44, 45, 46, 48, 53, 57, 58, 59, 60, 61, 63, 65, 66, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135] = some kept75 := by decide +kernel

def steps75 : List Step := [⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [73, 26, 98, 99, 44, 9, 79], ⟨167, true, (9671/62500)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [72, 26, 99, 35, 25, 86, 43], ⟨156, true, (222407/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [72, 9, 37, 36, 45, 88, 82], ⟨468, true, (148797/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [54, 25, 51, 37, 42, 53], ⟨68, false, (22433/100000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [73, 1, 99, 102, 74, 92, 35], ⟨356, false, (585173/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [55, 54, 100, 53, 56, 51], ⟨367, false, (397237/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [70, 89, 39, 46, 17, 58, 10], ⟨469, true, (51647/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [70, 26, 96, 47, 107, 25, 103], ⟨16, true, (3751/31250)⟩⟩]
def state75 : List Endpoint := [⟨16, true, (3751/31250)⟩, ⟨469, true, (51647/125000)⟩, ⟨367, false, (397237/1000000)⟩, ⟨356, false, (585173/1000000)⟩, ⟨68, false, (22433/100000)⟩, ⟨468, true, (148797/500000)⟩, ⟨156, true, (222407/1000000)⟩, ⟨167, true, (9671/62500)⟩] ++ kept75
theorem checked75 : replayWithCorners facts clauses kept75 steps75 = some state75 := by
  decide +kernel

def steps76 : List Step := [⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [68, 1, 97, 34, 68], ⟨246, false, (369373/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [56, 30, 98, 99, 32, 21], ⟨236, true, (164671/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [57, 31, 99, 100, 104, 56, 47], ⟨368, true, (26493/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [58, 32, 100, 101, 74, 93], ⟨369, false, (212947/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,5, true⟩, [59, 33, 101, 102, 74, 69, 18], ⟨456, false, (122163/250000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [60, 34, 102, 103, 74, 92, 17], ⟨146, false, (432529/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [61, 35, 103, 104, 74, 19], ⟨469, false, (28147/50000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [10, 91, 37, 99, 85, 32], ⟨37, false, (313081/500000)⟩⟩]
def state76 : List Endpoint := [⟨37, false, (313081/500000)⟩, ⟨469, false, (28147/50000)⟩, ⟨146, false, (432529/1000000)⟩, ⟨456, false, (122163/250000)⟩, ⟨369, false, (212947/500000)⟩, ⟨368, true, (26493/250000)⟩, ⟨236, true, (164671/1000000)⟩, ⟨246, false, (369373/1000000)⟩] ++ state75
theorem checked76 : replayWithCorners facts clauses state75 steps76 = some state76 := by
  decide +kernel

def steps77 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [11, 92, 38, 100, 55, 83, 12], ⟨78, false, (615289/1000000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [12, 93, 39, 101, 102, 15], ⟨157, true, (15743/125000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 0,8, false⟩, [76, 0, 97, 99, 61, 115, 32], ⟨78, true, (113341/250000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [77, 1, 98, 100, 16, 60, 47], ⟨678, true, (235911/1000000)⟩⟩, ⟨.barycentric ⟨(4,5,6), 7, 0,9, true⟩, [7, 96, 65, 101, 35, 23, 49], ⟨79, true, (201947/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [77, 48, 99, 100, 57, 36], ⟨47, true, (581/4000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [78, 49, 100, 101, 120, 14, 51], ⟨67, true, (111933/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [79, 50, 101, 102, 116, 34], ⟨247, true, (68409/250000)⟩⟩]
def state77 : List Endpoint := [⟨247, true, (68409/250000)⟩, ⟨67, true, (111933/1000000)⟩, ⟨47, true, (581/4000)⟩, ⟨79, true, (201947/1000000)⟩, ⟨678, true, (235911/1000000)⟩, ⟨78, true, (113341/250000)⟩, ⟨157, true, (15743/125000)⟩, ⟨78, false, (615289/1000000)⟩] ++ state76
theorem checked77 : replayWithCorners facts clauses state76 steps77 = some state77 := by
  decide +kernel

def steps78 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [80, 51, 102, 103, 84, 54], ⟨279, false, (93827/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [81, 52, 103, 104, 111, 63, 62], ⟨378, true, (7131/62500)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [82, 53, 104, 105, 27, 19], ⟨467, true, (34689/250000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [81, 7, 102, 103, 51, 19, 41], ⟨17, true, (81997/500000)⟩⟩, ⟨.polynomial 93, [44, 60, 112], ⟨35, true, (702927/1000000)⟩⟩, ⟨.polynomial 56, [63, 21, 112], ⟨13, true, (306961/1000000)⟩⟩, ⟨.polynomial 86, [64, 7, 52], ⟨37, true, (236737/500000)⟩⟩, ⟨.polynomial 57, [9, 63, 112], ⟨45, true, (187421/500000)⟩⟩]
def state78 : List Endpoint := [⟨45, true, (187421/500000)⟩, ⟨37, true, (236737/500000)⟩, ⟨13, true, (306961/1000000)⟩, ⟨35, true, (702927/1000000)⟩, ⟨17, true, (81997/500000)⟩, ⟨467, true, (34689/250000)⟩, ⟨378, true, (7131/62500)⟩, ⟨279, false, (93827/200000)⟩] ++ state77
theorem checked78 : replayWithCorners facts clauses state77 steps78 = some state78 := by
  decide +kernel

def kept79 : List Endpoint := [⟨45, true, (187421/500000)⟩, ⟨37, true, (236737/500000)⟩, ⟨13, true, (306961/1000000)⟩, ⟨35, true, (702927/1000000)⟩, ⟨17, true, (81997/500000)⟩, ⟨467, true, (34689/250000)⟩, ⟨378, true, (7131/62500)⟩, ⟨279, false, (93827/200000)⟩, ⟨247, true, (68409/250000)⟩, ⟨67, true, (111933/1000000)⟩, ⟨47, true, (581/4000)⟩, ⟨79, true, (201947/1000000)⟩, ⟨678, true, (235911/1000000)⟩, ⟨78, true, (113341/250000)⟩, ⟨157, true, (15743/125000)⟩, ⟨78, false, (615289/1000000)⟩, ⟨37, false, (313081/500000)⟩, ⟨469, false, (28147/50000)⟩, ⟨146, false, (432529/1000000)⟩, ⟨369, false, (212947/500000)⟩, ⟨368, true, (26493/250000)⟩, ⟨236, true, (164671/1000000)⟩, ⟨246, false, (369373/1000000)⟩, ⟨16, true, (3751/31250)⟩, ⟨469, true, (51647/125000)⟩, ⟨367, false, (397237/1000000)⟩, ⟨468, true, (148797/500000)⟩, ⟨156, true, (222407/1000000)⟩, ⟨167, true, (9671/62500)⟩, ⟨134, false, (10752/15625)⟩, ⟨146, true, (236783/1000000)⟩, ⟨169, true, (79821/500000)⟩, ⟨59, true, (71791/500000)⟩, ⟨149, true, (71061/200000)⟩, ⟨356, true, (113403/250000)⟩, ⟨279, true, (5494/15625)⟩, ⟨259, true, (2969/8000)⟩, ⟨235, true, (542857/1000000)⟩, ⟨369, true, (43369/200000)⟩, ⟨29, true, (165383/1000000)⟩, ⟨237, true, (356857/1000000)⟩, ⟨358, true, (11121/100000)⟩, ⟨126, true, (20571/200000)⟩, ⟨36, true, (93929/1000000)⟩, ⟨14, true, (120601/500000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨139, false, (668476660917/1000000000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked79 : references state78 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 29, 30, 31, 32, 33, 34, 35, 36, 39, 40, 42, 45, 51, 52, 55, 63, 65, 66, 68, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133] = some kept79 := by decide +kernel

def steps79 : List Step := [⟨.polynomial 58, [90, 87, 26], ⟨48, true, (241797/500000)⟩⟩, ⟨.polynomial 59, [11, 12, 71], ⟨49, true, (440197/1000000)⟩⟩, ⟨.polynomial 60, [23, 44, 77], ⟨123, true, (180263/500000)⟩⟩, ⟨.polynomial 79, [24, 84, 41], ⟨239, true, (118629/250000)⟩⟩, ⟨.polynomial 80, [12, 39, 74], ⟨249, true, (179563/250000)⟩⟩, ⟨.polynomial 61, [89, 47, 32], ⟨125, true, (209131/500000)⟩⟩, ⟨.polynomial 81, [13, 88, 87], ⟨679, false, (56627/200000)⟩⟩, ⟨.polynomial 2, [80, 78, 21], ⟨145, true, (38993/125000)⟩⟩]
def state79 : List Endpoint := [⟨145, true, (38993/125000)⟩, ⟨679, false, (56627/200000)⟩, ⟨125, true, (209131/500000)⟩, ⟨249, true, (179563/250000)⟩, ⟨239, true, (118629/250000)⟩, ⟨123, true, (180263/500000)⟩, ⟨49, true, (440197/1000000)⟩, ⟨48, true, (241797/500000)⟩] ++ kept79
theorem checked79 : replayWithCorners facts clauses kept79 steps79 = some state79 := by
  decide +kernel

def steps80 : List Step := [⟨.polynomial 63, [81, 13, 76], ⟨456, true, (81189/250000)⟩⟩, ⟨.polynomial 64, [77, 76, 21], ⟨568, true, (421911/1000000)⟩⟩, ⟨.polynomial 82, [50, 91, 6, 92, 17], ⟨236, true, (164809/1000000)⟩⟩, ⟨.polynomial 6, [104, 52, 14, 97, 68], ⟨38, true, (102879/1000000)⟩⟩, ⟨.polynomial 7, [9, 90, 98, 91, 70], ⟨138, true, (73733/500000)⟩⟩, ⟨.polynomial 87, [99, 58, 9, 91, 71], ⟨389, true, (137787/1000000)⟩⟩, ⟨.polynomial 83, [58, 84, 12, 85, 63], ⟨47, true, (36367/250000)⟩⟩, ⟨.polynomial 8, [100, 85, 10, 86, 64], ⟨247, true, (13691/50000)⟩⟩]
def state80 : List Endpoint := [⟨247, true, (13691/50000)⟩, ⟨47, true, (36367/250000)⟩, ⟨389, true, (137787/1000000)⟩, ⟨138, true, (73733/500000)⟩, ⟨38, true, (102879/1000000)⟩, ⟨236, true, (164809/1000000)⟩, ⟨568, true, (421911/1000000)⟩, ⟨456, true, (81189/250000)⟩] ++ state79
theorem checked80 : replayWithCorners facts clauses state79 steps80 = some state80 := by
  decide +kernel

def steps81 : List Step := [⟨.polynomial 12, [18, 49, 104, 95, 67], ⟨14, true, (24167/100000)⟩⟩, ⟨.polynomial 67, [96, 48, 92, 50, 35], ⟨139, true, (284699/1000000)⟩⟩, ⟨.polynomial 98, [61, 86, 27, 52, 43], ⟨56, true, (9363/62500)⟩⟩, ⟨.polynomial 94, [0, 39, 106, 53, 66], ⟨36, true, (94141/1000000)⟩⟩, ⟨.polynomial 68, [104, 44, 101, 11, 42], ⟨569, true, (37159/200000)⟩⟩, ⟨.polynomial 84, [103, 52, 102, 49, 14], ⟨126, true, (51631/500000)⟩⟩, ⟨.polynomial 88, [23, 90, 31, 98, 47], ⟨57, true, (137053/1000000)⟩⟩, ⟨.polynomial 14, [11, 95, 112, 101, 84], ⟨358, true, (111241/1000000)⟩⟩]
def state81 : List Endpoint := [⟨358, true, (111241/1000000)⟩, ⟨57, true, (137053/1000000)⟩, ⟨126, true, (51631/500000)⟩, ⟨569, true, (37159/200000)⟩, ⟨36, true, (94141/1000000)⟩, ⟨56, true, (9363/62500)⟩, ⟨139, true, (284699/1000000)⟩, ⟨14, true, (24167/100000)⟩] ++ state80
theorem checked81 : replayWithCorners facts clauses state80 steps81 = some state81 := by
  decide +kernel

def steps82 : List Step := [⟨.polynomial 15, [63, 57, 112, 19, 84], ⟨129, true, (153283/1000000)⟩⟩, ⟨.polynomial 95, [58, 5, 7, 115, 70, 48, 54], ⟨69, true, (9691/62500)⟩⟩, ⟨.polynomial 96, [101, 39, 46, 30, 13, 35, 42], ⟨168, true, (2429/20000)⟩⟩, ⟨.polynomial 19, [98, 63, 97, 21, 60, 110, 81], ⟨179, true, (169713/1000000)⟩⟩, ⟨.polynomial 20, [99, 109, 98, 6, 61, 110, 76], ⟨246, true, (205487/1000000)⟩⟩, ⟨.polynomial 85, [29, 49, 101, 9, 28, 63, 88], ⟨346, true, (15329/50000)⟩⟩, ⟨.polynomial 72, [99, 10, 118, 64, 62, 105, 49], ⟨15, true, (75481/500000)⟩⟩, ⟨.polynomial 24, [68, 102, 107, 116, 114, 110, 81], ⟨237, true, (17843/50000)⟩⟩]
def state82 : List Endpoint := [⟨237, true, (17843/50000)⟩, ⟨15, true, (75481/500000)⟩, ⟨346, true, (15329/50000)⟩, ⟨246, true, (205487/1000000)⟩, ⟨179, true, (169713/1000000)⟩, ⟨168, true, (2429/20000)⟩, ⟨69, true, (9691/62500)⟩, ⟨129, true, (153283/1000000)⟩] ++ state81
theorem checked82 : replayWithCorners facts clauses state81 steps82 = some state82 := by
  decide +kernel

def kept83 : List Endpoint := [⟨237, true, (17843/50000)⟩, ⟨15, true, (75481/500000)⟩, ⟨346, true, (15329/50000)⟩, ⟨246, true, (205487/1000000)⟩, ⟨179, true, (169713/1000000)⟩, ⟨168, true, (2429/20000)⟩, ⟨69, true, (9691/62500)⟩, ⟨129, true, (153283/1000000)⟩, ⟨358, true, (111241/1000000)⟩, ⟨57, true, (137053/1000000)⟩, ⟨126, true, (51631/500000)⟩, ⟨569, true, (37159/200000)⟩, ⟨36, true, (94141/1000000)⟩, ⟨56, true, (9363/62500)⟩, ⟨139, true, (284699/1000000)⟩, ⟨14, true, (24167/100000)⟩, ⟨247, true, (13691/50000)⟩, ⟨47, true, (36367/250000)⟩, ⟨389, true, (137787/1000000)⟩, ⟨138, true, (73733/500000)⟩, ⟨38, true, (102879/1000000)⟩, ⟨236, true, (164809/1000000)⟩, ⟨568, true, (421911/1000000)⟩, ⟨145, true, (38993/125000)⟩, ⟨48, true, (241797/500000)⟩, ⟨17, true, (81997/500000)⟩, ⟨378, true, (7131/62500)⟩, ⟨279, false, (93827/200000)⟩, ⟨67, true, (111933/1000000)⟩, ⟨79, true, (201947/1000000)⟩, ⟨678, true, (235911/1000000)⟩, ⟨78, false, (615289/1000000)⟩, ⟨37, false, (313081/500000)⟩, ⟨469, false, (28147/50000)⟩, ⟨146, false, (432529/1000000)⟩, ⟨16, true, (3751/31250)⟩, ⟨469, true, (51647/125000)⟩, ⟨167, true, (9671/62500)⟩, ⟨146, true, (236783/1000000)⟩, ⟨169, true, (79821/500000)⟩, ⟨149, true, (71061/200000)⟩, ⟨356, true, (113403/250000)⟩, ⟨279, true, (5494/15625)⟩, ⟨349, true, (389673/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨25, false, (627216984917/1000000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨379, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked83 : references state82 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 31, 36, 38, 39, 41, 43, 44, 47, 48, 49, 50, 55, 56, 60, 62, 63, 65, 66, 67, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] = some kept83 := by decide +kernel

def steps83 : List Step := [⟨.polynomial 25, [41, 68, 65, 76, 73, 38, 48], ⟨367, true, (8371/31250)⟩⟩, ⟨.polynomial 26, [66, 41, 64, 39, 12, 69, 49], ⟨679, true, (33213/200000)⟩⟩, ⟨.polynomial 90, [91, 38, 9, 89, 87, 5, 36], ⟨29, true, (165979/1000000)⟩⟩, ⟨.polynomial 29, [75, 66, 42, 76, 17, 68, 47], ⟨369, true, (43497/200000)⟩⟩, ⟨.polynomial 97, [16, 39, 76], ⟨13, true, (307173/1000000)⟩⟩, ⟨.polynomial 74, [37, 33, 4], ⟨36, false, (246357/1000000)⟩⟩, ⟨.polynomial 74, [18, 34, 5], ⟨37, true, (236973/500000)⟩⟩, ⟨.polynomial 36, [24, 36, 74], ⟨49, true, (88083/200000)⟩⟩]
def state83 : List Endpoint := [⟨49, true, (88083/200000)⟩, ⟨37, true, (236973/500000)⟩, ⟨36, false, (246357/1000000)⟩, ⟨13, true, (307173/1000000)⟩, ⟨369, true, (43497/200000)⟩, ⟨29, true, (165979/1000000)⟩, ⟨679, true, (33213/200000)⟩, ⟨367, true, (8371/31250)⟩] ++ kept83
theorem checked83 : replayWithCorners facts clauses kept83 steps83 = some state83 := by
  decide +kernel

def steps84 : List Step := [⟨.polynomial 37, [43, 92, 13], ⟨18, true, (167241/500000)⟩⟩, ⟨.polynomial 38, [9, 89, 82], ⟨235, true, (27143/50000)⟩⟩, ⟨.polynomial 75, [31, 88, 6], ⟨239, true, (237647/500000)⟩⟩, ⟨.polynomial 39, [27, 53, 78], ⟨249, true, (179609/250000)⟩⟩, ⟨.polynomial 40, [93, 90, 23], ⟨259, true, (74359/200000)⟩⟩, ⟨.polynomial 41, [23, 92, 50], ⟨127, true, (175499/500000)⟩⟩, ⟨.polynomial 42, [93, 92, 12], ⟨279, true, (70413/200000)⟩⟩, ⟨.polynomial 44, [88, 14, 80], ⟨356, true, (28367/62500)⟩⟩]
def state84 : List Endpoint := [⟨356, true, (28367/62500)⟩, ⟨279, true, (70413/200000)⟩, ⟨127, true, (175499/500000)⟩, ⟨259, true, (74359/200000)⟩, ⟨249, true, (179609/250000)⟩, ⟨239, true, (237647/500000)⟩, ⟨235, true, (27143/50000)⟩, ⟨18, true, (167241/500000)⟩] ++ state83
theorem checked84 : replayWithCorners facts clauses state83 steps84 = some state84 := by
  decide +kernel

def steps85 : List Step := [⟨.polynomial 46, [84, 63, 20], ⟨479, false, (43229/250000)⟩⟩, ⟨.polynomial 46, [85, 84, 21], ⟨149, true, (355713/1000000)⟩⟩, ⟨.polynomial 48, [5, 79], ⟨59, true, (143841/1000000)⟩⟩, ⟨.polynomial 77, [1, 52], ⟨169, true, (15997/100000)⟩⟩, ⟨.polynomial 78, [56, 67], ⟨146, true, (237231/1000000)⟩⟩, ⟨.polynomial 92, [44], ⟨134, false, (86007/125000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [84, 25, 109, 110, 47, 8, 90], ⟨167, true, (31011/200000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [83, 25, 110, 35, 24, 97, 46], ⟨156, true, (111359/500000)⟩⟩]
def state85 : List Endpoint := [⟨156, true, (111359/500000)⟩, ⟨167, true, (31011/200000)⟩, ⟨134, false, (86007/125000)⟩, ⟨146, true, (237231/1000000)⟩, ⟨169, true, (15997/100000)⟩, ⟨59, true, (143841/1000000)⟩, ⟨149, true, (355713/1000000)⟩, ⟨479, false, (43229/250000)⟩] ++ state84
theorem checked85 : replayWithCorners facts clauses state84 steps85 = some state85 := by
  decide +kernel

def steps86 : List Step := [⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [83, 8, 37, 36, 48, 99, 93], ⟨468, true, (149521/500000)⟩⟩, ⟨.barycentric ⟨(0,3,7), 6, 0,8, true⟩, [57, 24, 53, 37, 45, 56], ⟨68, false, (223689/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [84, 1, 110, 113, 85, 103, 34], ⟨356, false, (585169/1000000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [58, 57, 111, 55, 59, 53], ⟨367, false, (99213/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [81, 100, 38, 49, 16, 71, 10], ⟨469, true, (6463/15625)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [81, 25, 107, 50, 118, 24, 114], ⟨16, true, (1876/15625)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [79, 1, 108, 33, 79], ⟨246, false, (368917/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [58, 29, 109, 110, 31, 20], ⟨236, true, (164963/1000000)⟩⟩]
def state86 : List Endpoint := [⟨236, true, (164963/1000000)⟩, ⟨246, false, (368917/1000000)⟩, ⟨16, true, (1876/15625)⟩, ⟨469, true, (6463/15625)⟩, ⟨367, false, (99213/250000)⟩, ⟨356, false, (585169/1000000)⟩, ⟨68, false, (223689/1000000)⟩, ⟨468, true, (149521/500000)⟩] ++ state85
theorem checked86 : replayWithCorners facts clauses state85 steps86 = some state86 := by
  decide +kernel

def steps87 : List Step := [⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [59, 30, 110, 111, 115, 58, 50], ⟨368, true, (5303/50000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,9, true⟩, [60, 31, 111, 112, 85, 104], ⟨369, false, (425731/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [61, 32, 112, 113, 84, 102, 16], ⟨146, false, (216111/500000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,9, true⟩, [62, 33, 113, 114, 84, 18], ⟨469, false, (112539/200000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,3, true⟩, [9, 101, 35, 109, 95, 30], ⟨37, false, (78259/125000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 0,8, true⟩, [10, 102, 36, 110, 57, 93, 11], ⟨78, false, (12303/20000)⟩⟩, ⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [11, 103, 37, 111, 112, 14], ⟨157, true, (62997/500000)⟩⟩, ⟨.barycentric ⟨(4,5,1), 7, 6,8, false⟩, [87, 0, 107, 109, 14, 61, 44], ⟨678, true, (236957/1000000)⟩⟩]
def state87 : List Endpoint := [⟨678, true, (236957/1000000)⟩, ⟨157, true, (62997/500000)⟩, ⟨78, false, (12303/20000)⟩, ⟨37, false, (78259/125000)⟩, ⟨469, false, (112539/200000)⟩, ⟨146, false, (216111/500000)⟩, ⟨369, false, (425731/1000000)⟩, ⟨368, true, (5303/50000)⟩] ++ state86
theorem checked87 : replayWithCorners facts clauses state86 steps87 = some state87 := by
  decide +kernel

def kept88 : List Endpoint := [⟨678, true, (236957/1000000)⟩, ⟨157, true, (62997/500000)⟩, ⟨78, false, (12303/20000)⟩, ⟨37, false, (78259/125000)⟩, ⟨469, false, (112539/200000)⟩, ⟨146, false, (216111/500000)⟩, ⟨369, false, (425731/1000000)⟩, ⟨368, true, (5303/50000)⟩, ⟨236, true, (164963/1000000)⟩, ⟨246, false, (368917/1000000)⟩, ⟨16, true, (1876/15625)⟩, ⟨469, true, (6463/15625)⟩, ⟨367, false, (99213/250000)⟩, ⟨468, true, (149521/500000)⟩, ⟨156, true, (111359/500000)⟩, ⟨167, true, (31011/200000)⟩, ⟨134, false, (86007/125000)⟩, ⟨146, true, (237231/1000000)⟩, ⟨169, true, (15997/100000)⟩, ⟨59, true, (143841/1000000)⟩, ⟨149, true, (355713/1000000)⟩, ⟨356, true, (28367/62500)⟩, ⟨279, true, (70413/200000)⟩, ⟨259, true, (74359/200000)⟩, ⟨249, true, (179609/250000)⟩, ⟨235, true, (27143/50000)⟩, ⟨18, true, (167241/500000)⟩, ⟨49, true, (88083/200000)⟩, ⟨37, true, (236973/500000)⟩, ⟨369, true, (43497/200000)⟩, ⟨29, true, (165979/1000000)⟩, ⟨237, true, (17843/50000)⟩, ⟨15, true, (75481/500000)⟩, ⟨179, true, (169713/1000000)⟩, ⟨69, true, (9691/62500)⟩, ⟨129, true, (153283/1000000)⟩, ⟨358, true, (111241/1000000)⟩, ⟨57, true, (137053/1000000)⟩, ⟨126, true, (51631/500000)⟩, ⟨36, true, (94141/1000000)⟩, ⟨14, true, (24167/100000)⟩, ⟨389, true, (137787/1000000)⟩, ⟨138, true, (73733/500000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨235, false, (735953/1000000)⟩, ⟨234, false, (291644190793/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨578, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩, ⟨23, true, (93/1000)⟩]
theorem retainChecked88 : references state87 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 33, 36, 37, 40, 41, 44, 46, 47, 48, 49, 50, 52, 55, 58, 59, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130] = some kept88 := by decide +kernel

def steps88 : List Step := [⟨.barycentric ⟨(4,9,1), 7, 0,4, false⟩, [47, 33, 66, 67, 40, 27], ⟨47, true, (72807/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [48, 34, 67, 68, 86, 11, 35], ⟨67, true, (4481/40000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [49, 35, 68, 69, 82, 26], ⟨247, true, (273859/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [50, 36, 69, 70, 52, 38], ⟨279, false, (234497/500000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 3,8, false⟩, [51, 37, 70, 71, 77, 46, 45], ⟨378, true, (28547/250000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [52, 38, 71, 72, 22, 16], ⟨467, true, (138949/1000000)⟩⟩, ⟨.barycentric ⟨(5,6,8), 7, 0,1, true⟩, [51, 6, 69, 70, 38, 16, 32], ⟨17, true, (164267/1000000)⟩⟩, ⟨.polynomial 93, [35, 44, 78], ⟨35, true, (703999/1000000)⟩⟩]
def state88 : List Endpoint := [⟨35, true, (703999/1000000)⟩, ⟨17, true, (164267/1000000)⟩, ⟨467, true, (138949/1000000)⟩, ⟨378, true, (28547/250000)⟩, ⟨279, false, (234497/500000)⟩, ⟨247, true, (273859/1000000)⟩, ⟨67, true, (4481/40000)⟩, ⟨47, true, (72807/500000)⟩] ++ kept88
theorem checked88 : replayWithCorners facts clauses kept88 steps88 = some state88 := by
  decide +kernel

def steps89 : List Step := [⟨.polynomial 57, [7, 45, 77], ⟨45, true, (375667/1000000)⟩⟩, ⟨.polynomial 58, [94, 91, 22], ⟨48, true, (242521/500000)⟩⟩, ⟨.polynomial 79, [18, 86, 39], ⟨239, true, (59431/125000)⟩⟩, ⟨.polynomial 80, [8, 33, 77], ⟨249, true, (179731/250000)⟩⟩, ⟨.polynomial 61, [91, 50, 26], ⟨125, true, (20949/50000)⟩⟩, ⟨.polynomial 81, [9, 90, 89], ⟨679, false, (141497/500000)⟩⟩, ⟨.polynomial 2, [83, 81, 15], ⟨145, true, (155997/500000)⟩⟩, ⟨.polynomial 63, [84, 9, 79], ⟨456, true, (324949/1000000)⟩⟩]
def state89 : List Endpoint := [⟨456, true, (324949/1000000)⟩, ⟨145, true, (155997/500000)⟩, ⟨679, false, (141497/500000)⟩, ⟨125, true, (20949/50000)⟩, ⟨249, true, (179731/250000)⟩, ⟨239, true, (59431/125000)⟩, ⟨48, true, (242521/500000)⟩, ⟨45, true, (375667/1000000)⟩] ++ state88
theorem checked89 : replayWithCorners facts clauses state88 steps89 = some state89 := by
  decide +kernel

def steps90 : List Step := [⟨.polynomial 82, [47, 92, 5, 93, 12], ⟨236, true, (165043/1000000)⟩⟩, ⟨.polynomial 6, [105, 53, 9, 98, 71], ⟨38, true, (103019/1000000)⟩⟩, ⟨.polynomial 87, [99, 61, 7, 91, 73], ⟨389, true, (27587/200000)⟩⟩, ⟨.polynomial 8, [99, 85, 7, 86, 66], ⟨247, true, (273963/1000000)⟩⟩, ⟨.polynomial 67, [94, 38, 90, 40, 25], ⟨139, true, (285417/1000000)⟩⟩, ⟨.polynomial 98, [60, 85, 19, 42, 33], ⟨56, true, (75091/500000)⟩⟩, ⟨.polynomial 94, [0, 29, 104, 43, 67], ⟨36, true, (47133/500000)⟩⟩, ⟨.polynomial 68, [102, 34, 99, 7, 32], ⟨569, true, (46547/250000)⟩⟩]
def state90 : List Endpoint := [⟨569, true, (46547/250000)⟩, ⟨36, true, (47133/500000)⟩, ⟨56, true, (75091/500000)⟩, ⟨139, true, (285417/1000000)⟩, ⟨247, true, (273963/1000000)⟩, ⟨389, true, (27587/200000)⟩, ⟨38, true, (103019/1000000)⟩, ⟨236, true, (165043/1000000)⟩] ++ state89
theorem checked90 : replayWithCorners facts clauses state89 steps90 = some state90 := by
  decide +kernel

def kept91 : List Endpoint := [⟨569, true, (46547/250000)⟩, ⟨36, true, (47133/500000)⟩, ⟨56, true, (75091/500000)⟩, ⟨139, true, (285417/1000000)⟩, ⟨247, true, (273963/1000000)⟩, ⟨389, true, (27587/200000)⟩, ⟨38, true, (103019/1000000)⟩, ⟨236, true, (165043/1000000)⟩, ⟨145, true, (155997/500000)⟩, ⟨679, false, (141497/500000)⟩, ⟨125, true, (20949/50000)⟩, ⟨249, true, (179731/250000)⟩, ⟨48, true, (242521/500000)⟩, ⟨45, true, (375667/1000000)⟩, ⟨17, true, (164267/1000000)⟩, ⟨378, true, (28547/250000)⟩, ⟨279, false, (234497/500000)⟩, ⟨67, true, (4481/40000)⟩, ⟨678, true, (236957/1000000)⟩, ⟨78, false, (12303/20000)⟩, ⟨37, false, (78259/125000)⟩, ⟨469, false, (112539/200000)⟩, ⟨369, false, (425731/1000000)⟩, ⟨368, true, (5303/50000)⟩, ⟨16, true, (1876/15625)⟩, ⟨469, true, (6463/15625)⟩, ⟨167, true, (31011/200000)⟩, ⟨134, false, (86007/125000)⟩, ⟨146, true, (237231/1000000)⟩, ⟨169, true, (15997/100000)⟩, ⟨59, true, (143841/1000000)⟩, ⟨149, true, (355713/1000000)⟩, ⟨356, true, (28367/62500)⟩, ⟨279, true, (70413/200000)⟩, ⟨259, true, (74359/200000)⟩, ⟨235, true, (27143/50000)⟩, ⟨29, true, (165979/1000000)⟩, ⟨237, true, (17843/50000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨58, false, (436821/500000)⟩, ⟨49, false, (819130844137/1000000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨34, false, (188592168499/250000000000)⟩, ⟨24, false, (124347819271/200000000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨159, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨458, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨58, true, (347/500)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked91 : references state90 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 17, 19, 20, 22, 24, 26, 27, 28, 30, 31, 34, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 54, 55, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 80, 81, 82, 83, 84, 85, 86, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111] = some kept91 := by decide +kernel

def steps91 : List Step := [⟨.polynomial 84, [69, 29, 68, 26, 9], ⟨126, true, (51763/500000)⟩⟩, ⟨.polynomial 14, [7, 61, 77, 66, 52], ⟨358, true, (111261/1000000)⟩⟩, ⟨.polynomial 15, [38, 33, 77, 13, 52], ⟨129, true, (1537/10000)⟩⟩, ⟨.polynomial 95, [34, 4, 6, 80, 41, 27, 30], ⟨69, true, (38827/250000)⟩⟩, ⟨.polynomial 19, [63, 38, 62, 14, 35, 74, 50], ⟨179, true, (169979/1000000)⟩⟩, ⟨.polynomial 20, [64, 73, 63, 4, 36, 74, 46], ⟨246, true, (102869/500000)⟩⟩, ⟨.polynomial 85, [19, 29, 66, 7, 18, 38, 55], ⟨346, true, (76907/250000)⟩⟩, ⟨.polynomial 72, [64, 8, 82, 39, 37, 69, 29], ⟨15, true, (151161/1000000)⟩⟩]
def state91 : List Endpoint := [⟨15, true, (151161/1000000)⟩, ⟨346, true, (76907/250000)⟩, ⟨246, true, (102869/500000)⟩, ⟨179, true, (169979/1000000)⟩, ⟨69, true, (38827/250000)⟩, ⟨129, true, (1537/10000)⟩, ⟨358, true, (111261/1000000)⟩, ⟨126, true, (51763/500000)⟩] ++ kept91
theorem checked91 : replayWithCorners facts clauses kept91 steps91 = some state91 := by
  decide +kernel

def steps92 : List Step := [⟨.polynomial 25, [40, 67, 64, 74, 71, 36, 51], ⟨367, true, (33503/125000)⟩⟩, ⟨.polynomial 26, [65, 40, 64, 37, 9, 68, 52], ⟨679, true, (41583/250000)⟩⟩, ⟨.polynomial 29, [72, 65, 39, 73, 13, 66, 49], ⟨369, true, (54477/250000)⟩⟩, ⟨.polynomial 97, [12, 35, 73], ⟨13, true, (30733/100000)⟩⟩, ⟨.polynomial 75, [19, 80, 1], ⟨239, true, (475951/1000000)⟩⟩, ⟨.polynomial 39, [17, 46, 71], ⟨249, true, (179757/250000)⟩⟩, ⟨.polynomial 40, [85, 82, 14], ⟨259, true, (93047/250000)⟩⟩, ⟨.polynomial 41, [14, 84, 41], ⟨127, true, (351581/1000000)⟩⟩]
def state92 : List Endpoint := [⟨127, true, (351581/1000000)⟩, ⟨259, true, (93047/250000)⟩, ⟨249, true, (179757/250000)⟩, ⟨239, true, (475951/1000000)⟩, ⟨13, true, (30733/100000)⟩, ⟨369, true, (54477/250000)⟩, ⟨679, true, (41583/250000)⟩, ⟨367, true, (33503/125000)⟩] ++ state91
theorem checked92 : replayWithCorners facts clauses state91 steps92 = some state92 := by
  decide +kernel

def steps93 : List Step := [⟨.polynomial 42, [85, 84, 6], ⟨279, true, (88083/250000)⟩⟩, ⟨.polynomial 44, [80, 8, 73], ⟨356, true, (56753/125000)⟩⟩, ⟨.polynomial 46, [77, 76, 13], ⟨149, true, (355979/1000000)⟩⟩, ⟨.polynomial 77, [0, 40], ⟨169, true, (80087/500000)⟩⟩, ⟨.polynomial 78, [45, 62], ⟨146, true, (237493/1000000)⟩⟩, ⟨.barycentric ⟨(0,2,4), 6, 1,7, true⟩, [75, 15, 98, 99, 35, 5, 80], ⟨167, true, (155261/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,4), 6, 5,1, false⟩, [75, 15, 99, 23, 14, 86, 30], ⟨156, true, (222901/1000000)⟩⟩, ⟨.barycentric ⟨(0,3,5), 6, 4,8, true⟩, [75, 5, 25, 24, 35, 88, 83], ⟨468, true, (2399/8000)⟩⟩]
def state93 : List Endpoint := [⟨468, true, (2399/8000)⟩, ⟨156, true, (222901/1000000)⟩, ⟨167, true, (155261/1000000)⟩, ⟨146, true, (237493/1000000)⟩, ⟨169, true, (80087/500000)⟩, ⟨149, true, (355979/1000000)⟩, ⟨356, true, (56753/125000)⟩, ⟨279, true, (88083/250000)⟩] ++ state92
theorem checked93 : replayWithCorners facts clauses state92 steps93 = some state93 := by
  decide +kernel

def kept94 : List Endpoint := [⟨468, true, (2399/8000)⟩, ⟨156, true, (222901/1000000)⟩, ⟨167, true, (155261/1000000)⟩, ⟨146, true, (237493/1000000)⟩, ⟨169, true, (80087/500000)⟩, ⟨149, true, (355979/1000000)⟩, ⟨356, true, (56753/125000)⟩, ⟨279, true, (88083/250000)⟩, ⟨259, true, (93047/250000)⟩, ⟨249, true, (179757/250000)⟩, ⟨239, true, (475951/1000000)⟩, ⟨13, true, (30733/100000)⟩, ⟨369, true, (54477/250000)⟩, ⟨679, true, (41583/250000)⟩, ⟨367, true, (33503/125000)⟩, ⟨246, true, (102869/500000)⟩, ⟨179, true, (169979/1000000)⟩, ⟨69, true, (38827/250000)⟩, ⟨129, true, (1537/10000)⟩, ⟨358, true, (111261/1000000)⟩, ⟨126, true, (51763/500000)⟩, ⟨36, true, (47133/500000)⟩, ⟨389, true, (27587/200000)⟩, ⟨236, true, (165043/1000000)⟩, ⟨378, true, (28547/250000)⟩, ⟨279, false, (234497/500000)⟩, ⟨67, true, (4481/40000)⟩, ⟨678, true, (236957/1000000)⟩, ⟨78, false, (12303/20000)⟩, ⟨37, false, (78259/125000)⟩, ⟨235, true, (27143/50000)⟩, ⟨237, true, (17843/50000)⟩, ⟨349, true, (389673/1000000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨149, false, (435629/1000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨249, false, (875549/1000000)⟩, ⟨124, false, (215887002681/250000000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨123, false, (321478253507/500000000000)⟩, ⟨48, false, (166551/250000)⟩, ⟨35, false, (215101/250000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨135, true, (71257224431/125000000000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨345, true, (34899/250000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨124, true, (564371/1000000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked94 : references state93 [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 25, 29, 31, 39, 40, 41, 42, 43, 44, 59, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 75, 76, 79, 80, 82, 83, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 103] = some kept94 := by decide +kernel

def steps94 : List Step := [⟨.barycentric ⟨(0,8,4), 6, 3,5, true⟩, [43, 0, 62, 64, 44, 55, 19], ⟨356, false, (292583/500000)⟩⟩, ⟨.barycentric ⟨(0,8,7), 6, 3,7, true⟩, [29, 28, 63, 27, 30, 25], ⟨367, false, (99153/250000)⟩⟩, ⟨.barycentric ⟨(2,3,1), 6, 4,9, false⟩, [44, 52, 22, 25, 11, 34, 7], ⟨469, true, (413917/1000000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [44, 15, 59, 26, 69, 14, 66], ⟨16, true, (30021/250000)⟩⟩, ⟨.barycentric ⟨(2,4,9), 6, 2,4, true⟩, [42, 1, 60, 19, 42], ⟨246, false, (46079/125000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [30, 18, 61, 62, 36, 15], ⟨236, true, (165143/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 3,8, false⟩, [31, 19, 62, 63, 67, 30, 28], ⟨368, true, (106111/1000000)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 4,1, true⟩, [32, 20, 63, 64, 46, 55, 12], ⟨146, false, (10801/25000)⟩⟩]
def state94 : List Endpoint := [⟨146, false, (10801/25000)⟩, ⟨368, true, (106111/1000000)⟩, ⟨236, true, (165143/1000000)⟩, ⟨246, false, (46079/125000)⟩, ⟨16, true, (30021/250000)⟩, ⟨469, true, (413917/1000000)⟩, ⟨367, false, (99153/250000)⟩, ⟨356, false, (292583/500000)⟩] ++ kept94
theorem checked94 : replayWithCorners facts clauses kept94 steps94 = some state94 := by
  decide +kernel

def steps95 : List Step := [⟨.barycentric ⟨(3,5,6), 7, 5,1, false⟩, [7, 54, 22, 59, 60, 9], ⟨157, true, (15753/125000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 0,6, false⟩, [45, 25, 56, 57, 73, 5, 26], ⟨67, true, (112083/1000000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,4, false⟩, [46, 26, 57, 58, 70, 19], ⟨247, true, (54797/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 2,9, false⟩, [47, 27, 58, 59, 49, 29], ⟨279, false, (93781/200000)⟩⟩, ⟨.barycentric ⟨(4,9,1), 7, 4,6, true⟩, [48, 28, 59, 60, 15, 9], ⟨467, true, (27813/200000)⟩⟩, ⟨.polynomial 58, [77, 75, 13], ⟨48, true, (3887/8000)⟩⟩, ⟨.polynomial 79, [8, 70, 26], ⟨239, true, (476051/1000000)⟩⟩, ⟨.polynomial 80, [4, 22, 62], ⟨249, true, (719317/1000000)⟩⟩]
def state95 : List Endpoint := [⟨249, true, (719317/1000000)⟩, ⟨239, true, (476051/1000000)⟩, ⟨48, true, (3887/8000)⟩, ⟨467, true, (27813/200000)⟩, ⟨279, false, (93781/200000)⟩, ⟨247, true, (54797/200000)⟩, ⟨67, true, (112083/1000000)⟩, ⟨157, true, (15753/125000)⟩] ++ state94
theorem checked95 : replayWithCorners facts clauses state94 steps95 = some state95 := by
  decide +kernel

def steps96 : List Step := [⟨.polynomial 61, [75, 36, 17], ⟨125, true, (419427/1000000)⟩⟩, ⟨.polynomial 81, [5, 74, 73], ⟨679, false, (56581/200000)⟩⟩, ⟨.polynomial 2, [67, 66, 9], ⟨145, true, (39003/125000)⟩⟩, ⟨.polynomial 63, [68, 6, 65], ⟨456, true, (65013/200000)⟩⟩, ⟨.polynomial 82, [51, 76, 5, 77, 8], ⟨236, true, (82597/500000)⟩⟩, ⟨.polynomial 8, [81, 68, 5, 69, 57], ⟨247, true, (274047/1000000)⟩⟩, ⟨.polynomial 67, [76, 26, 72, 27, 14], ⟨139, true, (285861/1000000)⟩⟩, ⟨.polynomial 98, [44, 69, 13, 29, 21], ⟨56, true, (150411/1000000)⟩⟩]
def state96 : List Endpoint := [⟨56, true, (150411/1000000)⟩, ⟨139, true, (285861/1000000)⟩, ⟨247, true, (274047/1000000)⟩, ⟨236, true, (82597/500000)⟩, ⟨456, true, (65013/200000)⟩, ⟨145, true, (39003/125000)⟩, ⟨679, false, (56581/200000)⟩, ⟨125, true, (419427/1000000)⟩] ++ state95
theorem checked96 : replayWithCorners facts clauses state95 steps96 = some state96 := by
  decide +kernel

def kept97 : List Endpoint := [⟨56, true, (150411/1000000)⟩, ⟨139, true, (285861/1000000)⟩, ⟨247, true, (274047/1000000)⟩, ⟨236, true, (82597/500000)⟩, ⟨456, true, (65013/200000)⟩, ⟨145, true, (39003/125000)⟩, ⟨679, false, (56581/200000)⟩, ⟨125, true, (419427/1000000)⟩, ⟨48, true, (3887/8000)⟩, ⟨279, false, (93781/200000)⟩, ⟨368, true, (106111/1000000)⟩, ⟨246, false, (46079/125000)⟩, ⟨16, true, (30021/250000)⟩, ⟨469, true, (413917/1000000)⟩, ⟨167, true, (155261/1000000)⟩, ⟨146, true, (237493/1000000)⟩, ⟨169, true, (80087/500000)⟩, ⟨149, true, (355979/1000000)⟩, ⟨356, true, (56753/125000)⟩, ⟨279, true, (88083/250000)⟩, ⟨259, true, (93047/250000)⟩, ⟨235, true, (27143/50000)⟩, ⟨237, true, (17843/50000)⟩, ⟨157, false, (9191/40000)⟩, ⟨568, false, (123349/200000)⟩, ⟨179, false, (249629/1000000)⟩, ⟨145, false, (435629/1000000)⟩, ⟨245, false, (7840886371/12500000000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨457, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨134, true, (564371/1000000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨257, true, (93/1000)⟩, ⟨256, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨46, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked97 : references state96 [0, 1, 2, 3, 4, 5, 6, 7, 10, 12, 17, 19, 20, 21, 26, 27, 28, 29, 30, 31, 32, 54, 55, 57, 58, 59, 61, 64, 65, 69, 70, 71, 72, 73, 74, 75, 77, 78, 80, 81, 82, 83, 85, 86, 87, 88, 89, 90] = some kept97 := by decide +kernel

def steps97 : List Step := [⟨.polynomial 94, [0, 10, 43, 18, 24], ⟨36, true, (94341/1000000)⟩⟩, ⟨.polynomial 68, [42, 14, 39, 5, 12], ⟨569, true, (186433/1000000)⟩⟩, ⟨.polynomial 84, [41, 18, 40, 16, 8], ⟨126, true, (103693/1000000)⟩⟩, ⟨.polynomial 19, [35, 23, 34, 10, 20, 43, 30], ⟨179, true, (170143/1000000)⟩⟩, ⟨.polynomial 20, [36, 42, 35, 1, 21, 43, 29], ⟨246, true, (205899/1000000)⟩⟩, ⟨.polynomial 25, [23, 37, 35, 42, 40, 20, 31], ⟨367, true, (16757/62500)⟩⟩, ⟨.polynomial 26, [36, 23, 35, 21, 4, 38, 32], ⟨679, true, (166497/1000000)⟩⟩, ⟨.polynomial 29, [41, 36, 23, 42, 8, 37, 30], ⟨369, true, (218171/1000000)⟩⟩]
def state97 : List Endpoint := [⟨369, true, (218171/1000000)⟩, ⟨679, true, (166497/1000000)⟩, ⟨367, true, (16757/62500)⟩, ⟨246, true, (205899/1000000)⟩, ⟨179, true, (170143/1000000)⟩, ⟨126, true, (103693/1000000)⟩, ⟨569, true, (186433/1000000)⟩, ⟨36, true, (94341/1000000)⟩] ++ kept97
theorem checked97 : replayWithCorners facts clauses kept97 steps97 = some state97 := by
  decide +kernel

def steps98 : List Step := [⟨.polynomial 32, [54, 53, 3], ⟨24, true, (391899/1000000)⟩⟩, ⟨.polynomial 97, [8, 21, 43], ⟨13, true, (12297/40000)⟩⟩, ⟨.polynomial 99, [13, 7, 44], ⟨123, true, (361887/1000000)⟩⟩, ⟨.polynomial 75, [14, 49, 3], ⟨239, true, (95273/200000)⟩⟩, ⟨.polynomial 100, [14, 52, 45], ⟨245, true, (460047/1000000)⟩⟩, ⟨.polynomial 39, [15, 32, 44], ⟨249, true, (719379/1000000)⟩⟩, ⟨.polynomial 44, [49, 8, 44], ⟨356, true, (14191/31250)⟩⟩, ⟨.polynomial 46, [47, 46, 11], ⟨149, true, (356143/1000000)⟩⟩]
def state98 : List Endpoint := [⟨149, true, (356143/1000000)⟩, ⟨356, true, (14191/31250)⟩, ⟨249, true, (719379/1000000)⟩, ⟨245, true, (460047/1000000)⟩, ⟨239, true, (95273/200000)⟩, ⟨123, true, (361887/1000000)⟩, ⟨13, true, (12297/40000)⟩, ⟨24, true, (391899/1000000)⟩] ++ state97
theorem checked98 : replayWithCorners facts clauses state97 steps98 = some state98 := by
  decide +kernel

def kept99 : List Endpoint := [⟨149, true, (356143/1000000)⟩, ⟨356, true, (14191/31250)⟩, ⟨249, true, (719379/1000000)⟩, ⟨245, true, (460047/1000000)⟩, ⟨239, true, (95273/200000)⟩, ⟨123, true, (361887/1000000)⟩, ⟨13, true, (12297/40000)⟩, ⟨24, true, (391899/1000000)⟩, ⟨369, true, (218171/1000000)⟩, ⟨679, true, (166497/1000000)⟩, ⟨246, true, (205899/1000000)⟩, ⟨236, true, (82597/500000)⟩, ⟨145, true, (39003/125000)⟩, ⟨48, true, (3887/8000)⟩, ⟨279, false, (93781/200000)⟩, ⟨235, true, (27143/50000)⟩, ⟨237, true, (17843/50000)⟩, ⟨239, false, (735953/1000000)⟩, ⟨579, true, (93/1000)⟩, ⟨567, true, (93/1000)⟩, ⟨479, true, (93/1000)⟩, ⟨147, true, (93/1000)⟩, ⟨136, true, (93/1000)⟩, ⟨357, true, (93/1000)⟩, ⟨348, true, (93/1000)⟩, ⟨269, true, (93/1000)⟩, ⟨267, true, (93/1000)⟩, ⟨238, true, (93/1000)⟩, ⟨68, true, (93/1000)⟩, ⟨19, true, (93/1000)⟩, ⟨26, true, (93/1000)⟩, ⟨12, true, (93/1000)⟩]
theorem retainChecked99 : references state98 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 19, 21, 24, 25, 37, 38, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 58, 59, 60, 62, 63] = some kept99 := by decide +kernel

def steps99 : List Step := [⟨.polynomial 92, [12], ⟨134, false, (85997/125000)⟩⟩, ⟨.barycentric ⟨(2,3,9), 6, 0,1, true⟩, [18, 9, 26, 12, 32, 7, 30], ⟨16, true, (3753/31250)⟩⟩, ⟨.barycentric ⟨(2,7,9), 6, 2,3, false⟩, [16, 11, 27, 28, 18, 6], ⟨236, true, (165257/1000000)⟩⟩]
def state99 : List Endpoint := [⟨236, true, (165257/1000000)⟩, ⟨16, true, (3753/31250)⟩, ⟨134, false, (85997/125000)⟩] ++ kept99
theorem checked99 : replayWithCorners facts clauses kept99 steps99 = some state99 := by
  decide +kernel

def factor0 : Polynomial := [(1,[1, 3]), (-1,[0, 1]), (1,[0]), ((-391899/1000000),[])]
def factor1 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor2 : Polynomial := [(1,[2, 5]), (-1,[0, 2]), ((-12297/40000),[])]
def factor3 : Polynomial := [(-1,[11]), (1,[0]), (1,[3, 10]), (-1,[0, 10]), ((-3887/8000),[])]
def factor4 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor5 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor6 : Polynomial := [(1,[2]), (-1,[1]), ((-27143/50000),[])]
def factor7 : Polynomial := [((539953/1000000),[]), (-1,[1]), (-1,[3, 4]), (1,[1, 3])]
def factor8 : Polynomial := [(1,[13]), (-1,[1, 13]), (-1,[3, 12]), (1,[1, 3]), ((-719379/1000000),[])]
def factor9 : Polynomial := [(-1,[11]), (1,[2, 11]), (1,[3, 10]), (-1,[2, 3]), ((-93/1000),[])]
def factor10 : Polynomial := [(-1,[5]), (1,[2, 5]), (-1,[2, 3]), ((85997/125000),[])]
def factor11 : Polynomial := [(1,[13]), (1,[5, 12]), (-1,[5]), (-1,[3, 12]), ((-356143/1000000),[])]
def factor12 : Polynomial := [(1,[2, 7]), (-1,[1, 7]), ((-165257/1000000),[])]
def factor13 : Polynomial := [(1,[5, 6]), (-1,[0, 6]), ((-3753/31250),[])]
def factor14 : Polynomial := [(-1,[2, 7]), (-1,[5, 6]), (1,[2, 5]), ((-93/1000),[])]
def factor15 : Polynomial := [(1,[7]), (-1,[1, 7]), (-1,[3, 6]), (1,[1, 3]), ((-205899/1000000),[])]
def factor16 : Polynomial := [(-1,[8, 13]), (1,[8]), (1,[4, 13]), (1,[9, 12]), (-1,[4, 9]), (-1,[12]), ((-93/1000),[])]
def factor17 : Polynomial := [(1,[6, 9]), (-1,[6]), (-1,[4, 9]), (-1,[7, 8]), (1,[4, 7]), (1,[8]), ((-93/1000),[])]
def factor18 : Polynomial := [(1,[9]), (1,[5, 8]), (-1,[5]), (-1,[3, 8]), ((-93/1000),[])]
def factor19 : Polynomial := [(-1,[6, 11]), (1,[0, 6]), (1,[7, 10]), (-1,[0, 10]), ((-93/1000),[])]
def factor20 : Polynomial := [(1,[4, 9]), (-1,[2, 9]), (-1,[8]), (1,[2]), ((-93/1000),[])]
def factor21 : Polynomial := [(-1,[8, 13]), (1,[3, 8]), (1,[13]), (1,[9, 12]), (-1,[9]), (-1,[3, 12]), ((-93/1000),[])]
def factor22 : Polynomial := [(1,[4, 7]), (-1,[2, 7]), (-1,[6]), (1,[2]), ((-14191/31250),[])]
def factor23 : Polynomial := [(1,[5]),(-1,[3])]
def factor24 : Polynomial := [(1,[2, 11]), (-1,[1, 11]), ((-93/1000),[])]
def factor25 : Polynomial := [(1,[3]), (-1,[11]), (-1,[2, 3]), (1,[2, 11]), ((-93/1000),[])]
def factor26 : Polynomial := [(1,[5, 12]), (-1,[0, 12]), ((-93/1000),[])]
def factor27 : Polynomial := [(1,[1, 5]), (-1,[0, 1]), ((-93/1000),[])]
def factor28 : Polynomial := [(1,[4]),(-1,[3])]
namespace CoordinateRelation29
def rel : Relation := Relation.quad (0,2,3,1) [6] false
end CoordinateRelation29
def factor29 : Polynomial := [(-1,[0, 1]), (1,[2, 5]), ((-449/1000),[])]
namespace CoordinateRelation30
def rel : Relation := Relation.quad (0,2,7,5) [6] false
end CoordinateRelation30
def factor30 : Polynomial := [(1,[1, 9]), (-1,[0, 1]), (-1,[4, 9]), (1,[0, 4]), (1,[8]), ((-449/1000),[])]
def factor31 : Polynomial := [(1,[2, 5]), (-1,[1, 5]), ((-361887/1000000),[])]
def factor32 : Polynomial := [(1,[1, 7]), (-1,[0, 1]), (1,[0, 6]), ((-93/1000),[])]

def coordinateFactors : List Polynomial := [factor0, factor1, factor2, factor3, factor4, factor5, factor6, factor7, factor8, factor9, factor10, factor11, factor12, factor13, factor14, factor15, factor16, factor17, factor18, factor19, factor20, factor21, factor22, factor23, factor24, factor25, factor26, factor27, factor28, factor29, factor30, factor31, factor32]
theorem coordinateFactors_hold (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
    ∀ factor ∈ coordinateFactors, 0 ≤ factor.eval (coords a h b c e f X) := by
  simp only [coordinateFactors,List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,List.forall_mem_nil _⟩
  · have he := hb (⟨24, true, (391899/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,4) true hs (by decide) (by decide +kernel)
    change (((391899/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,4)) at he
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
  · have he := hb (⟨13, true, (12297/40000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,3,1) true hs (by decide) (by decide +kernel)
    change (((12297/40000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,3,1)) at he
    rw [← hsg] at he
    unfold factor2
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨48, true, (3887/8000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,4,8) false hs (by decide) (by decide +kernel)
    change (((3887/8000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,4,8)) at he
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
  · have he := hb (⟨235, true, (27143/50000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,5) true hs (by decide) (by decide +kernel)
    change (((27143/50000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,5)) at he
    rw [← hsg] at he
    unfold factor6
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨245, true, (460047/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,5) true hs (by decide) (by decide +kernel)
    change (((460047/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,5)) at he
    rw [← hsg] at he
    unfold factor7
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨249, true, (719379/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,9) true hs (by decide) (by decide +kernel)
    change (((719379/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,9)) at he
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
  · have he := hb (⟨134, false, (85997/125000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,4,1) true hs (by decide) (by decide +kernel)
    change areaVars W (areaIndex (3,4,1)) ≤ (((85997/125000):ℚ):ℝ) at he
    rw [← hsg] at he
    unfold factor10
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨149, true, (356143/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,9) false hs (by decide) (by decide +kernel)
    change (((356143/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,9)) at he
    rw [← hsg] at he
    unfold factor11
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨236, true, (165257/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,6) true hs (by decide) (by decide +kernel)
    change (((165257/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,6)) at he
    rw [← hsg] at he
    unfold factor12
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨16, true, (3753/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,1,6) false hs (by decide) (by decide +kernel)
    change (((3753/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (0,1,6)) at he
    rw [← hsg] at he
    unfold factor13
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨136, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,1,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,1,6)) at he
    rw [← hsg] at he
    unfold factor14
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨246, true, (205899/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,4,6) true hs (by decide) (by decide +kernel)
    change (((205899/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,4,6)) at he
    rw [← hsg] at he
    unfold factor15
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨579, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,7,9)) at he
    rw [← hsg] at he
    unfold factor16
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨567, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (5,6,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (5,6,7)) at he
    rw [← hsg] at he
    unfold factor17
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨147, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,1,7) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,1,7)) at he
    rw [← hsg] at he
    unfold factor18
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨68, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,6,8) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,6,8)) at he
    rw [← hsg] at he
    unfold factor19
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨357, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,7) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,7)) at he
    rw [← hsg] at he
    unfold factor20
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨479, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (4,7,9) false hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (4,7,9)) at he
    rw [← hsg] at he
    unfold factor21
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨356, true, (14191/31250)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (3,5,6) true hs (by decide) (by decide +kernel)
    change (((14191/31250):ℚ):ℝ) ≤ areaVars W (areaIndex (3,5,6)) at he
    rw [← hsg] at he
    unfold factor22
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := p.anchors.2.2.2.2.2.2.2.1
    unfold factor23
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have he := p.projected_budgets.2.t3
    unfold factor24
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    change (93/1000:ℝ) ≤ _ at he
    nlinarith only [he]
  · have he := p.projected_budgets.2.t4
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
  · have he := p.contact_order
    unfold factor28
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical]
    linarith only [he]
  · have hr := quad_cost_clause p.domain hs (0,2,3,1) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation29.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation29.rel.index facts true).getD [] = (CoordinateRelation29.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation29.rel.terms) hs (by decide +kernel) hr
    unfold factor29
    norm_num [CoordinateRelation29.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have hr := quad_cost_clause p.domain hs (0,2,7,5) [6] false (by decide +kernel)
    change Clause.Holds (areaVars W) [(CoordinateRelation30.rel.index facts true).getD []] at hr
    have hel : (CoordinateRelation30.rel.index facts true).getD [] = (CoordinateRelation30.rel.terms.index facts).getD [] := by decide +kernel
    rw [hel] at hr
    have hrel := nonneg_of_index_clause (p := CoordinateRelation30.rel.terms) hs (by decide +kernel) hr
    unfold factor30
    norm_num [CoordinateRelation30.rel,Relation.terms,SignedPoly.evaluate,
      earSupportTerms,OneCorner.Pentagon.quadCost,OneCorner.Pentagon.σ,
      IntervalCertificate.Polynomial.eval,coords,physical,polarity,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at hrel ⊢
    nlinarith only [hrel]
  · have he := hb (⟨123, true, (361887/1000000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (2,3,1) true hs (by decide) (by decide +kernel)
    change (((361887/1000000):ℚ):ℝ) ≤ areaVars W (areaIndex (2,3,1)) at he
    rw [← hsg] at he
    unfold factor31
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]
  · have he := hb (⟨26, true, (93/1000)⟩) (by decide +kernel)
    have hsg := signed_areaVars_index (0,2,6) true hs (by decide) (by decide +kernel)
    change (((93/1000):ℚ):ℝ) ≤ areaVars W (areaIndex (0,2,6)) at he
    rw [← hsg] at he
    unfold factor32
    norm_num [IntervalCertificate.Polynomial.eval,coords,physical,sgArea,Bracket.eval,
      vertices,sixConfig,nConfig,sarea] at he ⊢
    nlinarith only [he]

def terminalBox : Box := [((66441/250000),(291/1000)), ((234127/1000000),(140301/500000)), ((12311/15625),(816197/1000000)), ((153249/250000),(662983/1000000)), ((612233/1000000),(733031/1000000)), ((637747/1000000),(657721/1000000)), ((383/1250),(4031/12500)), ((35489/125000),(29687/100000)), ((270577/500000),(45401/62500)), ((68283/100000),(394077/500000)), ((194471/200000),1), ((157009/1000000),(44277/250000)), ((234127/1000000),(12399/40000)), ((986217/1000000),1)]

def box0 : Box := [((75419/500000),(103267/200000)), ((64333/500000),(39693/125000)), ((39/64),(215101/250000)), ((612233/1000000),(396281/500000)), ((564371/1000000),(215101/250000)), ((564371/1000000),(436819/500000)), ((217429/1000000),(456153/1000000)), ((219313/1000000),(68137/125000)), ((505577/1000000),(191893/250000)), ((656531/1000000),(220/251)), ((157791/200000),1), ((63547/500000),(306687/1000000)), ((64333/500000),(520331/1000000)), ((73397/100000),1)]
def cutGroup0 : List Cut := [⟨0,0,true,(75419/500000)⟩, ⟨1,1,true,(64333/500000)⟩, ⟨2,0,false,(103267/200000)⟩, ⟨3,3,true,(612233/1000000)⟩, ⟨3,11,false,(306687/1000000)⟩, ⟨4,12,true,(64333/500000)⟩, ⟨5,11,true,(63547/500000)⟩, ⟨6,1,false,(39693/125000)⟩]
theorem cutCheck0 : refineBox coordinateFactors BoundsRmpmpmppp.Stage1.terminalBox cutGroup0 = some box0 := by
  decide +kernel

def box1 : Box := [((75419/500000),(103267/200000)), ((64333/500000),(39693/125000)), ((335763/500000),(860249/1000000)), ((612233/1000000),(748437/1000000)), ((564371/1000000),(12507/15625)), ((564371/1000000),(662983/1000000)), ((217429/1000000),(456153/1000000)), ((219313/1000000),(68137/125000)), ((505577/1000000),(191893/250000)), ((656531/1000000),(220/251)), ((42077/50000),1), ((63547/500000),(306687/1000000)), ((64333/500000),(11777/31250)), ((412803/500000),1)]
def cutGroup1 : List Cut := [⟨6,2,true,(335763/500000)⟩, ⟨7,4,false,(12507/15625)⟩, ⟨8,12,false,(11777/31250)⟩, ⟨8,13,true,(412803/500000)⟩, ⟨9,2,false,(860249/1000000)⟩, ⟨9,10,true,(42077/50000)⟩, ⟨10,3,false,(748437/1000000)⟩, ⟨11,5,false,(662983/1000000)⟩]
theorem cutCheck1 : refineBox coordinateFactors box0 cutGroup1 = some box1 := by
  decide +kernel

def box2 : Box := [((75419/500000),(399703/1000000)), ((64333/500000),(39693/125000)), ((335763/500000),(860249/1000000)), ((612233/1000000),(748437/1000000)), ((564371/1000000),(12507/15625)), ((564371/1000000),(662983/1000000)), ((3664/15625),(398303/1000000)), ((225889/1000000),(46769/125000)), ((505577/1000000),(191893/250000)), ((656531/1000000),(861563/1000000)), ((42077/50000),1), ((63547/500000),(306687/1000000)), ((64333/500000),(11777/31250)), ((57917/62500),1)]
def cutGroup2 : List Cut := [⟨11,13,true,(57917/62500)⟩, ⟨12,7,true,(225889/1000000)⟩, ⟨13,0,false,(399703/1000000)⟩, ⟨13,6,true,(3664/15625)⟩, ⟨14,6,false,(213437/500000)⟩, ⟨14,7,false,(46769/125000)⟩, ⟨15,6,false,(398303/1000000)⟩, ⟨16,9,false,(861563/1000000)⟩]
theorem cutCheck2 : refineBox coordinateFactors box1 cutGroup2 = some box2 := by
  decide +kernel

def box3 : Box := [((75419/500000),(48293/125000)), ((64333/500000),(39693/125000)), ((335763/500000),(860249/1000000)), ((612233/1000000),(662983/1000000)), ((564371/1000000),(12507/15625)), ((564371/1000000),(662983/1000000)), ((3664/15625),(392121/1000000)), ((11719/50000),(46769/125000)), ((132983/250000),(45401/62500)), ((68283/100000),(394077/500000)), ((42077/50000),1), ((63547/500000),(306687/1000000)), ((64333/500000),(11777/31250)), ((57917/62500),1)]
def cutGroup3 : List Cut := [⟨17,8,true,(132983/250000)⟩, ⟨18,9,true,(68283/100000)⟩, ⟨19,0,false,(48293/125000)⟩, ⟨19,7,true,(11719/50000)⟩, ⟨20,8,false,(45401/62500)⟩, ⟨21,9,false,(394077/500000)⟩, ⟨22,6,false,(392121/1000000)⟩, ⟨23,3,false,(662983/1000000)⟩]
theorem cutCheck3 : refineBox coordinateFactors box2 cutGroup3 = some box3 := by
  decide +kernel

def box4 : Box := [((75419/500000),(370111/1000000)), ((181589/1000000),(39693/125000)), ((179639/250000),(51653/62500)), ((612233/1000000),(662983/1000000)), ((612233/1000000),(12507/15625)), ((612233/1000000),(662983/1000000)), ((3664/15625),(392121/1000000)), ((11719/50000),(46769/125000)), ((132983/250000),(45401/62500)), ((68283/100000),(394077/500000)), ((42077/50000),1), ((127121/1000000),(306687/1000000)), ((181589/1000000),(11777/31250)), ((57917/62500),1)]
def cutGroup4 : List Cut := [⟨23,5,true,(612233/1000000)⟩, ⟨24,11,true,(127121/1000000)⟩, ⟨25,2,false,(51653/62500)⟩, ⟨26,12,true,(181589/1000000)⟩, ⟨27,0,false,(370111/1000000)⟩, ⟨27,1,true,(181589/1000000)⟩, ⟨28,4,true,(612233/1000000)⟩, ⟨29,2,true,(179639/250000)⟩]
theorem cutCheck4 : refineBox coordinateFactors box3 cutGroup4 = some box4 := by
  decide +kernel

def box5 : Box := [((66441/250000),(291/1000)), ((234127/1000000),(39693/125000)), ((773943/1000000),(51653/62500)), ((153249/250000),(662983/1000000)), ((612233/1000000),(12507/15625)), ((637747/1000000),(662983/1000000)), ((3664/15625),(392121/1000000)), ((11719/50000),(46769/125000)), ((270577/500000),(45401/62500)), ((68283/100000),(394077/500000)), ((43281/50000),1), ((127121/1000000),(306687/1000000)), ((181589/1000000),(11777/31250)), ((57917/62500),1)]
def cutGroup5 : List Cut := [⟨30,8,true,(270577/500000)⟩, ⟨0,0,true,(66441/250000)⟩, ⟨1,1,true,(234127/1000000)⟩, ⟨2,0,false,(291/1000)⟩, ⟨2,2,true,(773943/1000000)⟩, ⟨2,5,true,(637747/1000000)⟩, ⟨3,3,true,(153249/250000)⟩, ⟨3,10,true,(43281/50000)⟩]
theorem cutCheck5 : refineBox coordinateFactors box4 cutGroup5 = some box5 := by
  decide +kernel

def box6 : Box := [((66441/250000),(291/1000)), ((234127/1000000),(140301/500000)), ((779973/1000000),(51653/62500)), ((153249/250000),(662983/1000000)), ((612233/1000000),(12507/15625)), ((637747/1000000),(662983/1000000)), ((3664/15625),(392121/1000000)), ((11719/50000),(46769/125000)), ((270577/500000),(45401/62500)), ((68283/100000),(394077/500000)), ((43281/50000),1), ((157009/1000000),(44277/250000)), ((234127/1000000),(11777/31250)), ((57917/62500),1)]
def cutGroup6 : List Cut := [⟨3,11,false,(44277/250000)⟩, ⟨4,12,true,(234127/1000000)⟩, ⟨5,1,false,(60269/200000)⟩, ⟨5,11,true,(157009/1000000)⟩, ⟨6,1,false,(70897/250000)⟩, ⟨6,2,true,(776987/1000000)⟩, ⟨31,1,false,(140301/500000)⟩, ⟨31,2,true,(779973/1000000)⟩]
theorem cutCheck6 : refineBox coordinateFactors box5 cutGroup6 = some box6 := by
  decide +kernel

def box7 : Box := [((66441/250000),(291/1000)), ((234127/1000000),(140301/500000)), ((779973/1000000),(816197/1000000)), ((153249/250000),(662983/1000000)), ((612233/1000000),(733031/1000000)), ((637747/1000000),(657721/1000000)), ((47099/200000),(392121/1000000)), ((11719/50000),(46769/125000)), ((270577/500000),(45401/62500)), ((68283/100000),(394077/500000)), ((194471/200000),1), ((157009/1000000),(44277/250000)), ((234127/1000000),(12399/40000)), ((986217/1000000),1)]
def cutGroup7 : List Cut := [⟨7,4,false,(733031/1000000)⟩, ⟨8,12,false,(12399/40000)⟩, ⟨8,13,true,(234823/250000)⟩, ⟨9,2,false,(816197/1000000)⟩, ⟨9,10,true,(194471/200000)⟩, ⟨11,5,false,(657721/1000000)⟩, ⟨11,13,true,(986217/1000000)⟩, ⟨32,6,true,(47099/200000)⟩]
theorem cutCheck7 : refineBox coordinateFactors box6 cutGroup7 = some box7 := by
  decide +kernel

def cutGroup8 : List Cut := [⟨12,7,true,(35489/125000)⟩, ⟨13,6,true,(383/1250)⟩, ⟨14,2,true,(12311/15625)⟩, ⟨14,6,false,(4031/12500)⟩, ⟨14,7,false,(29687/100000)⟩]
theorem cutCheck8 : refineBox coordinateFactors box7 cutGroup8 = some terminalBox := by
  decide +kernel

theorem coordinate_bounds (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) :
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
  exact hbox

theorem coordinate_false (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X) (hbox : BoundsRmpmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hs : AllHold (SFact.Holds W) facts) (hb : ∀ e ∈ state99, e.Holds (areaVars W)) : False := by
  have hf := coordinateFactors_hold p hs hb
  have hbox := coordinate_bounds p hbox hs hb
  exact factor15.false_of_corners (by decide +kernel) terminalBox.lower terminalBox.upper
    (coords a h b c e f X) (fun i _ => hbox i)
    (hf factor15 (by simp [coordinateFactors])) (by decide +kernel)

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hbox : BoundsRmpmpmppp.Stage1.terminalBox.Holds (coords a h b c e f X))
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hs := signs_hold p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS hEQS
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
  have hkept10 := retain_endpoints hstate9 retainChecked10
  have hstate10 := replayWithCorners_sound hs hx hr hkept10 checked10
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
  have hstate23 := replayWithCorners_sound hs hx hr hstate22 checked23
  have hkept24 := retain_endpoints hstate23 retainChecked24
  have hstate24 := replayWithCorners_sound hs hx hr hkept24 checked24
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
  have hkept56 := retain_endpoints hstate55 retainChecked56
  have hstate56 := replayWithCorners_sound hs hx hr hkept56 checked56
  have hstate57 := replayWithCorners_sound hs hx hr hstate56 checked57
  have hstate58 := replayWithCorners_sound hs hx hr hstate57 checked58
  have hstate59 := replayWithCorners_sound hs hx hr hstate58 checked59
  have hstate60 := replayWithCorners_sound hs hx hr hstate59 checked60
  have hkept61 := retain_endpoints hstate60 retainChecked61
  have hstate61 := replayWithCorners_sound hs hx hr hkept61 checked61
  have hstate62 := replayWithCorners_sound hs hx hr hstate61 checked62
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
  have hstate72 := replayWithCorners_sound hs hx hr hstate71 checked72
  have hstate73 := replayWithCorners_sound hs hx hr hstate72 checked73
  have hstate74 := replayWithCorners_sound hs hx hr hstate73 checked74
  have hkept75 := retain_endpoints hstate74 retainChecked75
  have hstate75 := replayWithCorners_sound hs hx hr hkept75 checked75
  have hstate76 := replayWithCorners_sound hs hx hr hstate75 checked76
  have hstate77 := replayWithCorners_sound hs hx hr hstate76 checked77
  have hstate78 := replayWithCorners_sound hs hx hr hstate77 checked78
  have hkept79 := retain_endpoints hstate78 retainChecked79
  have hstate79 := replayWithCorners_sound hs hx hr hkept79 checked79
  have hstate80 := replayWithCorners_sound hs hx hr hstate79 checked80
  have hstate81 := replayWithCorners_sound hs hx hr hstate80 checked81
  have hstate82 := replayWithCorners_sound hs hx hr hstate81 checked82
  have hkept83 := retain_endpoints hstate82 retainChecked83
  have hstate83 := replayWithCorners_sound hs hx hr hkept83 checked83
  have hstate84 := replayWithCorners_sound hs hx hr hstate83 checked84
  have hstate85 := replayWithCorners_sound hs hx hr hstate84 checked85
  have hstate86 := replayWithCorners_sound hs hx hr hstate85 checked86
  have hstate87 := replayWithCorners_sound hs hx hr hstate86 checked87
  have hkept88 := retain_endpoints hstate87 retainChecked88
  have hstate88 := replayWithCorners_sound hs hx hr hkept88 checked88
  have hstate89 := replayWithCorners_sound hs hx hr hstate88 checked89
  have hstate90 := replayWithCorners_sound hs hx hr hstate89 checked90
  have hkept91 := retain_endpoints hstate90 retainChecked91
  have hstate91 := replayWithCorners_sound hs hx hr hkept91 checked91
  have hstate92 := replayWithCorners_sound hs hx hr hstate91 checked92
  have hstate93 := replayWithCorners_sound hs hx hr hstate92 checked93
  have hkept94 := retain_endpoints hstate93 retainChecked94
  have hstate94 := replayWithCorners_sound hs hx hr hkept94 checked94
  have hstate95 := replayWithCorners_sound hs hx hr hstate94 checked95
  have hstate96 := replayWithCorners_sound hs hx hr hstate95 checked96
  have hkept97 := retain_endpoints hstate96 retainChecked97
  have hstate97 := replayWithCorners_sound hs hx hr hkept97 checked97
  have hstate98 := replayWithCorners_sound hs hx hr hstate97 checked98
  have hkept99 := retain_endpoints hstate98 retainChecked99
  have hstate99 := replayWithCorners_sound hs hx hr hkept99 checked99
  exact coordinate_false p hbox hs hstate99


end Stage0

theorem excluded (p : MixedSigns.AB_EF.RegionalPlacement .good a h b c e f X)
    (hc : Crossings V (X 0) (X 1) 0 4)
    (hEHQ : OrientHolds false (Bracket.eval W (4,1,7)))
    (hACP : OrientHolds true (Bracket.eval W (0,3,6)))
    (hAPR : OrientHolds false (Bracket.eval W (0,6,8)))
    (hBFP : OrientHolds true (Bracket.eval W (2,5,6)))
    (hBHP : OrientHolds false (Bracket.eval W (2,1,6)))
    (hBPS : OrientHolds true (Bracket.eval W (2,6,9)))
    (hCFQ : OrientHolds true (Bracket.eval W (3,5,7)))
    (hCQS : OrientHolds true (Bracket.eval W (3,7,9)))
    (hEQS : OrientHolds false (Bracket.eval W (4,7,9))) : False := by
  have hbox := BoundsRmpmpmppp.bounds_hold p hc  hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS
  exact Stage0.excluded p hc hbox hEHQ hACP hAPR hBFP hBHP hBPS hCFQ hCQS hEQS

end Heilbronn.Ten.SixBoundary.OppositeCaps.MixedSigns.AB_EF.RegionGood.Rmpmpmpppm
